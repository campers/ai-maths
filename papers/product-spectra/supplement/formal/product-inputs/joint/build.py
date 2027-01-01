"""Build the proofs without importing a comparison axiom into a solution."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from prepare import MODULE, IMPORT, TOOLCHAIN, HILBERT_HASH, digest, sources, require
from replay import NAMES

COMMIT = "97c12b4b3a30da846df0acb6ea9bedffa21428ea"
APP = "7c94f5fc0700334c9027685eb4eee4a35ad8bb536145f07cda640307f674872d"
LIFT = "fefa9cc0b3e362bb46200a4f68b8ad17e0a11f965b73093c2f582e5ad02956ef"
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def use_binaries(env):
    """Use the selected toolchain's exporter and checkers, including with Elan."""
    sysroot = subprocess.check_output(["lean", "--print-prefix"], env=env, text=True).strip()
    path = os.pathsep.join([str(Path(sysroot, "bin")), env["PATH"]])
    os.environ["PATH"] = env["PATH"] = path


def environment(work, jobs):
    env = dict(os.environ, LEAN_NUM_THREADS=str(jobs), ELAN_TOOLCHAIN=TOOLCHAIN,
               LAKE_ARTIFACT_CACHE="false")
    env.pop("LEAN_PATH", None)
    version = subprocess.check_output(["lean", "--version"], env=env, text=True)
    require(COMMIT in version, "Wrong compiler " + version)
    print(version.strip(), flush=True)
    use_binaries(env)
    require(digest(sources(work / "app")) == APP, "Changed product source")
    env["LEAN_PATH"] = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=work / "app", env=env, text=True).strip()
    return env


def with_paths(env, *paths):
    return dict(env, LEAN_PATH=os.pathsep.join([*map(str, paths), env["LEAN_PATH"]]))


def build_lake(work, env, which):
    clean = env.copy()
    clean.pop("LEAN_PATH")
    if which == "app":
        targets = ["SpectrumTheoremTwo", "SpectrumDensityLimit"]
    else:
        require(digest(sources(work / "tw")) == HILBERT_HASH, "Changed Hilbert sources")
        targets = ["Solution", "ProofAudit"]
    subprocess.run(["lake", "--no-cache", "--fail-fast", "build",
                    *["+" + k + ":olean" for k in targets]],
                   cwd=work / which, env=clean, check=True)


def compile_zeta(work, env, jobs):
    # Direct calls avoid Lake replaying the same legacy import warnings along
    # every path through the dependency graph. Each module is compiled once.
    root = work / "lift"
    files = sources(root)
    files["LICENSE"] = (root / "LICENSE").read_bytes()
    require(digest(files) == LIFT, "Changed adapted zeta sources")
    graph = {p[:-5].replace("/", "."): IMPORT.findall(b.decode()) for p, b in files.items()
             if p.endswith(".lean")}
    require(len(graph) == 1081 and MODULE in graph, "Incomplete import closure")
    out = work / "zeta-lib"
    out.mkdir()
    env = with_paths(dict(env, LEAN_NUM_THREADS="2"), out)

    def compile_one(mod):
        path = Path(mod.replace(".", "/") + ".lean")
        dest = (out / path).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        run = subprocess.run(["lean", "-DautoImplicit=false", "-o", dest, path],
                             cwd=root, env=env, text=True, capture_output=True)
        logs = run.stdout + run.stderr
        if run.returncode or "declaration uses `sorry`" in logs:
            print(logs, flush=True)
            raise ValueError("Failed to compile " + mod)
        return logs.count("warning")

    schedule = TopologicalSorter(graph)
    schedule.prepare()
    done = warnings = 0
    pending = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while schedule.is_active():
            for mod in schedule.get_ready():
                pending[pool.submit(compile_one, mod)] = mod
            finished, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in finished:
                mod = pending.pop(future)
                warnings += future.result()
                schedule.done(mod)
                done += 1
                if done % 50 == 0 or done == len(graph):
                    print("Compiled", done, "of", len(graph), "zeta modules.", flush=True)
    require(done == len(graph), "Unbuilt modules")
    print("Upstream warning lines (including deprecations):", warnings, flush=True)


def compile_module(folder, name, env):
    # The upstream Hilbert question names two generated numeral lemmas explicitly.
    flags = ["-Dlinter.auxLemma=false"] if name == "HilbertQuestion" else []
    run = subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                          *flags, "-o", name + ".olean", name + ".lean"], cwd=folder,
                         env=env, capture_output=True, text=True)
    report = run.stdout + run.stderr
    if report:
        print(report, end="", flush=True)
    run.check_returncode()
    return report


def proof_path(work, env):
    return with_paths(env, work / "test", work / "zeta-lib",
                      *(work / root / ".lake/build/lib/lean"
                        for root in ["tw", "tw/vendor/tauceti", "tw/vendor/stacks"]))


BACKWARD = HERE.parents[1] / "spectra/transition"
QUESTION_MODULES = ["ProductNatural", "BackwardQuestion", "ProductStatement"]
MODULES = [*QUESTION_MODULES, "ProductIndex", "ProductApplication", "BackwardTerminal",
           "BackwardCosts", "BackwardPrice", "BackwardInterval", "BackwardProof",
           "BackwardIndex", "ProductZeta"]


def source(name):
    return (BACKWARD if name.startswith("Backward") else HERE) / (name + ".lean")


def join(work, env, part):
    test = work / "test"
    if part == "apply":
        modules = MODULES
        targets = [NAMES["zeta"], NAMES["both"].replace("full_two", "with_hilbert")]
    else:
        modules = ["ProductBoth"]
        targets = [NAMES["hilbert"], NAMES["both"]]
    for name in modules:
        require((test / (name + ".lean")).read_bytes() == source(name).read_bytes(),
                "Stale " + name)
        report = compile_module(test, name, proof_path(work, env))
    for target in targets:
        require(f"'{target}' depends on axioms: {AXIOMS}" in report,
                "Unexpected axiom report for " + target)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("--part", choices=["app", "zeta", "apply", "tw", "join", "all"], default="all")
    p.add_argument("--jobs", type=int, default=2)
    args = p.parse_args()
    work = args.work.resolve()
    env = environment(work, args.jobs)
    for part in ["app", "zeta", "apply", "tw", "join"]:
        if args.part not in {"all", part}:
            continue
        if part in {"tw", "app"}:
            build_lake(work, env, part)
        elif part == "zeta":
            compile_zeta(work, env, args.jobs)
        else:
            join(work, env, part)


if __name__ == "__main__":
    main()
