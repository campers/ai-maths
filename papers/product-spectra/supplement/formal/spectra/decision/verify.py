"""Build the rational decision procedure against the portable spectra project."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "product-inputs/joint"))
from build import AXIOMS, compile_module, use_binaries, with_paths
from exports import emit
from prepare import SPECTRA_HASH, digest, sources, require
from replay import compare, replay

MODULES = """Forms Project Terminal Pivot Normal Compact Point Witness Relax Clauses Search Blocks Cases Book Heights Step Checkpoint Start
Route Rescale Lengths Decision Calculation Lift Proof Pairs Bracket""".split()
NS = "Sumsets.Spectra.Decide"
THEOREM = NS + ".calculation"
CONTROLS = {
    "width": ("def width (n : ℕ) : ℚ := (1/2:ℚ)^n", "def width (n : ℕ) : ℚ := (1/3:ℚ)^n"),
    "order": ("Exact (1+(W:ℝ))", "Exact (2+(W:ℝ))"),
    "values": ("f z i = (a i:ℝ)", "f z i ≤ (a i:ℝ)"),
    "threshold": ("ENNReal.ofReal d ≤ dimH (slice W I a))", "ENNReal.ofReal d < dimH (slice W I a))"),
    "algorithm": ("d ≤ 2/(1+W)", "d < 2/(1+W)"),
}


def environment(project, jobs):
    require(digest(sources(project)) == SPECTRA_HASH, "Wrong spectra project")
    env = dict(os.environ, LEAN_NUM_THREADS=str(jobs), ELAN_TOOLCHAIN="leanprover/lean4:v4.37.1")
    env.pop("LEAN_PATH", None)
    version = subprocess.check_output(["lean", "--version"], env=env, text=True)
    require("6be762c4573d467cf3159beda61a8e74cc269a36" in version, "Wrong Lean version")
    print(version.strip(), flush=True)
    use_binaries(env)
    subprocess.run(["lake", "--no-cache", "--fail-fast", "build", "+SpectrumUniversalTest:olean"],
                   cwd=project, env=env, check=True)
    env["LEAN_PATH"] = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=project, env=env, text=True).strip()
    return env


def copy_sources(folder, env, through, change=None):
    for name in MODULES:
        module = "Rational" + name
        f = module + ".lean"
        s = (HERE / f).read_text()
        if change and name == ("Calculation" if change == "width" else "Decision"):
            a, b = CONTROLS[change]
            require(s.count(a) == 1, "Changed location for " + change)
            s = s.replace(a, b)
        (folder / f).write_text(s)
        compile_module(folder, module, env)
        if name == through:
            return
    raise ValueError(through)


def check_export(root, env, proof_env, jobs, controls):
    proof = root / "proof.ndjson"
    emit(root, proof_env, "RationalBracket", THEOREM, proof)
    for key in [None, *(CONTROLS if controls else [])]:
        print("Comparing", key or "original", flush=True)
        with TemporaryDirectory() as other:
            dest = Path(other)
            q_env = with_paths(env, dest)
            copy_sources(dest, q_env, "Calculation", key)
            statement = ("module\npublic import RationalCalculation\npublic section\n"
                         f"namespace {NS}\naxiom calculation : Calculation\nend {NS}\n")
            (dest / "Target.lean").write_text(statement)
            compile_module(dest, "Target", q_env)
            question = dest / "question.ndjson"
            emit(dest, q_env, "Target", THEOREM, question)
            compare(THEOREM, question, proof, jobs, key)
        if not key:
            replay(proof, jobs)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("spectra", type=Path, help="the assembled Lean 4.37.1 spectra project")
    cli.add_argument("--jobs", type=int, default=2)
    cli.add_argument("--export", action="store_true", help="check the separate declaration and replay")
    cli.add_argument("--controls", action="store_true", help="include export and altered questions")
    cli.add_argument("--run", type=Path, help="run this Lean program against the temporary modules")
    cli.add_argument("--timeout", type=int, default=60, help="time limit for --run in seconds")
    args = cli.parse_args()
    env = environment(args.spectra.resolve(), args.jobs)
    with TemporaryDirectory() as folder:
        root = Path(folder)
        proof_env = with_paths(env, root)
        copy_sources(root, proof_env, "Bracket")
        targets = ["Row.projection", "Row.solve_iff", "Row.obtain_verified", "Matrix.search_iff",
                   "Stage.normalized_iff", "Matches.test",
                   "answer_iff", "decision", "nonempty", "pair_agreement", "brackets", "calculation"]
        audit = "module\nimport RationalBracket\n" + "".join(
            f"#print axioms {NS}.{name}\n" for name in targets)
        (root / "Audit.lean").write_text(audit)
        report = compile_module(root, "Audit", proof_env)
        for name in targets:
            require(f"'{NS}.{name}' depends on axioms: {AXIOMS}" in report, "Axioms for " + name)
        if args.run:
            program = root / "Program.lean"
            program.write_bytes(args.run.read_bytes())
            subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                            "--run", program.name], cwd=root, env=proof_env,
                           timeout=args.timeout, check=True)
        if args.export or args.controls:
            check_export(root, env, proof_env, args.jobs, args.controls)


if __name__ == "__main__":
    main()
