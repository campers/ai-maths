"""Verify the index and field statements or Proposition 8 with the portable Lean 4.37.1 project."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from build import AXIOMS, compile_module, use_binaries, with_paths
from exports import CHANGES, emit
from prepare import SPECTRA_HASH, digest, sources, require
from replay import compare, replay

INVERSE_CHANGES = {
    "first": ("t ≤ s", "s ≤ t"),
    "inverse": ("2-s-4*d", "2-s-3*d"),
    "product": ("(u (i+1)-1/4)", "(u (i+1)+1/4)"),
    "branch": ("q ≤ second.ell*P n c →", "q < second.ell*P n c →"),
    "monotonicity": ("StrictMonoOn (B n c)", "StrictAntiOn (B n c)"),
    "uniqueness": ("B n c d = q ↔ d = dim N", "B n c d = q → d = dim N"),
}


def run(project, jobs, controls, transition):
    if transition:
        ns = "Sumsets.Spectra.IntegerFamily.Inverse"
        directory = HERE.parents[1] / "spectra/transition"
        modules = ["Backward" + s for s in ("Question", "Terminal", "Costs", "Price", "Interval", "Proof")]
        targets = ["first_cross", "Costs.same", "cancel", "continuous", "proposition_eight"]
        goal = "proposition_eight : PropositionEight"
        changes = INVERSE_CHANGES
    else:
        ns = "Sumsets.Spectra.IntegerFamily.Distribution"
        directory = HERE
        modules = ["ProductNatural", "ProductIndex", "ProductApplication"]
        targets = ["last_exists", "at_last", "degree_at_last", "indexed", "apply_inputs"]
        goal = "apply_inputs (h : Hilbert) (z : ∀ d, boundedGRH d) : Full"
        changes = CHANGES
    target = ns + "." + targets[-1]
    question_source = (f"module\npublic import {modules[0]}\npublic section\nnamespace {ns}\n"
                       f"axiom {goal}\nend {ns}\n")
    require(digest(sources(project)) == SPECTRA_HASH, "Wrong spectra project")
    env = dict(os.environ, LEAN_NUM_THREADS=str(jobs), ELAN_TOOLCHAIN="leanprover/lean4:v4.37.1")
    env.pop("LEAN_PATH", None)
    version = subprocess.check_output(["lean", "--version"], env=env, text=True)
    require("6be762c4573d467cf3159beda61a8e74cc269a36" in version, "Wrong Lean version")
    print(version.strip(), flush=True)
    use_binaries(env)
    subprocess.run(["lake", "--no-cache", "--fail-fast", "build",
                    "+SpectrumTheoremTwo:olean", "+SpectrumDensityLimit:olean"],
                   cwd=project, env=env, check=True)
    env["LEAN_PATH"] = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=project, env=env, text=True).strip()
    with TemporaryDirectory() as folder:
        root = Path(folder)
        proof_env = with_paths(env, root)
        for name in modules:
            f = name + ".lean"
            (root / f).write_bytes((directory / f).read_bytes())
            compile_module(root, name, proof_env)
        audit = f"module\nimport {modules[-1]}\n" + "".join(
            f"#print axioms {ns}.{name}\n" for name in targets)
        (root / "Audit.lean").write_text(audit)
        report = compile_module(root, "Audit", proof_env)
        for name in targets:
            require(f"'{ns}.{name}' depends on axioms: {AXIOMS}" in report,
                    "Unexpected report for " + name)
        proof = root / "proof.ndjson"
        emit(root, proof_env, modules[-1], target, proof)
        for key in [None, *(changes if controls else [])]:
            print("Comparing", key or "original", flush=True)
            with TemporaryDirectory() as separate:
                path = Path(separate)
                question_env = with_paths(env, path)
                first = modules[0] + ".lean"
                code = (directory / first).read_text()
                if key:
                    a, b = changes[key]
                    require(code.count(a) == 1, "Invalid replacement " + key)
                    code = code.replace(a, b)
                (path / first).write_text(code)
                (path / "IndexQuestion.lean").write_text(question_source)
                for module in [modules[0], "IndexQuestion"]:
                    compile_module(path, module, question_env)
                question = path / "question.ndjson"
                emit(path, question_env, "IndexQuestion", target, question)
                compare(target, question, proof, jobs, key)
            if not key:
                replay(proof, jobs)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("spectra", type=Path, help="assembled, compiled proof from the archive")
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument("--controls", action="store_true")
    cli.add_argument("--transition", action="store_true", help="verify Proposition 8 instead")
    args = cli.parse_args()
    run(args.spectra.resolve(), args.jobs, args.controls, args.transition)
