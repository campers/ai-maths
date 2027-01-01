"""Check five files from GLn and optionally verify the critical-line implication."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "joint"))
from build import AXIOMS, compile_module, environment, with_paths
from exports import emit
from prepare import require
from replay import compare, replay

MODEL = "GaussianModel/Foundations/"
DEFS = MODEL + "Statement/"
FILES = {
    "Challenge.lean": "7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d",
    "comparator.json": "ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e",
    MODEL + "RiemannHypothesisAndCodes.lean":
        "9957a30e2c37dec5fd3c6b391e5d7388abe0a8f6cc4dd815acf199ba80ef7c53",
    DEFS + "HeckeRiemannHypothesis.lean":
        "45daf3ab2093571e1253bf7f35c72aed9e92ec25d2813dbb2e8fbe72fa5d29d9",
    DEFS + "CriticalLine.lean":
        "9b1c768d8a3ec753a3f24f1c1c122f2981a52f31484583dfebc17df2bf569755",
}
NS = "Sumsets.Spectra.IntegerFamily.Distribution.HeckeInput"
TARGET = NS + ".of_critical_line"
PREMISE = "(∀ (K : Type) [Field K] [NumberField K], CriticalLine K) → "
QUESTION = """import SpectrumHilbertQuestion
import GaussianModel.Foundations.Statement.CriticalLine
open GaussianFoundations.Statement
namespace %s
axiom of_critical_line : %s∀ d, boundedGRH d
end %s
"""


def read_sources(folder):
    data = {}
    for path, expected in FILES.items():
        b = (folder / path).read_bytes()
        require(hashlib.sha256(b).hexdigest() == expected, f"Wrong digest for {path}")
        data[path] = b
    cfg = json.loads(data["comparator.json"])
    names = cfg["theorem_names"]
    main = [n for n in names if n.startswith("Results.")]
    require(len(names) == len(set(names)) == 3858 and len(main) == 29, "Unexpected targets")
    require(set(cfg["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
            "Unexpected permitted axioms")
    require("GaussianFoundations.Main.hecke_line" not in names, "Revisit scope of external audit")
    require("Results.riemann_hypothesis_standard_and_pairs" in main, "Missing target")
    challenge = data["Challenge.lean"].decode()
    statement = challenge.split("theorem riemann_hypothesis_standard_and_pairs :", 1)[1]
    require(statement.split(":= sorry", 1)[0].rstrip().endswith("∧ _root_.RiemannHypothesis"),
            "Ordinary RH is missing")
    require("theorem hecke_line (K : Type) [Field K] [NumberField K] : Statement.CriticalLine K :="
            in data[MODEL + "RiemannHypothesisAndCodes.lean"].decode(), "Missing internal statement")
    print("Five SHA-256 matches. 29 main targets and 3829 auxiliary targets.")
    print("Ordinary RH is a conjunct. hecke_line has no separate comparator target.", flush=True)
    return data


def check(folder, project, jobs, controls):
    data = read_sources(folder)
    if not project:
        return
    env = environment(project.resolve(), jobs)
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        public = root / "public"
        (public / DEFS).mkdir(parents=True)
        base = with_paths(env, public)
        for name in ("HeckeRiemannHypothesis", "CriticalLine"):
            module = DEFS + name
            file = module + ".lean"
            (public / file).write_bytes(data[file])
            subprocess.run(["lean", "-o", module + ".olean", file], cwd=public, env=base, check=True)
        proof_dir = root / "proof"
        proof_dir.mkdir()
        solution = with_paths(base, proof_dir)
        shutil.copyfile(HERE / "HeckeInput.lean", proof_dir / "HeckeInput.lean")
        report = compile_module(proof_dir, "HeckeInput", solution)
        require(f"'{TARGET}' depends on axioms: {AXIOMS}" in " ".join(report.split()),
                "Unexpected axiom report")
        if not controls:
            return
        proof = root / "proof.ndjson"
        emit(proof_dir, solution, "HeckeInput", TARGET, proof)
        for reject in (False, True):
            dest = root / ("missing" if reject else "original")
            dest.mkdir()
            qenv = with_paths(base, dest)
            print("Comparing", dest.name, flush=True)
            (dest / "Target.lean").write_text(QUESTION % (NS, "" if reject else PREMISE, NS))
            compile_module(dest, "Target", qenv)
            q = dest / "statement.ndjson"
            emit(dest, qenv, "Target", TARGET, q)
            compare(TARGET, q, proof, jobs, reject)
        replay(proof, jobs)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("gln", type=Path, help="directory containing the five pinned source files")
    cli.add_argument("--project", type=Path, help="joint project after its app stage")
    cli.add_argument("--jobs", type=int, default=2)
    cli.add_argument("--controls", action="store_true", help="compare, remove premise, replay")
    options = cli.parse_args()
    if options.controls and not options.project:
        cli.error("--controls requires --project")
    check(options.gln, options.project, options.jobs, options.controls)
