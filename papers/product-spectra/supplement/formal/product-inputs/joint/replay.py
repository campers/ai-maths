"""Check a single-theorem export against its separate question on the same Lean release."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

NAMES = {
    "zeta": "OAI.NumberTheory.ERH.extended_riemann_hypothesis",
    "hilbert": "Hilbert326.Revised.exceptional_specializations",
    "both": "Sumsets.Spectra.IntegerFamily.Distribution.full_two",
}
CHECKERS = ["con-ron", "con-leche"]


def fingerprints(paths):
    for path in paths:
        with path.open("rb") as source:
            digest = hashlib.file_digest(source, "sha256").hexdigest()
        print(path.name, path.stat().st_size, digest, flush=True)


def compare(target, question, proof, jobs, reject):
    for checker in CHECKERS:
        result = subprocess.run([checker, "--verified", f"--jobs={jobs}", "--compare",
                                 question, proof], capture_output=True, text=True)
        detail = result.stdout + result.stderr
        print(detail, end="", flush=True)
        if reject:
            if not result.returncode or f"axiom {target} is not justified by the solution" not in detail:
                raise ValueError(f"{checker} did not reject the substitution for the expected reason")
        else:
            result.check_returncode()
            if (f"axiom {target} justified by the solution" not in detail or
                    not re.search(r"accepted \d+ declarations, 1 axiom[s]? justified", detail) or
                    not re.search(r"\d+ declarations accepted\) \(--verified\)", detail)):
                raise ValueError("Missing proof report from " + checker)


def replay(proof, jobs):
    with TemporaryDirectory() as folder:
        config = Path(folder, "nanoda.json")
        spec = {
            "export_file_path": str(proof.resolve()),
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "num_threads": jobs,
        }
        config.write_text(json.dumps(spec))
        subprocess.run(["nanoda_bin", config], check=True)
        print("Nanoda accepted the proof.", flush=True)
        spec["permitted_axioms"].remove("propext")
        config.write_text(json.dumps(spec))
        trial = subprocess.run(["nanoda_bin", config], capture_output=True, text=True)
        if trial.returncode == 0 or 'unpermitted axiom "propext"' not in trial.stdout + trial.stderr:
            raise ValueError("Expected a rejection after withdrawing propext")
        print("Nanoda rejected the proof without propext.", flush=True)
    subprocess.run(["leanchecker", "--from-export", proof], check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("kind", choices=NAMES)
    cli.add_argument("question", type=Path)
    cli.add_argument("proof", type=Path)
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument("--reject", action="store_true", help="require a statement mismatch")
    args = cli.parse_args()
    fingerprints((args.question, args.proof))
    compare(NAMES[args.kind], args.question, args.proof, args.jobs, args.reject)
    if not args.reject:
        replay(args.proof, args.jobs)
