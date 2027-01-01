"""Replay the pinned MIT exports of the two ComplexLogarithms statements."""

from argparse import ArgumentParser
from hashlib import sha256
from json import dumps
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

HASHES = {
    "challenge": "3c7cd890e67c2a6ada7ca8ef1bbe4a6232cd64ba9df79914a1fae1b9469a596b",
    "solution": "2a0d61e55e74b4db84b2a4803384fc4fc0654ffc3912e96d6af113aa0e8462c9",
}
TARGET = "OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs"


def replay(directory):
    files = []
    for stem, expected in HASHES.items():
        path = directory.resolve() / f"ComplexLogarithms.{stem}.ndjson"
        digest = sha256()
        with path.open("rb") as data:
            for chunk in iter(lambda: data.read(1 << 20), b""):
                digest.update(chunk)
        if digest.hexdigest() != expected:
            raise ValueError(f"Digest mismatch for {path}")
        files.append(path)
        print(stem, digest.hexdigest(), path.stat().st_size, flush=True)

    project = Path(__file__).resolve().parent
    toolchain = Path(run(["lean", "--print-prefix"], cwd=project,
                         capture_output=True, text=True, check=True).stdout.strip())
    bin_dir = toolchain / "bin"
    run([bin_dir / "lean", "--version"], check=True)
    for name in ("con-leche", "con-ron"):
        result = run([bin_dir / name, "--verified", "--jobs=5", "--compare", *files],
                     capture_output=True, text=True, check=True)
        report = result.stdout + result.stderr
        if f"theorem {TARGET} justified by the solution" not in report:
            raise RuntimeError(report)
        print(report.strip(), flush=True)
    solution = files[1]
    run([bin_dir / "leanchecker", "--from-export", solution], check=True)
    config = {
        "export_file_path": str(solution),
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "num_threads": 4,
    }
    with TemporaryDirectory(prefix="prime-log-") as folder:
        test = Path(folder) / "options.json"
        test.write_text(dumps(config))
        run([bin_dir / "nanoda_bin", test], check=True)
        print("Nanoda accepted the solution export.", flush=True)
        config["permitted_axioms"] = ["Classical.choice", "Quot.sound"]
        test.write_text(dumps(config))
        result = run([bin_dir / "nanoda_bin", test], capture_output=True, text=True)
        if not result.returncode or 'unpermitted axiom "propext"' not in (
            result.stdout + result.stderr
        ):
            raise RuntimeError("Negative control failed")
        print("Nanoda refused the export without propext.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="Directory with both uncompressed exports")
    replay(parser.parse_args().directory)
