"""Compare the explicit hypothesis with the pinned Tang–Wu–Xu theorem type.

Pass a directory containing upstream Challenge.lean and Solution.lean.
No theorem body from either file is imported. Run in an assembled project.
"""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
REVISION = "d177e217099ba6c5b7e121109fc0a0facf8ef5bc"
SOURCE = "https://github.com/QuanyuTang-alt/hilbert-irreducibility-grh-lean"
HASHES = {
    "Challenge.lean": "d38339e0b6c2c1a1522d116f675a34f29de981e8c0e99e37c6a58322c07c4928",
    "Solution.lean": "71b2d4e74e27c775ced637d4a03401ed34fe0a0e10d54cda89e319fcdc865e5d",
}
HEADER = "theorem exceptional_specializations :"
OUR_TYPE = "Sumsets.Spectra.IntegerFamily.Distribution.Hilbert"


def declaration(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != HASHES[path.name]:
        raise ValueError(f"Expected {path.name} at {SOURCE}/tree/{REVISION}")
    pre, marker, rest = raw.decode().partition(HEADER)
    body, proof, _ = rest.partition(":= by")
    if not marker or not proof:
        raise ValueError("Missing theorem signature")
    return pre, body


def check(upstream):
    defs, expected = declaration(upstream / "Challenge.lean")
    _, actual = declaration(upstream / "Solution.lean")
    if expected != actual:
        raise ValueError("Upstream question and solution declarations differ")
    assertion = f"""
def givenStatement : Prop := {expected}
theorem sameStatement : givenStatement = {OUR_TYPE} := rfl
#print axioms sameStatement
end Hilbert326.Revised
"""
    source = defs.replace("module\n", "module\npublic import SpectrumHilbertQuestion\n", 1)
    source = source[:source.rindex("/--")] + assertion
    run(["lake", "--wfail", "build", "+SpectrumHilbertQuestion"], cwd=ROOT, check=True)
    with TemporaryDirectory() as directory:
        path = Path(directory) / "CheckHilbert.lean"
        path.write_text(source)
        # Their explicit witnesses for the numeral 2 use names ending in
        # _proof_1. Suppress only the style warning about those names.
        cmd = ["lake", "env", "lean", "-Dlinter.auxLemma=false",
               "-DwarningAsError=true", str(path)]
        result = run(cmd, cwd=ROOT, capture_output=True, text=True)
        print(result.stdout, end="")
        print(result.stderr, end="")
        result.check_returncode()
        if "depends on axioms: [propext, Classical.choice, Quot.sound]" not in result.stdout:
            raise RuntimeError("Unexpected axioms in the comparison")
        if source.count("Real.sqrt T") != 1:
            raise RuntimeError("Missing negative control")
        path.write_text(source.replace("Real.sqrt T", "(T : ℝ)"))
        control = run(cmd, cwd=ROOT, capture_output=True, text=True)
        if control.returncode == 0 or "givenStatement" not in control.stdout + control.stderr:
            raise RuntimeError("Expected rejection of the changed estimate")
    print("Definitional equality at", REVISION)
    print("Lean rejected replacement of sqrt(T) with T.")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("upstream", type=Path)
    check(cli.parse_args().upstream)
