"""Compare exact dyadic bounds from Query.lean with the rational reference."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
from runpy import run_path
from subprocess import run
import sys

HERE = Path(__file__).resolve().parent


def ratio(q):
    return f"{q.numerator}/{q.denominator}"


def trials(experiments):
    joint = run_path(str(experiments / "product_profiles.py"))["joint"]
    samples = run_path(str(experiments / "spectrum_pairs.py"))["probes"]
    for i, row in enumerate(samples()):
        w, x, y, a, b = row
        if not 1 <= x < y < w:
            # Input domain errors are distinct from a well-formed empty set.
            continue
        bits = i % 13
        query = f"bounds {bits} {w} {x}={a} {y}={b}"
        try:
            d = joint(*row)[0]
        except ValueError:
            yield query, "empty"
            continue
        assert 0 < d < 1
        scale = 2**bits
        k = int(scale*d)
        lo, hi = Fraction(k, scale), Fraction(k+1, scale)
        yield query, f"[{ratio(lo)}, {ratio(hi)}]"


def check(project, experiments, timeout):
    cases = list(trials(experiments))
    if len(cases) != 11891 or sum(x == "empty" for _, x in cases) != 5:
        raise ValueError("Unexpected reference grid")
    command = [sys.executable, "-I", "-B", "-W", "error", str(HERE / "verify.py"),
               str(project), "--run", str(HERE / "Query.lean"), "--timeout", str(timeout)]
    inputs = "".join(q + "\n" for q, _ in cases)
    result = run(command, input=inputs, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-1000:] + result.stderr[-1200:])
    records = [s for s in result.stdout.splitlines()
               if s == "empty" or (s.startswith("[") and s.endswith("]") and ", " in s)]
    for (q, answer), actual in zip(cases, records, strict=True):
        if answer != actual:
            raise ValueError(f"{q} expected {answer}, received {actual}")
    print(f"{len(cases)} matches including 5 empty sets, widths 1 to 1/4096.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("spectra", type=Path)
    cli.add_argument("experiments", type=Path)
    cli.add_argument("--timeout", type=int, default=600)
    args = cli.parse_args()
    check(args.spectra, args.experiments, args.timeout)
