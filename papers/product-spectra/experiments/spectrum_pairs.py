"""Check the Lean pair calculator against the independent rational reference.

Run with the path to the assembled and built Lean project. The optional second
argument selects the Python reference, for example in a separate checkout.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from runpy import run_path
from subprocess import run


def grid():
    for w in map(Q, range(3, 12)):
        for x, y in combinations(map(Q, range(1, int(w))), 2):
            for i in range(1, 9):
                a = Q(i, 8) * (w-x) / w
                lower = max(Q(0), 1 - y*(1-a)/x)
                upper = a*(w-y)/(w-x)
                for j in range(9):
                    yield w, x, y, a, lower + Q(j, 8)*(upper-lower)


def probes():
    yield from grid()
    for row in (
        "4 2 3 3/7 1/6", "7 4 5 1/3 1/6", "4 2 3 0 0", "4 2 3 1/4 0",
        "4 1 11/10 1/11 1/100000000", "7/2 5/4 11/4 1/4 1/15",
        "4 2 3 3/7 1/4", "4 2 3 3/7 0", "4 2 3 -1/5 0", "4 2 3 0 -1/3",
        "3 2 3 0 0", "4 2 2 0 0", "4 1/2 3 0 0", "4 2 3 2/3 1/3",
    ):
        yield tuple(map(Q, row.split()))


def main(project, reference):
    joint = run_path(str(reference))["joint"]
    rows = list(probes())
    stdin = "".join(" ".join(map(str, r)) + "\n" for r in rows)
    result = run(["lake", "env", "lean", "-DwarningAsError=true", "--run", "Pair.lean"],
                 cwd=project, input=stdin, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    refused = strict = longest = 0
    for index, (row, line) in enumerate(zip(rows, result.stdout.splitlines(), strict=True)):
        try:
            value, packing, _, jumps = joint(*row)
        except ValueError:
            if index < 11880:
                raise
            value = None
            refused += 1
        else:
            longest = max(longest, len(jumps))
            if index < 11880 and value < 2*packing/(1+row[0]):
                strict += 1
        actual = None if line == "none" else Q(line)
        if actual != value:
            raise ValueError(f"{row} returned {actual}, expected {value}")
    if refused != 8:
        raise ValueError(f"Expected 8 infeasible cases, got {refused}")
    print(f"{len(rows)} matches, {refused} infeasible or unordered, "
          f"{strict}/11880 strict losses on the grid, longest descent {longest}.")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("project", type=Path)
    cli.add_argument("reference", type=Path, nargs="?",
                     default=Path(__file__).with_name("product_profiles.py"))
    args = cli.parse_args()
    main(args.project, args.reference)
