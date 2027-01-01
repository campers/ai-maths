"""Recompute the 350 common orders of §§13–14 and 18 in factored notation.

Run with --csv to write rows to stdout, or --check FILE to compare with
a saved table. Each row specifies 2^(j+1) times an optimizing odd part.
At an odd switch the two parts differ by the single listed prime.
"""

from argparse import ArgumentParser
from contextlib import redirect_stdout
import csv
from io import StringIO
from pathlib import Path
import sys

from flint import fmpz

sys.path.insert(0, str(Path(__file__).resolve().parent))
from square_exchanges import check
from superchampions import candidates, second_bracket


def rows():
    if not __debug__:
        raise RuntimeError("The interval checks require Python assertions")
    first, square, identical = [], [], []
    output = []
    for j in range(4, 1025):
        # Reject a price outside the three sufficient cases as soon as a
        # higher switch is seen. Skipping a price never proves nonexistence.
        hits = []
        for p, h in candidates(j):
            hits.append((p, h))
            if h > 1 and j not in (6, 28, 37, 210):
                break
        else:
            assert hits == list(candidates(j, 257, 0, second_bracket))
            if not hits:
                identical.append(j)
                output.append((j, j+1, "both", "", ""))
                continue
            (p, h), = hits
            assert fmpz(p).is_prime()
            if h == 1:
                first.append(j)
            else:
                assert h == 2
                for i in (0, 1):
                    # Check both integer optima. Keep stdout available for CSV.
                    with redirect_stdout(StringIO()):
                        check(j, p, i)
                square.append(j)
            for side in ("permutation", "matrix"):
                output.append((j, j+1, side, p, h))
    assert first == [4, 12, 18, 80, 418] and square == [6, 28, 37, 210]
    assert len(identical) == 332 and len(output) == 350
    assert len({(v, side) for _, v, side, _, _ in output}) == len(output)
    return output


def table():
    data = StringIO()
    writer = csv.writer(data, lineterminator="\n")
    writer.writerow(("j", "valuation_at_two", "odd_part", "switch_prime", "switch_exponent"))
    writer.writerows(rows())
    return data.getvalue()


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--csv", action="store_true")
    mode.add_argument("--check", type=Path)
    args = parser.parse_args()
    result = table()
    if args.csv:
        sys.stdout.write(result)
    elif args.check.read_text(encoding="ascii") != result:
        raise ValueError("Saved common orders differ from the certified rows")
    else:
        print("All 350 common orders agree with", args.check)
