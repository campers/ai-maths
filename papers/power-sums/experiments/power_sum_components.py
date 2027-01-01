"""Compare Table 1 with 67 plane projections over the field of 1009 elements."""

import csv
import sys
from argparse import ArgumentParser
from io import StringIO
from itertools import combinations
from math import gcd
from pathlib import Path
from shutil import which
from subprocess import run

P = 1009
CENTER = (1, 7, 13, 41)
EXTRA = [
    (2, 10),
    (2, 11),
    (2, 14),
    (2, 17),
    (2, 20),
    (2, 23),
    (2, 29),
    (2, 32),
    (2, 44),
    (2, 56),
    (3, 11),
    (3, 12),
    (3, 13),
    (3, 15),
    (3, 18),
    (3, 21),
    (4, 10),
    (4, 11),
    (4, 12),
    (4, 16),
    (4, 28),
    (5, 11),
    (5, 14),
    (6, 10),
    (6, 12),
    (6, 15),
    (7, 11),
    (8, 11),
    (8, 13),
    (9, 11),
    (10, 13),
]
PAIRS = sorted([*combinations(range(1, 10), 2), *EXTRA])


def predicted_degrees(a, b):
    """Component degrees from Table 1, including the pairing lines."""
    h = gcd(a, b)
    u, v = a // h, b // h
    m = h * h
    if u % 2 == v % 2 == 1:
        lines = [1] * (3 * m)
        if (u, v) == (1, 3):
            return lines
        if (u, v) == (1, 7) and h % 2 == 0:
            return lines + [2 * m, 2 * m]
        return lines + [(u * v - 3) * m]
    if (u, v) == (2, 5):
        return [2 * m, 8 * m]
    if (u, v) == (1, 4) and h % 2 == 0:
        return [2 * m, 2 * m]
    return [u * v * m]


# On the slice y=j, B contains the distinct rational roots of f(x,j).
# A drop in degree after taking the gcd with the derivative detects a
# simple root, hence a smooth rational point of this plane factor.
PRELUDE = """
ring R=PRIME,(x,y,t),dp;
map exchange=R,y,x,t;
poly testSwap=x+2*y;
if (exchange(testSwap)!=2*x+y) {ERROR("invalid swap");}
proc witness(poly f) {
  int j;
  poly A; poly B;
  for (j=0;j<PRIME;j++) {
    A=subst(f,y,j);
    if (deg(A)>0) {
      B=gcd(A,x^PRIME-x);
      if (deg(B)>deg(gcd(B,diff(A,x)))) {return(j);}
    }
  }
  return(-1);
}
""".replace("PRIME", str(P))


def projection(binary, a, b):
    """Project from CENTER using the chart (t,1+i*t,x+j*t,y+k*t)."""
    _, i, j, k = CENTER

    def power_sum(e):
        if sum(pow(c, e, P) for c in CENTER) % P == 0:
            raise ValueError(f"Projection center lies on the surface of degree {e}")
        return f"t^{e}+(1+{i}*t)^{e}+(x+{j}*t)^{e}+(y+{k}*t)^{e}"

    program = (
        PRELUDE
        + f"""
poly A={power_sum(a)};
poly B={power_sum(b)};
poly W=resultant(A,B,t);
print(deg(W));
list L=factorize(W);
poly C=1;
poly f;
int l;
int z;
for (l=1;l<=size(L[1]);l++) {{
  f=L[1][l];
  C=C*f^L[2][l];
  if (deg(f)>0) {{
    z=witness(f);
    if (z<0) {{z=witness(exchange(f));}}
    print(string(deg(f))+" "+string(L[2][l])+" "+string(z));
  }}
}}
print(C==W);
quit;
"""
    )
    result = run(
        [binary, "-q", "--no-rc", "--random=1"],
        text=True,
        input=program,
        timeout=90,
        capture_output=True,
        check=True,
    )
    lines = result.stdout.splitlines()
    if result.stderr or len(lines) < 3 or lines[-1] != "1":
        raise ValueError(
            f"({a},{b}) failed to reconstruct the resultant. "
            f"Singular output: {result.stderr or result.stdout}"
        )
    degree = int(lines[0])
    factors = []
    for line in lines[1:-1]:
        d, multiplicity, witness_slice = map(int, line.split())
        if multiplicity != 1:
            raise ValueError(f"({a},{b}) repeated factor of degree {d}")
        if not 0 <= witness_slice < P:
            raise ValueError(f"({a},{b}) no smooth point found on a degree-{d} factor")
        factors.append(d)
    if degree != a * b or sum(factors) != degree:
        raise ValueError(
            f"({a},{b}) expected degree {a * b}, got {degree} with {factors}"
        )
    return degree, sorted(factors)


def compute(binary):
    if len(PAIRS) != 67 or len(set(PAIRS)) != 67:
        raise ValueError("Expected 67 distinct pairs")
    buffer = StringIO()
    writer = csv.writer(buffer, lineterminator="\n")
    writer.writerow(["a", "b", "degree", "factor_count", "factor_degrees"])
    for a, b in PAIRS:
        degree, factors = projection(binary, a, b)
        expected = predicted_degrees(a, b)
        if factors != expected:
            raise ValueError(f"({a},{b}) Table 1 predicts {expected}, got {factors}")
        writer.writerow([a, b, degree, len(factors), " ".join(map(str, factors))])
    return buffer.getvalue()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--singular", default="Singular", help="Singular executable")
    parser.add_argument(
        "--csv",
        action="store_true",
        help="write the computed rows to stdout instead of comparing the saved CSV",
    )
    args = parser.parse_args()
    binary = which(args.singular)
    if not binary:
        parser.error("Install Singular or supply its executable with --singular PATH.")
    output = compute(binary)
    if args.csv:
        sys.stdout.write(output)
        return
    saved = Path(__file__).with_suffix(".csv")
    if output != saved.read_text(encoding="utf-8"):
        raise SystemExit(
            f"Results differ from {saved.name}. Run with --csv to inspect them."
        )
    print(f"All {len(PAIRS)} projections agree with Table 1 and {saved.name}.")


if __name__ == "__main__":
    main()
