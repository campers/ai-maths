"""Exact threshold test for (4,68), (5,2905), (6,N) at order seven.

Use --last 197044 --at-least 0.20173, or run without arguments for the
regression cases. --compare also checks the general history solver.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from product_degrees import add, history, mul, polynomial, primitive, prime_witness, value

S = Q(587, 638)
L = Q(414, 95)
D = Q(65455, 308473)
DMIN = (2-S)/6
FIRST = 66822


def sign(x):
    return (x > 0) - (x < 0)


def linear(A, B, U, delta):
    """Sign of A*K+B where K = (U+sqrt(delta))/2."""
    assert delta > 0
    V = A*U + 2*B
    if A*V >= 0:
        return sign(A) or sign(V)
    return sign(A) * sign(A*A*delta - V*V)


def times(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def test(N, d):
    """Decide d_N >= d. Also return m, the first s_m <= K, if found.

    Integer matrix products use O(log log N) multiplications of matrices.
    This counts arithmetic operations, without bounding the cost of a bit.
    """
    N, d = Q(N), Q(d)
    if N < FIRST:
        raise ValueError("This formula requires N >= 66822.")
    if d <= DMIN:
        return True, None
    if d >= D:
        return False, None
    q, c = (N-6)/8352, 36/(N-6)
    U = 2+c-(6+c)*d
    delta = U*U-8*c*(1-d)
    assert linear(-1, S, U, delta) > 0
    assert linear(1, -Q(7, 10), U, delta) > 0
    bound = 1 + (floor(q).bit_length()-1)//2
    e, f = d.numerator, d.denominator
    # A = e M with integer entries. A^j (587,638) represents s_j.
    powers = [(e-f, 2*(f-e), -4*f, 8*f-16*e)]
    while len(powers) < bound.bit_length():
        powers.append(times(powers[-1], powers[-1]))
    row = (1, 0, 0, 1)
    j = 0
    for i in reversed(range(len(powers))):
        if j+(1 << i) > bound:
            continue
        P = times(row, powers[i])
        a, b, g, h = P
        top, bottom = 587*a+638*b, 587*g+638*h
        assert top > 0 and bottom > 0
        if linear(-bottom, top, U, delta) > 0:
            row, j = P, j+(1 << i)
    if j == bound:
        return False, None
    # (4,-1) adj(A^j) * (K,1) >= 4*(S+2)*(16*(f-e))^j/q.
    a, b, g, h = row
    rhs = 4*(S+2)*(16*(f-e))**j/q
    return linear(4*h+g, -4*b-a-rhs, U, delta) >= 0, j+1


def bracket(N, places=19):
    unit = 10**places
    lo, hi = floor(unit*DMIN), ceil(unit*D)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if test(N, Q(mid, unit))[0]:
            lo = mid
        else:
            hi = mid
    low, high = Q(lo, unit), Q(hi, unit)
    good, m = test(N, low)
    assert good and not test(N, high)[0]
    return low, high, m


def bridge_polynomial(N, n):
    """Eliminate K between the inverse product and its quadratic."""
    q, c = Q(N-6, 8352), Q(36, N-6)
    A, B, scale = (1,), (-Q(1, 4),), (1,)
    for _ in range(n):
        A, B = (add((1, mul(A, (8, -16))), (4, B)),
                mul(add((-2, A), (-1, B)), (1, -1)))
        scale = mul(scale, (16, -16))
    B = add((1, B), (-(S+2)/q, scale))
    assert len(A) == n+1 and sum(B) == 0
    F = add((1, mul(B, B)), (1, mul((2+c, -6-c), mul(A, B))),
            (2*c, mul((1, -1), mul(A, A))))
    assert sum(F) == 0 and len(F) <= 2*n+2
    return primitive(tuple(sum(F[:j]) for j in range(1, len(F))))


def boundary(n, multiplier):
    """Enclose the N where q=multiplier*P_n by direct rational substitution.

    At the boundary (t_n-5)*multiplier*P = R/232. A sign change
    supplies existence. Monotonicity in N gives uniqueness.
    """
    left, right = DMIN, D
    # Resolve integer endpoints even as both the interval and the
    # derivative of the product grow exponentially in n.
    for _ in range(100+4*n):
        mid = (left+right)/2
        ts, _, P, R = history("II", n, mid)
        if (ts[-1]-5)*multiplier*P*232 > R:
            left = mid
        else:
            right = mid
    ts, ss, pmax, rmax = history("II", n, left)
    us, vs, pmin, rmin = history("II", n, right)
    assert ts[-2] < 5 < us[-1] <= ts[-1] < Q(201, 40)
    assert (ts[-1]-5)*multiplier*pmax*232 > rmax
    assert (us[-1]-5)*multiplier*pmin*232 <= rmin
    lo = 6+8352*multiplier*pmin
    hi = 6+8352*multiplier*pmax
    assert lo >= FIRST and floor(lo) < lo <= hi < ceil(lo)
    return floor(lo)


def compare(N, lo, hi):
    from product_threshold import threshold
    args = (6, (3, 4, 5), (Q(1, 4), Q(1, 116), Q(36, N-6)))
    paths = threshold(*args, lo)
    assert paths and threshold(*args, hi) is None, (N, lo, hi)
    return len(paths[1].after)


def tests(run_compare):
    assert linear(1, -3, 2, 16) == linear(-1, 3, 2, 16) == 0
    assert linear(1, -2, 2, 16) == 1 and linear(-1, 2, 2, 16) == -1
    assert linear(0, 0, 2, 2) == 0 and linear(0, 1, 2, 2) == 1
    assert test(FIRST, DMIN)[0] and not test(10**100, D)[0]
    assert test(10**100, D-Q(1, 10**60))[0]
    assert not test(10**100, D-Q(1, 10**80))[0]
    previous = DMIN
    first, end, middle = FIRST, [], []
    for n in range(1, 9):
        last = boundary(n, L)
        next_start = boundary(n+1, Q(1))+1
        assert first < last < last+1 < next_start-1
        print(f"n={n}: ordinary [{first},{last}], intermediate [{last+1},{next_start-1}]")
        for N, extra in ((first, 0), (last, 0), (last+1, 1),
                         ((last+next_start)//2, 1), (next_start-1, 1)):
            lo, hi, m = bracket(N, 28)
            assert previous < lo and m == n+extra, (N, previous, lo, m)
            previous = hi
            f = (bridge_polynomial(N, n) if extra else
                 polynomial("II", n, Q(36, N-6)))
            assert len(f) == 2*n+1 and value(f, lo)*value(f, hi) <= 0
            if extra and N == (last+next_start)//2:
                p = prime_witness(f, 1000)
                assert p is not None
                print(f"  N={N}, prime={p}, degree {len(f)-1}")
                middle.append(p)
            if run_compare and (n <= 3 or (n == 4 and N == first)):
                jumps = compare(N, lo, hi)
                assert jumps == m
                print(f"  N={N} LP agrees, {jumps} jumps, lower {lo}")
        end.append((last, next_start))
        first = next_start
    assert middle == [7, 31, 17, 53, 109, 37, 53, 139]
    assert end[:2] == [(197043, 226779), (987916, 1069106)]
    print("40 brackets and polynomial signs checked, including all transitions through n=7")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=Q)
    parser.add_argument("--at-least", type=Q)
    parser.add_argument("--compare", action="store_true")
    args = parser.parse_args()
    if args.last is None:
        if args.at_least is not None:
            parser.error("--at-least requires --last")
        tests(args.compare)
    elif args.last < FIRST:
        parser.error("--last must be at least 66822")
    elif args.at_least is not None:
        ok, m = test(args.last, args.at_least)
        print(f"Dimension {'>=' if ok else '<'} {args.at_least}")
    else:
        left, right, m = bracket(args.last)
        print(f"{left} <= dimension < {right}")
