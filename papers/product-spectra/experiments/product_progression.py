"""Recheck the two finite tables of §11 with the original matrix (23).

Only exact arithmetic. This tests the finite calculations and the arithmetic
progressions. The argument about the large factor at 2 is separate.
"""

from fractions import Fraction
from itertools import product
from math import ceil, floor


def evaluate(p, a, b, z, t, end):
    """Return the matrices L^(2^k) and zeros of t P in F_p[w]/(w²-bw-a).

    The entries below are pairs in the basis (1,w). This uses neither the
    Cayley-Hamilton recurrence nor the scaled second coordinate of the proof.
    """
    def add(u, v):
        return (u[0] + v[0]) % p, (u[1] + v[1]) % p

    def scale(n, u):
        return (n * u[0]) % p, (n * u[1]) % p

    def mul(u, v):
        x, y = u
        r, s = v
        return (x*r + a*y*s) % p, (x*s + y*r + b*y*s) % p

    def dot(row, col):
        return add(mul(row[0], col[0]), mul(row[1], col[1]))

    L = (((p-1, 0), (2, 0)),
         (scale(pow(2, -1, p), add(z, (-15, 0))), add(z, (1, 0))))
    v = ((587 % p, 0), (638 % p, 0))
    states, zeros = [], set()
    for k in range(end + 1):
        states.append(L)
        e, half_j = (dot(row, v) for row in L)
        j = scale(2, half_j)
        # Multiply (25) by t before reducing, with c = 36/t.
        A = scale(t, add((15, 0), scale(-1, z)))
        B = add(scale(t, add(z, (-3, 0))), (72, 0))
        value = dot((e, j), (mul(A, e), add(scale(-2, mul(B, e)), scale(144, j))))
        if value == (0, 0):
            zeros.add(k)
        columns = tuple(zip(*L))
        L = tuple(tuple(dot(row, col) for col in columns) for row in L)
    assert states[4] == states[end]
    return zeros


def check_five():
    # w² = 2 is irreducible here. Inspect all elements of the field.
    roots = {k: set() for k in range(1, 16)}
    for z in product(range(5), repeat=2):
        for k in evaluate(5, 2, 0, z, 3, 16):
            if k in roots:
                roots[k].add(z)
    assert {k: r for k, r in roots.items() if r} == {
        4: {(2, 2), (2, 3)}, 7: {(0, 1), (0, 4)}, 10: {(3, 2), (3, 3)}
    }
    assert all(y for pairs in roots.values() for _, y in pairs)
    print("5   25 matrix periods and 375 evaluations. No linear factor.")
    print("    Quadratic roots at k = 4, 7, 10 in the first period.")
    return set(k for k, r in roots.items() if r)


def check_eleven(missed):
    # Test all monic quadratic divisors, including split and repeated ones.
    checks = {k for k in range(4, 64) if k % 12 in missed}
    assert len(checks) == 15
    hits = set()
    for a, b in product(range(11), repeat=2):
        zeros = evaluate(11, a, b, (0, 1), 9, 64)
        assert not checks & zeros
        hits.update(zeros & set(range(1, 64)))
    assert hits == {2, 20, 23, 24, 27, 30, 32, 50, 53, 54, 57, 60, 62}
    # Eleven alone cannot do the job. The linear factor Z-4 always survives.
    assert set(range(1, 65)) <= evaluate(11, 0, 0, (4, 0), 9, 64)
    print("11  121 matrix periods and 1,815 relevant evaluations. No quadratic factor.")
    print("    Z-4 survives at every index. At k = 2 even a quadratic survives.")


def check_blocks():
    """Compare the offsets of SevenBlocks with direct 2-adic valuation counts."""
    for start in range(66822, 66822 + 32):
        for length in range(3*32 + 1):
            hits = set()
            for n in range(start, start + length):
                t = n - 6
                if (t & -t) in (4, 8, 16):
                    hits.add(n)
            assert hits == {n for n in range(start, start+length)
                            if n % 4 == 2 and n % 32 != 6}
            selected = {start + (42 + 4*i - start % 32) % 32 + 32*j
                        for i in range(7) for j in range(length//32)}
            assert selected <= hits and len(selected) == 7*(length//32)
            if length % 32 == 0:
                assert selected == hits
    # A block of length 31 starting just after residue 10 has six candidates.
    assert sum(1 for n in range(66827, 66827+31)
               if n % 4 == 2 and n % 32 != 6) == 6
    print("32 starting residues and 97 lengths. Seven candidates per complete block.")


def progressions():
    ell = Fraction(414, 95)
    for p, t, bad in ((5, 3, 2), (11, 9, 6)):
        assert (144 - 2*t) * 1863**2 % p
        assert (144 - 2*bad) * 1863**2 % p == 0
    for k in range(1, 13):
        n = 2**k
        x = ell**n
        for step, residue, start, length in ((80, 14, 209, 100), (880, 334, 19, 8)):
            low = residue + step*ceil(start*x)
            high = low + step*floor(length*x)
            assert 2*x < Fraction(low-6, 8352) <= Fraction(high-6, 8352) <= 3*x
            assert step % 80 == 0 and (low-6) % 16 == 8 and (low-6) % 5 == 3
            if step == 880:
                assert (low-6) % 11 == 9
                if k <= 3:
                    print(f"n = {n:2d}   N = {low:,} to {high:,} by 880   degree {2*n}")
    print("24 endpoint pairs checked in rational arithmetic through n = 4,096.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled")
    check_eleven(check_five())
    check_blocks()
    progressions()
