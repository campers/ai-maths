"""An independent check of the 93,812,981-integer degree calculation.

No other project imports. Use the order-seven interval endpoints of C1266.
Recover polynomial coefficients by interpolation in X=d/(1-d), then use
linear algebra on the Frobenius map. Python 3.11+, standard library.
"""
from math import factorial, isqrt


# Inclusive N ranges are fixed inputs to this audit. product_tail.py
# independently encloses the equations that specify these endpoints.
CUTS = (66822, 197044, 226779, 987917, 1069106, 4658579,
        4837054, 21078834, 21412542, 93313039, 93879803)


def at(n, second, x, m):
    """Direct matrix evaluation. Clear 36/m and the denominator 11."""
    if second:
        u, v = 44, -11
        for _ in range(n):
            u, v = (8-8*x)*u+(4+4*x)*v, -2*u-v
        p = 4*16**n*7452*36-m*v
        return (1+x)*p*p-((2-4*x)*m+36)*p*u+72*m*u*u
    p, q = 587, 638
    for _ in range(n):
        p, q = 2*q-p, (8-8*x)*q-(4+4*x)*p
    return m*(1+x)*p*p-((2-4*x)*m+36)*p*q+72*q*q


def interpolate(values):
    """Newton forward interpolation, in ascending powers."""
    coeff = [0]*len(values)
    basis = [1]
    for j in range(len(values)):
        a, r = divmod(values[0], factorial(j))
        assert r == 0
        for i, b in enumerate(basis):
            coeff[i] += a*b
        basis = [b-j*c for b, c in zip([0]+basis, basis+[0])]
        values = [b-a for a, b in zip(values, values[1:])]
    return coeff


def equations(n, second):
    # The degree bounds in X and m are 2n and 2.
    samples = [[at(n, second, x, m) for m in range(3)] for x in range(2*n+1)]
    rows = [interpolate(row) for row in samples]
    columns = [interpolate(col) for col in zip(*rows)]
    result = list(zip(*columns))
    for x, m in ((-3, 55), (2*n+3, -89)):
        assert sum((a+b*m+c*m*m)*x**i for i, (a, b, c) in enumerate(result)) == at(n, second, x, m)
    return result


def rank(columns, p):
    pivots = {}
    for u in columns:
        while any(u):
            i = next(i for i, v in enumerate(u) if v)
            if i not in pivots:
                inv = pow(u[i], -1, p)
                pivots[i] = [v*inv % p for v in u]
                break
            u = [(a-u[i]*b) % p for a, b in zip(u, pivots[i])]
    return len(pivots)


def single_factor(coeff, p):
    """An injective Frobenius with a 1-dimensional fixed space suffices.

    Injectivity excludes nilpotents, hence repeated factors. Two distinct
    factors would give two independent idempotents by the Chinese remainder
    theorem, both fixed by Frobenius.
    """
    if not coeff[-1]:
        return False
    d = len(coeff)-1
    normal = -pow(coeff[-1], -1, p)
    # X^d is the linear combination below. Precompute through X^(2d-2).
    high = [[a*normal % p for a in coeff[:-1]]]
    for _ in range(d-2):
        u = high[-1]
        high.append([(a+u[-1]*b) % p for a, b in zip([0]+u, high[0])])
    # Pack base-2^w digits to multiply small polynomials without carry.
    w = (d*p*p).bit_length()
    mask = (1 << w)-1
    reductions = [sum(b << (w*i) for i, b in enumerate(row)) for row in high]

    def multiply(a, b):
        u = a*b
        # Reduce the convolution coefficients mod p before combining.
        parts = [(u >> (w*i) & mask) % p for i in range(d, 2*d-1)]
        v = sum(a*b for a, b in zip(reductions, parts))
        # Unpack separately so the two partial sums cannot carry.
        return sum((((v >> (w*i) & mask)+(u >> (w*i) & mask)) % p) << (w*i)
                   for i in range(d))

    xp = 1 << w
    for bit in bin(p)[3:]:
        xp = multiply(xp, xp)
        if bit == "1":
            xp = multiply(xp, 1 << w)
    col = 1
    columns = []
    for j in range(d):
        columns.append([col >> (w*i) & mask for i in range(d)])
        if j+1 < d:
            col = multiply(col, xp)
    assert all(len(c) == d for c in columns)
    if rank(columns, p) != d:
        return False
    for j, vec in enumerate(columns):
        vec[j] = (vec[j]-1) % p
    return rank(columns, p) == d-1


def unproved(poly, start, end):
    """Work with actual N's, recording one byte per integer then a set."""
    data = bytearray([1])*(end-start)
    sparse = None
    for p in range(3, 1800, 2):
        if any(p % a == 0 for a in range(2, isqrt(p)+1)):
            continue
        if sparse is None and data.count(1) < 15000:
            sparse = set()
            i = data.find(1)
            while i != -1:
                sparse.add(start+i)
                i = data.find(1, i+1)
            data = None
        classes = range(p) if sparse is None else {N % p for N in sparse}
        proved = set()
        for k in classes:
            m = (k-6) % p
            if m and single_factor([(a+b*m+c*m*m) % p for a, b, c in poly], p):
                if sparse is None:
                    i = (k-start) % p
                    length = (end-start-i+p-1)//p
                    data[i::p] = bytes(length)
                else:
                    proved.add(k)
        if sparse is not None:
            sparse = {N for N in sparse if N % p not in proved}
            if not sparse:
                return set()
    assert sparse is not None
    return sparse


def main():
    # Controls include a repeated linear factor and a product of two
    # coprime irreducible quadratics over F_3.
    assert single_factor([1, 0, 1], 3)
    assert not single_factor([1, 1, 1], 3)
    assert not single_factor([2, 1, 0, 1, 1], 3)
    assert not single_factor([1, 1, 0], 3)
    drops = []
    for i, (start, end) in enumerate(zip(CUTS, CUTS[1:])):
        n = 1+i//2
        poly = equations(n, bool(i % 2))
        if n == 1:
            for N in range(start, end):
                m = N-6
                a, b, c = (a+b*m+c*m*m for a, b, c in poly)
                delta = b*b-4*a*c
                assert delta > 0 and c
                if isqrt(delta)**2 == delta:
                    drops.append(N)
        else:
            assert unproved(poly, start, end) == set()
        print(f"{start}..{end-1} complete")
    assert drops == [152772]
    print(f"Checked {CUTS[-1]-CUTS[0]} inputs. Degree drops at {drops}.")


if __name__ == "__main__":
    main()
