"""Recompute the eight optional Lean data modules in §12.

Run with --check formal from the paper directory. --write takes a new directory. Python finds
candidate roots. The proofs use the saved numerals and do not invoke Python.
"""
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from product_degree_audit import CUTS, equations

STEP = 1 << 19


def power_data(d, p):
    """Choose F_p[Y]/(Y^d-g) with Y^p = eY for e of order d."""
    for g in range(2, p):
        e = pow(g, (p-1)//d, p)
        if all(pow(e, i, p) != 1 for i in range(1, d)):
            break
    else:
        raise ValueError((p, d))
    assert pow(e, d, p) == 1
    # If u^d = g*t^d then (u/t)^d = g.
    back = {pow(t, d, p)*g % p: pow(t, -1, p) for t in range(1, p)}
    return g, [pow(e, -i, p) for i in range(d)], back


def root(f, p, data):
    """Write X as a polynomial h(Y) with nonzero linear coefficient.

    A failed attempt says nothing about the polynomial over Q. In particular
    the projection onto the e-eigenspace can be zero.
    """
    d = len(f)-1
    if not f[0] or not f[-1]:
        return None
    _, weights, back = data
    # Pack degree < d polynomials as w-bit digits for exact convolution.
    w = ((d+1)*p*p).bit_length()
    mask = (1 << w)-1
    shifts = range(0, d*w, w)
    higher = range(d*w, (2*d-1)*w, w)

    def pack(v):
        return sum(a << j for a, j in zip(v, shifts))

    def digits(a):
        return [(a >> j) & mask for j in shifts]

    def reduce(v):
        return sum((((v >> j) & mask) % p) << j for j in shifts)

    # The images of X^d, ..., X^(2d-2) in F_p[X]/f.
    inv = -pow(f[-1], -1, p)
    v0 = [c*inv % p for c in f[:-1]]
    high = [pack(v0)]
    vec = v0
    for _ in range(2, d):
        vec = [(a+b*vec[-1]) % p for a, b in zip([0]+vec, v0)]
        high.append(pack(vec))

    def mul(a, b):
        u = a*b
        v = sum(r*(((u >> j) & mask) % p) for r, j in zip(high, higher))
        return sum(((((v >> j) & mask)+((u >> j) & mask)) % p) << j for j in shifts)

    x = 1 << w
    xp = x
    for bit in bin(p)[3:]:
        xp = mul(xp, xp)
        if bit == "1":
            xp = mul(xp, x)
    columns = [1, xp]
    for _ in range(2, d):
        columns.append(mul(columns[-1], xp))
    orbit = [x, xp]
    for _ in range(2, d+1):
        orbit.append(reduce(sum(a*b for a, b in zip(digits(orbit[-1]), columns))))
    if orbit[-1] != x or x in orbit[1:-1]:
        return None
    u = reduce(sum(a*b for a, b in zip(weights, orbit)))
    powers = [1, u]
    for _ in range(2, d+1):
        powers.append(mul(powers[-1], u))
    s = back.get(powers[-1])
    if not s:
        return None

    # Solve X = sum h_i (s*u)^i in the power basis.
    columns = [digits(reduce(a*pow(s, i, p))) for i, a in enumerate(powers[:-1])]
    mat = [list(row)+[int(j == 1)] for j, row in enumerate(zip(*columns))]
    for i in range(d):
        k = next((j for j in range(i, d) if mat[j][i]), None)
        if k is None:
            return None
        mat[i], mat[k] = mat[k], mat[i]
        b = pow(mat[i][i], -1, p)
        mat[i] = [c*b % p for c in mat[i]]
        for j in range(d):
            if j != i and mat[j][i]:
                mat[j] = [(a-mat[j][i]*c) % p for a, c in zip(mat[j], mat[i])]
    h = [row[-1] for row in mat]
    return h if h[1] else None


def test(f, p, g, h):
    """Check the proposed root with the same radix as SweepTest.lean."""
    d = len(h)
    radix = 1 << 448
    y = sum(a << (448*i) for i, a in enumerate(h))
    v = sum(a*y**i for i, a in enumerate(f)) % (radix**d-g)
    return f[0] and h[1] and all((v >> (448*i)) % radix % p == 0 for i in range(d))


def row(index):
    """Cover the offsets i = N-start by congruences i mod p."""
    start, end = CUTS[index:index+2]
    n, side = 1+index//2, index % 2
    d = 2*n
    co = equations(n, side)
    width = end-start
    output = []
    status = (1 << width)-1
    for p in range(1+d, 65535, d):
        if any(p % a == 0 for a in range(2, isqrt(p)+1)):
            continue
        data = power_data(d, p)
        if isinstance(status, int) and status.bit_count() <= max(1500, p):
            status = {8*i+j for i, c in enumerate(status.to_bytes((width+7)//8, "little"))
                      if c for j in range(8) if c >> j & 1}
        classes = range(p) if isinstance(status, int) else sorted({i % p for i in status})
        valid = {}
        for i in classes:
            t = (start-6+i) % p
            f = [(a+b*t+c*t*t) % p for a, b, c in co]
            h = root(f, p, data)
            if h:
                assert test(f, p, data[0], h)
                valid[i] = h
        if not valid:
            continue
        output.append((p, data[0], list(valid.items())))
        if isinstance(status, int):
            part = bytes(sum(1 << j for j in range(8) if (8*i+j) % p not in valid)
                         for i in range(p))
            status &= int.from_bytes(part*((width+8*p-1)//(8*p)), "little")
        else:
            status = {i for i in status if i % p not in valid}
        if not status:
            break
    if status:
        raise ValueError(f"Incomplete coverage for interval {index}")
    return {"n": n, "side": side, "first": start, "width": width, "coeff": co,
            "data": output}


def numbers(items, cols=3):
    lines = ["   "+", ".join(items[i:i+cols]) for i in range(0, len(items), cols)]
    return "[\n"+",\n".join(lines)+"]"


def merge(seq):
    if len(seq) == 1:
        return seq[0]
    j = len(seq)//2
    return f"(join {merge(seq[:j])}\n    {merge(seq[j:])})"


def write(row):
    """Produce declarations and kernel checks. Each mask is proved from its roots."""
    n = row["n"]
    branch = "Short" if row["side"] else "Full"
    name = f"{branch}{n}"
    start, w = row["first"]-6, row["width"]
    max_width = min(STEP, w)
    blocks = []
    checks = []
    proofs = []
    q = numbers([str(tuple(x)) for x in row["coeff"]], 1)
    out = [f"""module

public import SweepCover
import Mathlib.Tactic.NormNum.Prime

/-! Residue certificates for {start+6} ≤ N ≤ {start+5+w}.
Generated by product_certificates.py. Lean checks the roots and coverage by kernel reduction. -/

public section
namespace Sumsets.Spectra.IntegerFamily.Certificates.{name}

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

@[expose] def coeffs : List Triple := {q}
"""]
    for p, g, rows in row["data"]:
        k = ((max_width+p-1)//p).bit_length()
        assert p+max_width <= p*2**k
        m = (1 << p)-1-sum(1 << r for r, _ in rows)
        codes = [str(i+sum(a << (16*j+16) for j, a in enumerate(h))) for i, h in rows]
        out.append(f"""@[expose] def mask{p} : Pattern := ({p},{k},0x{m:x})
@[expose] def roots{p} : List ℕ := {numbers(codes)}

theorem valid{p} : Safe coeffs {2*n} {start} mask{p} :=
  certify (g:={g}) roots{p} (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
""")
        blocks.append(f"mask{p}")
        checks.append(f"valid{p}")
    h = "List.forall_mem_nil _"
    for v in reversed(checks):
        h = f"List.forall_mem_cons.mpr ⟨{v},\n    {h}⟩"
    out.append(f"""@[expose] def patterns : List Pattern := {numbers(blocks, 7)}

theorem verified : ∀ a ∈ patterns, Safe coeffs {2*n} {start} a :=
  {h}
""")
    for i, u in enumerate(range(0, w, STEP)):
        v = min(w, u+STEP)
        out.append(f"""theorem part{i} : Covered patterns {u} {v} :=
  segment (by decide +kernel)
""")
        proofs.append(f"part{i}")
    out.append(f"""theorem proved {{i : ℕ}} (hi : i < {w}) :
    sufficient coeffs {2*n} {start} i :=
  cover {merge(proofs)} verified hi

end Sumsets.Spectra.IntegerFamily.Certificates.{name}""")
    return "Sweep"+name+".lean", "\n".join(out)+"\n"


def main():
    cli = ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", type=Path, help="Compare all eight modules in this directory")
    mode.add_argument("--write", type=Path, help="Create a new directory of modules")
    opts = cli.parse_args()
    if opts.write:
        opts.write.mkdir()
    total = 0
    for index in range(2, 10):
        result = row(index)
        name, source = write(result)
        if opts.write:
            with (opts.write / name).open("xb") as out:
                out.write(source.encode())
        elif (opts.check / name).read_bytes() != source.encode():
            raise ValueError(f"{name} does not match")
        count = sum(len(rows) for _, _, rows in result["data"])
        total += count
        print(name, result["width"], "integers,", count, "classes", flush=True)
    print(f"Checked {CUTS[-1]-CUTS[2]} integers with {total} residue certificates.")


if __name__ == "__main__":
    main()
