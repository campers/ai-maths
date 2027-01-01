"""Prime switches at a common slope, Nicolas (2000), pp. 182–183.

A certificate of no switch uses interval inequalities, small prime divisions
and Fermat witnesses for composites. A candidate of unknown primality is
retained. In particular the program never certifies equality by a failed
search for primes. Run without optimisation with python-flint 0.9.0.
"""

from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import sys

from flint import arb, ctx, fmpz

sys.path.insert(0, str(Path(__file__).resolve().parent))
from landau import cost, primes


def finite_700():
    ctx.prec = 120
    assert 700 * arb(10000).log() < 9999
    rows = []
    for i in [0, 1]:
        row = {}
        for p in primes(10000):
            f = arb(p).log() * 700
            a, q, old = 0, 1, 0
            while True:
                c = cost(p, q*p, i)
                if c-old > f:
                    break
                assert c-old < f
                a, q, old = a+1, q*p, c
            if a:
                row[p] = a
        rows.append(row)
        d = sum(cost(p, p**a, i) for p,a in row.items())
        print('matrix' if i else 'permutation',d,'primes',len(row),
              'last',max(row),'exponents at 2,3,5,7,11,13',list(row.values())[:6])
        assert d == (2269687,2268016)[i]
    assert rows[0][2] == 9 and rows[1][2] == 10
    assert rows[0] | {2:10} == rows[1]
    ps = primes(128)[2:]
    t = sum(1+800000000//(69*((p**8).bit_length()-1)*(p-1)) for p in ps)
    print('millionths through 128', t, 'tail bound', Fraction(29,65))
    assert t < 480000
    assert Fraction(t,10**6)+Fraction(29,65) < Fraction(93,100)


def slopes(j, wide):
    # Logs of the lower and upper slopes. For j=2^k-k, X=2^(2^k),
    # the upper one can be enlarged by the factor (1+1/X).
    beta = j*arb(2).log() - arb(2).log().log()
    return beta, beta + ((arb(1)/wide).log1p() if wide else 0)


def log_cutoff(v,h,s):
    # h=1 gives v and v-1. Other h give (v-1)^s v^(h-s).
    a = s-1 if h==1 else s
    u = arb(v).log()
    return (h-a)*u + a*arb(v-1).log() - u.log()


def exponent(p,s,b):
    # p is an odd prime. All ties with 2^j/log 2 or its rational
    # multiple are excluded by irrationality of log p/log 2.
    u = arb(p).log()
    if log_cutoff(p,1,s)>b:
        return 0
    assert log_cutoff(p,1,s)<b
    v = (b + u.log() - s*(-arb(1)/p).log1p())/u
    k = v.floor().unique_fmpz()
    assert k is not None
    return max(1,int(k))


def possible(p, ps):
    # Every rejection proves compositeness.
    if any(p%q == 0 for q in ps):
        return False
    x = fmpz(p)
    return all(pow(fmpz(a),x-1,x)==1 for a in (2,3,5))


def first_bracket(j,h,base,ps,wide):
    # Locate the root without the corrections 1-1/v by Newton in log v.
    # Only the two integer endpoint comparisons are used in the proof.
    ctx.prec = (j+h-1)//h+100
    b,c = slopes(j,wide)
    t = b/h
    for _ in range(3+ctx.prec.bit_length()):
        t = (t-(t*h-t.log()-b)/(h-1/t)).mid()
    m = int(t.exp().mid().floor().unique_fmpz())
    assert m >= 3
    lo,hi = (m-1,m+5) if h==1 else (m,m+3)
    assert log_cutoff(lo,h,1)<b and log_cutoff(hi,h,2)>c, (j,h)
    for p in range(lo+1,hi):
        if p<base or any(p%q==0 for q in ps):
            continue
        if log_cutoff(p,h,1)<b or log_cutoff(p,h,2)>c:
            continue
        if possible(p,ps):
            assert log_cutoff(p,h,1)>b and log_cutoff(p,h,2)<c
            yield p,h


def second_bracket(j,h,base,ps,wide):
    # Different root, variable and bracket. Compute the last integer
    # accepted by the second test. For h>=2 only that integer can switch.
    ctx.prec = (j+h-1)//h+175
    b,c = slopes(j,wide)
    a = 1 if h==1 else 2
    v = ((c+(c/h).log())/h).exp().mid()
    for _ in range(4+ctx.prec.bit_length()):
        u = v.log()
        r = (h-a)*u + a*(v-1).log() - u.log() - c
        v = (v-r/((h-a-1/u)/v+a/(v-1))).mid()
    k = int(v.floor().unique_fmpz())
    assert log_cutoff(k,h,2)<c and log_cutoff(k+1,h,2)>c
    cut = k-1 if h>=2 else k-3
    assert log_cutoff(cut,h,1)<b
    for p in range(max(cut+1,base),k+1):
        if log_cutoff(p,h,1)<b:
            continue
        if possible(p,ps):
            assert log_cutoff(p,h,1)>b and log_cutoff(p,h,2)<c
            yield p,h


def candidates(j,base=101,wide=0,method=first_bracket):
    ctx.prec = 160
    b,c = slopes(j,wide)
    ps = primes(base-1)
    for p in ps[1:]:
        a,z = exponent(p,1,b),exponent(p,2,c)
        assert 0<=z-a<=1
        if z>a:
            yield p,z
    # For each h>=1 the two thresholds increase on [3,infinity).
    k = exponent(base,2,c)
    for h in range(k,0,-1):
        yield from method(j,h,base,ps,wide)


def powers_of_two(last):
    # Endpoints t_j that are integers. With wide=X the certificate
    # also controls odd primes for the two printed sums on the window.
    for k in range(4,last+1):
        j = (1<<k)-k
        x = 1 << (1<<k)
        a = list(candidates(j,101,x))
        b = list(candidates(j,257,x,second_bracket))
        assert sorted(a)==sorted(b)
        print('k',k,'j',j,'possible odd switches',
              [(str(p) if p<10**12 else str(p.bit_length())+' bits',h) for p,h in a],
              flush=True)


def direct_control():
    # Do not use the exponent formula or either Newton iteration.
    ps = primes(400000)
    for j in range(4,15):
        ctx.prec = 120
        b,_ = slopes(j,0)
        assert log_cutoff(400000,1,2)>b
        direct = []
        for p in ps[1:]:
            if log_cutoff(p,1,2)>b:
                break
            h = 1
            while log_cutoff(p,h,2)<b:
                if log_cutoff(p,h,1)>b:
                    direct.append((p,h))
                else:
                    assert log_cutoff(p,h,1)<b
                h += 1
            assert log_cutoff(p,h,2)>b
        assert direct == sorted(candidates(j))
        assert direct == sorted(candidates(j,257,0,second_bracket))
    print('direct comparison j=4 to 14 passed',flush=True)


def survey(last):
    ok, no, unknown = [], [], []
    for j in range(4,last+1):
        r = next(candidates(j),None)
        if r is None:
            ok.append(j)
        elif r[0].bit_length()<=512 and fmpz(r[0]).is_prime():
            no.append(j)
        else:
            unknown.append(j)
    print('dyadic sample 4 to',last,'yes',len(ok),'no',len(no),'unresolved',len(unknown),unknown)
    print('first and last successes',ok[:8],ok[-8:],flush=True)
    assert len(ok)+len(no)+len(unknown)==last-3
    if last==1024:
        assert (len(ok),len(no),unknown)==(332,689,[])
        assert ok[:8]==[7,14,20,21,23,25,26,31]


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--last', type=int, default=10)
    ap.add_argument('--survey', type=int, default=256)
    args = ap.parse_args()
    finite_700()
    direct_control()
    powers_of_two(args.last)
    survey(args.survey)
