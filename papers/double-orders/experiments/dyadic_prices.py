"""Certify when first-power switches suffice for common orders.

Independently tabulate the near-rational approximations of log_2 p.
The power cutoff in the finite grid is a stress test only.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import log, log2, ceil, prod
from pathlib import Path
import sys

from flint import arb, ctx, fmpz

sys.path.insert(0, str(Path(__file__).resolve().parent))
from superchampions import candidates, second_bracket, exponent, slopes
from landau import primes, cost, maxima


def only_first(t):
    # Both generators enumerate higher exponents first except in their
    # direct small-prime prefix. Filter before early exit.
    a = []
    for p, h in t:
        if h>=2:
            if p.bit_length()<=512 and fmpz(p).is_prime():
                return None
            return "unknown"
        a.append(p)
    return a


def examine(end):
    empty, extra, excluded, unknown = [], [], [], []
    for j in range(4, end+1):
        a = only_first(candidates(j))
        if a is None:
            excluded.append(j)
        elif a=="unknown":
            unknown.append(j)
        elif not a:
            empty.append(j)
        else:
            b = only_first(candidates(j,257,0,second_bracket))
            assert a==b and len(a)==1
            state = (a[0].bit_length()<=512 and bool(fmpz(a[0]).is_prime()))
            extra.append((j,a[0],state))
    print('prices',end-3,'empty',len(empty),'first only',len(extra),
          'higher',len(excluded),'unknown',unknown)
    print('extra (index,prime,proven)',extra,flush=True)
    assert len(empty)+len(extra)+len(excluded)+len(unknown)==end-3
    if end==1024:
        assert len(empty)==332 and len(excluded)==684 and not unknown
        assert [j for j,_,_ in extra]==[4,12,18,80,418]
        assert all(certified for _,_,certified in extra)


def direct():
    # Exhaust the two optima at separate dimensions, using the permutation
    # product and the matrix product as the candidate odd part in turn.
    ps = primes(1000)
    x = []
    for j in range(4,7):
        ctx.prec=150
        z = slopes(j,0)[0]
        assert 2**j*arb(1000).log()/arb(2).log()<999
        a,b = [[exponent(p,s,z) for p in ps[1:]] for s in (1,2)]
        assert [i for i in candidates(j) if i[1]>=2] or all(
            u==v or (u==0 and v==1) for u,v in zip(a,b))
        if any(u!=v and (u,v)!=(0,1) for u,v in zip(a,b)):
            continue
        for row in [a,b]:
            for e in (j,j+1,j+2):
                fac = [(2,2**e)]+[(p,p**v) for p,v in zip(ps[1:],row) if v]
                m = prod(q for p,q in fac)
                d = [sum(cost(p,q,i) for p,q in fac) for i in (False,True)]
                x.append((j,e,d,m))
                if e==j+1:
                    print('common',j,d,m)
    if not x:
        print('no small direct positive control')
        return
    for idx in (0,1):
        cap = max(v[idx] for j,e,v,m in x)
        vals = maxima(cap,idx)
        for j,e,v,m in x:
            if j+idx<=e<=j+1+idx:
                assert vals[v[idx]]==m
    print('direct price indices',sorted({z[0] for z in x}),'rows',len(x))


def narrow(j, cap):
    # Dirichlet approximation and actual hit counts. Here Q bounds the
    # full exponent range. Use high precision to check residues.
    ctx.prec = 160
    ps = primes(cap)
    logtwo = arb(2).log()
    for exp2 in range(2,cap.bit_length()-1):
        P = 2**exp2
        if P*2>cap:
            break
        Q = ceil(4*j/log2(P))
        hit,near,small = 0,0,0
        for p in ps:
            if not P<=p<2*P:
                continue
            x = arb(p).log()/logtwo
            # A nearest rational need not minimize |b*x-a|. Use the last
            # continued fraction convergent, then verify the inequality.
            den,num = 2**48, round(float(x)*2**48)
            h0,h1,k0,k1 = 0,1,1,0
            while den:
                c, rem = divmod(num,den)
                if c*k1+k0>Q:
                    break
                h0,h1,k0,k1 = h1,c*h1+h0,k1,c*k1+k0
                num,den = den,rem
            rat = Fraction(h1,k1)
            b=rat.denominator
            tau = abs(b*x-rat.numerator)
            assert tau<1/Q
            if b<P:
                near+=1
            if b<P**.25:
                small+=1
            # Directly count every visit. Two estimates in the text bound
            # the count as a function of the denominator and the drift.
            alpha = x.log()/logtwo
            width = -(1-1/arb(p)).log()/logtwo
            n=0
            for h in range(2,Q+1):
                u = h*x-alpha-width
                hi = u.floor().unique_fmpz()
                lo = (u-width).floor().unique_fmpz()
                assert hi is not None and lo is not None
                if hi>lo and j<=hi<2*j:
                    n+=1
            assert n<=8*Q*(1/P+1/b)
            if b<P:
                assert n<=24*(1+1/(P*float(tau)))
            hit+=n
        print('block',P,'Q',Q,'near',near,'small',small,'hits',hit,
              'scaled',round(hit*log(P)**2/j,4),flush=True)


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--end',type=int,default=1024)
    cfg=parser.parse_args()
    direct()
    narrow(4096,1024)
    examine(cfg.end)
