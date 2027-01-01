"""Certify a lower density from pair overlaps, without joint independence."""
from pathlib import Path
import sys

from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from landau import primes


def overlap(prec):
    ctx.prec = prec
    base = arb(2).log()
    freq = base/arb(3).log()
    q = lambda p: -(arb(1)-1/arb(p)).log()/arb(p).log()
    q3 = q(3)
    ps = primes(1<<20)
    assert len(ps)==82025 and ps[0]==2
    upper = sum(q(p) for p in ps[1:])+arb(29)/195
    assert upper<arb('1.0833')
    correction = arb(0)
    for p in ps[2:]:
        if p>31:
            break
        z = base/arb(p).log()
        checks = 0
        # If a relation exists its two coefficients are nonzero by
        # irrationality of each coordinate. Simultaneous negation permits b>0.
        for a in range(-99,100):
            if a==0:
                continue
            t = a*freq
            for b in range(1,400):
                x = t+b*z
                k = x.floor().unique_fmpz()
                assert k is not None and x>k and x<k+1
                assert min(abs(x-k),abs(k+1-x))>arb('1e-9')
                checks += 1
        assert checks == 198*399
        # min(u,v)=(u+v-|u-v|)/2 keeps the whole enclosure.
        u,v=q3*(q(p)-arb(1)/400), q(p)*(q3-arb(1)/100)
        lower = (u+v-abs(u-v))/2
        assert lower>0
        correction += lower
    assert correction>arb('0.1251')
    margin=1-upper+correction
    assert margin>arb(1)/25
    print('bits',prec,'upper',upper.str(14),'correction',correction.str(14),
          'margin',margin.str(14))


if __name__=='__main__':
    for digits in (110,180):
        overlap(digits)
