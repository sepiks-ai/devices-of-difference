"""Independent exact arithmetic for the entry example in Section 5, v8.1."""
from fractions import Fraction as F
from itertools import product
for a,d,L,H in product(map(F,range(-3,5)),repeat=4):
    if not H>L>max(a,d):
        continue
    C=H+L-a-d
    assert C>abs(a-d)
    x=(H-d)/C
    V=(H*L-a*d)/C
    assert x*a+(1-x)*H==x*L+(1-x)*d==V
    assert L-V==(L-a)*(L-d)/C
    w=V
    for m in range(6):
        q=(H-w)/(H+L-2*w)
        u=q*w+(1-q)*H
        assert u==q*L+(1-q)*w
        assert w<u<L and L-u==(L-w)**2/(H+L-2*w)
        if m==0 and (a,d,H,L)==(0,0,2,1):
            assert (V,q,u,(V+H+L)/3)==(F(2,3),F(4,5),F(14,15),F(11,9))
        w=u
print("Entry checks passed")
