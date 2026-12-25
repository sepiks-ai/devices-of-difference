"""Numerical illustrations for The evolution of endogenous correlation in symmetric games (v8). Python 3, standard library.
These calculations test examples and identities, not the universal theorems.
"""
from fractions import Fraction as F
from math import exp, log
from random import Random
from itertools import product
rng=Random(25)
def distribution(n):
    a=[rng.randint(1,9) for i in range(n)]
    return [F(v,sum(a)) for v in a]
def advantage(p,q,s,x,u,e):
    pairs=list(product(range(len(p)),repeat=2))
    def avg(f): return sum(f(i,j) for i,j in pairs)
    v=u(s,s)
    mr=avg(lambda i,j:q[i]*p[j]*u(x[i][j],s))
    rm=avg(lambda i,j:q[i]*p[j]*u(s,x[i][j]))
    mm=avg(lambda i,j:q[i]*q[j]*u(x[i][j],x[j][i]))
    base=avg(lambda i,j:q[i]*q[j]*u(s,x[i][j]))
    B,N,K=mm-base,base-rm,v-mr
    delta=(1-e)*(mr-v)+e*(mm-rm)
    assert delta==e*(B+N)-(1-e)*K
    return delta,B,N,K
def matrix(A):
    return lambda a,b:sum(a[i]*A[i][j]*b[j] for i,j in product(range(len(A)),repeat=2))
half=F(1,2)
p=[half,half]
for _ in range(250):
    n=rng.randint(2,5)
    q,r=distribution(n),distribution(n)
    u=lambda a,b:3*a*b*b-a*a+2*b
    x=[[distribution(2)[0] for j in range(n)] for i in range(n)]
    advantage(r,q,half,x,u,F(1,10))
    A=[[rng.randint(-5,5) for j in range(n)] for i in range(n)]
    Q=[[q[i]*r[j]/2+r[i]*q[j]/2 for j in range(n)] for i in range(n)]
    s=[sum(row) for row in Q]
    D=lambda i,j:Q[i][j]-s[i]*s[j]
    assert sum(A[i][j]*D(i,j) for i,j in product(range(n),repeat=2))==sum((A[i][j]+A[j][i]-A[i][i]-A[j][j])*D(i,j) for i in range(n) for j in range(i))
u=lambda a,b:1+b-2*a*b
x=[[F(1,20),0]]*2
assert advantage(p,[F(3,5),F(2,5)],0,x,u,half)[1:]==(F(-18,10000),F(5,1000),0)
s=[F(1,3),F(2,3)]
u=matrix([[0,10],[2,9]])
assert advantage(p,p,s,[[s,s[::-1]],[[0,1],s]],u,half)[0]==F(1,12)
for c in [1,2,3]:
    s=F(1,2+c)
    h=F(1,20)
    u=lambda a,b:a*(1-a-c*b)
    for e in [F(j,10) for j in range(11)]:
        assert advantage(p,p,s,[[s,s+h],[s-h,s]],u,e)[0]==half*h*h*(c*e-1)
for k in range(2,10):
    h=F(1,100)
    r=[F(1,k)]*k
    q=[r[0]+h]+[r[0]-h/(k-1)]*(k-1)
    I=[[int(i==j) for j in range(4)] for i in range(4)]
    u=matrix([[0,6,0,0],[0,-1,0,0],[-1,0,0,1],[-1,0,1,0]])
    a=[[I[0] if i==j else I[2+int(i>j)] for j in range(k)] for i in range(k)]
    x=[row[:] for row in a]
    b=3*h/(7*q[0])
    x[0][0]=[1-b,b,0,0]
    def pay(p,a,q,x):return sum(p[i]*q[j]*u(a[i][j],x[j][i]) for i,j in product(range(k),repeat=2))
    assert pay(q,x,r,a)==pay(r,a,r,a)==1-F(1,k)
    assert pay(q,x,q,x)-pay(r,a,q,x)==h*h*(F(9,7)-F(k,k-1))
step=0.0001
assert abs(sum((min(1,2*exp(-(i+half)*step))-max(0,2*exp(-(i+half)*step)-1))**2*step for i in range(200000))-(4*log(2)-2))<1e-7
print("All checks passed")
