"""Run with Python 3 and sympy. No dependencies on the figure or paper verification scripts."""
from sympy import Matrix as M, Rational as R, symbols, exp, log, integrate, oo, simplify, sqrt, eye, ones
def eq(x,y):
    assert simplify(x-y)==0,(x,y)
def joint(p,q,x,y):
    # Sum over both players' signals and independent conditional actions.
    return sum((a*b*x(i,j)*y(j,i).T for i,a in enumerate(p) for j,b in enumerate(q)),M.zeros(len(x(0,0))))
def pay(A,p,q,x,y):
    return sum(A.multiply_elementwise(joint(p,q,x,y)))
def compare(A,p,q,x,y):
    rr,mr,rm,mm=[pay(A,*t) for t in [(p,p,x,x),(q,p,y,x),(p,q,x,y),(q,q,y,y)]]
    return mr-rr,mm-rm
def t(x):return M([1-x,x])
half=R(1,2); p=[half]*2; fair=lambda i,j:t(half); first=lambda i,j:t(0)
def rule(i,j):return t(half if i==j else int(i>j))
A=M([[0,1],[1,0]])
for f,Q in [(fair,ones(2)/4),(rule,M([[1,3],[3,1]])/8)]:
    assert joint(p,p,f,f)==Q
assert compare(A,p,p,fair,rule)==(0,R(1,4))
eq(R(1,100)/R(1,4),R(1,25))
# Atomless iid draws: symmetry, zero mass on diagonal
r,x,y,c,e,h=symbols('r x y c e h',real=True)
eq(integrate(1-r,(r,0,1)),half)
for k in range(2,21):
    u=[R(1,k)]*k
    eq(pay(A,u,u,rule,rule),1-R(1,2*k))
    eq(sum([R(1,k**3) for _ in range(k)]),R(1,k**2))
P=[r,1-r]
eq(pay(A,P,P,rule,rule),half+r*(1-r))
for i,v in enumerate([1-r/2,(1+r)/2]):
    eq(pay(A,[1-i,i],P,rule,rule),v)
print('Figure 1, collision probabilities, cost and inherited colours OK')
# Secret handshake and two different games with the same resident
assert compare(M([[1,5],[0,3]]),[1,0],[0,1],first,lambda i,j:t(j))==(0,2)
eq(3-5,-2);eq(5-1,4)
for A,d in [(M([[1,2],[1,0]]),4),(M([[0,1],[0,0]]),2)]:
    eq(((t(x)-t(0)).T*A*t(y)+(t(y)-t(0)).T*A*t(x))[0],-d*x*y)
    if d==4:
        q=[R(3,5),R(2,5)]; f=lambda i,j:t(R(1-j,20))
        assert compare(A,p,q,first,f)==(0,R(32,10000))
        eq(pay(A,q,q,f,f)-pay(A,q,q,first,f),-R(18,10000))
        eq(pay(A,q,q,first,f)-pay(A,p,q,first,f),R(5,1000))
    else:
        q=[R(3,4),R(1,4)];f=lambda i,j:t(i*(1-j))
        eq(pay(A,q,q,f,f),R(3,16));eq(pay(A,p,q,first,f),R(1,8))
        assert compare(A,p,q,first,f)==(0,R(1,16))
D=M.diag(1,half)
eq((t(1).T*D*t(1)-t(0).T*D*t(1))[0],half)
assert max(D)==1 and D[0,0]==1
print('Section 2 and Appendix A OK')
A=M([[0,10],[2,9]]); s=t(R(2,3)); g=lambda i,j:s
f=lambda i,j:t(R(2+i-j,3))
assert A*s==ones(2,1)*R(20,3)
assert [s*s.T,M([[0,1],[1,0]])/2,joint(p,p,f,f)]==[M([[1,2],[2,4]])/9,M([[0,1],[1,0]])/2,M([[1,5],[5,7]])/18]
eq(pay(A,p,p,f,f),R(41,6));assert compare(A,p,p,g,f)==(0,R(1,6))
dem=[R(1,3),half,R(2,3)]
A=M([[i if i+j<=1 else 0 for j in dem] for i in dem])
f=lambda i,j:M([rule(i,j)[0],0,rule(i,j)[1]])
g=lambda i,j:f(0,0)
assert A*g(0,0)==M([R(1,3),R(1,4),R(1,3)])
eq(pay(A,p,p,f,f),R(5,12));assert compare(A,p,p,g,f)==(0,R(1,12))
eq(integrate(4*(1-exp(-r))**2,(r,0,log(2)))+integrate(4*exp(-2*r),(r,log(2),oo)),4*log(2)-2)
s=1/(2+c);U=lambda a,b:a*(1-a-c*b)
eq(sum((1-e)*(U(a,s)-U(s,s))+e*(U(a,b)-U(s,b)) for a,b in [(s+h,s-h),(s-h,s+h)]),2*h*h*(c*e-1))
print('Unequal tasks, demands, attrition and quadratic shifts OK')
A=M([[0,-3],[1,-4]])
eq((t(1-x).T*A*t(1-x))[0],half-2*(x-3*half)**2)
for rho in [R(1,4),R(3,5)]:eq((rho*ones(2)-(A+A.T)/2).det(),2*rho-1)
for edges,counts in [([(0,1)],[0,1]),([(0,1),(0,2),(1,2)],[0,1,2]),([(0,1),(1,2),(2,0)],[1,1,1])]:
    assert sorted(sum(a==i for a,b in edges) for i in range(len(counts)))==counts
for a,H,L,d,point in [(0,1,1,0,(0,2)),(0,10,2,9,(9,3))]:
    assert (abs(a-d),H+L-a-d)==point
v=symbols('v',positive=True);A=M([[(v-12)/2,v],[0,v/2]])
eq(A[1,1]-A[0,0],6);eq(v-A.trace(),6)
p3=[R(1,3)]*3;q=[p3[0]+h,p3[1]-h,p3[2]]
s=t(1-v/12)
def cycle(i,j):return s if i==j else t(int((j-i)%3==2))
def adjust(i,j):return (s/3+(q[i]-p3[i])*t(1))/q[i] if i==j else cycle(i,j)
for f,z in [(cycle,-v*v*h*h/12),(adjust,0)]:
    a,b=compare(A,p3,q,cycle,f);eq(a,0);eq(b,z)
print('Figures 2 and 3, affine maximum and hawk-dove deviations OK')
# Entry: enumerate full binary histories as a hierarchy of mixed equilibrium weights.
# For N histories equal returns fix the ratio of neighbouring masses at (L/H)^2.
for H in [R(5,4),R(2)]:
    V=H/(H+1);rho=(H+1)/2
    for k in range(3,16,2):
        row=[V]+[H]*((k-1)//2)+[1]*((k-1)//2)
        W=sum(row)/k
        eq(W,(V+(k-1)*rho)/k)
        eq(((r/(r+1)+(k-1)*(r+1)/2)/k-1).subs(r,sqrt(R(k+1,k-1))),0)
        if k==3:eq(W,R(101,108) if H<2 else R(11,9))
        if k==5 and H<2:eq(W,R(91,90))
    last=V
    for m in range(1,6):
        n=2**m;weights=[H**(-2*i) for i in range(n)]
        dist=[a/sum(weights) for a in weights]
        vals=[sum(dist[:i])+V*dist[i]+H*sum(dist[i+1:]) for i in range(n)]
        assert len(set(vals))==1
        w=vals[0]
        # Independent check via one round of the binary game
        claim=(H-last)/(H+1-2*last)
        eq(w,claim**2*last+(1-claim)**2*last+claim*(1-claim)*(H+1))
        assert last<w<1
        if H==2 and m==1:eq(w,R(14,15))
        print('H',H,'round',m,'payoff %.12f cutoff %.8f'%(w,(rho-V)/(rho-w)))
        last=w
A=M([[0,6,0,0],[0,-1,0,0],[-1,0,0,1],[-1,0,1,0]])
E=eye(4)
for k in range(2,10):
    p=[R(1,k)]*k;q=[p[0]+h]+[p[0]-h/(k-1)]*(k-1)
    def base(i,j):return E[:,0 if i==j else 2+int(i>j)]
    def mut(i,j):return base(i,j) if i or j else M([1-x,x,0,0])
    a,b=compare(A,p,q,base,mut);eq(a,0)
    # Optimise the mutant tie response directly.
    opt=3*h/(7*q[0]);eq(b.diff(x).subs(x,opt),0);eq(b.diff(x,2),-14*q[0]**2)
    adv=simplify(b.subs(x,opt)/h**2)
    eq(adv,R(9,7)-R(k,k-1))
    margin=-adv*(k-1)/k
    assert (margin>0)==(k<=4)
    ret=pay(A,p,p,base,base);eq(ret,R(k-1,k))
    print('k',k,'payoff',ret,'margin',margin,'deviation coefficient',adv)
