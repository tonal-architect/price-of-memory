# size-4 formula min{B/4,F/5}; mistakes: first-order formula and the reply that beats the alternator; discounting: thresholds approach the limit
import random, sys
from fractions import Fraction as F
from sizes import size_value
from mistakes2 import *
rnd=random.Random(9)
def rp():
    while True:
        S,P,R,T=sorted(rnd.sample(range(-20,40),4))
        if 2*R>T+S: return T,R,P,S
bad=c=0
for _ in range(250):
    T,R,P,S=rp(); f=F(T+S,2)-P
    if f<=0: continue
    c+=1; bad+=size_value(4,(T,R,P,S))[0]!=min(F(T-R,4),f/5)
print('size 4:',c,'payoffs, mismatches',bad)
W=np.array([0,1,0,1,1,0]); W=np.array([0,1, 0,1, 1,0]); alt=np.array([0,1, 1,1, 0,1]); blind=np.array([0,1, 1,1, 0,0]); altd=np.array([1,0, 1,0, 0,0]); 
# W: state0 C (C->0,D->1), state1 D (C->1,D->0).  alt: state0 C ->1 always; state1 D: C->0, D->1.
worst=0; b2=0; n=0
for _ in range(60):
    T,R,P,S=rp(); U=np.array([[R,S],[T,P]],float); e=1e-4
    v=pay(W,2,W,2,e,U); worst=max(worst,abs((R-v)/e-2*(3*R-S-T-P)))
    if 2*R>T+P+1:
        n+=1; G2=machines(2,True); m=max(pay(x,2,W,2,e,U) for x in G2); b2+=m>v+1e-9
        b2+=abs(pay(np.array([0,0,0]),1,W,2,e,U)-(R+S)/2)>.05; b2+=abs(pay(np.array([1,0,0]),1,W,2,e,U)-(T+P)/2)>.05
    if T+S>2*P:
        a=pay(alt,2,alt,2,e,U); z=pay(blind,2,alt,2,e,U); b2+=abs(a-((T+S)/3+P/3))>.05 or abs(z-(T+S)/2)>.05
print('mistakes: worst first-order error',worst,'(should be small), failures',b2,'in',n)
# discounting: exact NE threshold among sizes<=3 for d -> 1
def disc(M1,n1,M2,n2,U,d):
    s=q=0; w=1-d; x=0.
    for _ in range(int(40/(1-d))):
        a,b=M1[s],M2[q]; x+=w*U[a,b]; w*=d; s,q=M1[n1+2*s+b],M2[n2+2*q+a]
    return x
disc=nb.njit(disc)
@nb.njit(parallel=True)
def dt(G1,n1,G2,n2,U,d):
    W=np.zeros((len(G1),len(G2)))
    for i in nb.prange(len(G1)):
        for j in range(len(G2)): W[i,j]=disc(G1[i],n1,G2[j],n2,U,d)
    return W
for p in [(5,3,1,0),(10,9,1,0),(3,2,0,-1),(7,4,3,0)]:
    T,R,P,S=p; U=np.array([[R,S],[T,P]],float); out=[]
    for d in (.9,.99,.999):
        best=0
        for n in (2,3) if d<.999 else (2,):
            G=machines(n,True); V=dt(G,n,G,n,U,d); bn=V.max(0); cap=np.full(len(G),1e9)
            for k in range(1,n): cap=np.minimum(cap,(bn-dt(machines(k),k,G,n,U,d).max(0))/(n-k))
            ok=(V>=bn[None,:]-1e-9)&(V.T>=bn[:,None]-1e-9); best=max(best,np.where(ok,np.minimum(cap[:,None],cap[None,:]),0).max())
        out.append((d,round(float(best),4)))
    print('discounting',p,out,'limit',float(max(max(F(N*(R-P)-(T-R),N*(N+1)) for N in range(1,99)),min(F(T-R,2),F(T+S,2)-P))))
