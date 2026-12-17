import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from convex_check import *
G={k:machines(k) for k in (1,2,3)}; H={n:machines(n,True) for n in (2,3,4)}; off=use=0; P0=settings(60,21)+[(9,5,1,0),(20,11,1,0),(30,17,2,1),(20,13,3,1),(30,20,0,-5),(40,21,1,0)]
for T,R,P,S in P0:
    U=np.array([[R,S],[T,P]],dtype=np.int64)
    for n in H:
        m,g=gaps(H[n],n,U,G[1],G[2],G[3]); idx=np.nonzero((g[:,0,1:n]>0).all(axis=1))[0]
        d=np.array(eqpairs(H[n],n,U,m,g,idx) if len(idx) else [],dtype=np.int64).reshape(-1,21); z=d[d[:,4]==0]; off+=len(z); use+=int((z[:,3]<n).sum())
print(len(P0),'payoffs: opposite-diagonal equilibria',off,'of which with start-up states',use)
