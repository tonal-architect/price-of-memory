# As mistakes.py but with the exact equilibrium test at cost x: own size - no machine of the same size earns more; smaller sizes k - v >= b_k + (n-k)x;
# larger machines - they can never earn more than m_seen (player who sees the opponent's state), and each extra state costs x, so v + x >= m_seen suffices.
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mistakes import *
import numba as nb
@nb.njit
def pay(M1,n1,M2,n2,e,U):
    N=n1*n2; A=np.zeros((N,N)); r=np.zeros(N)
    for s in range(n1):
        for q in range(n2):
            i=s*n2+q
            for x in (0,1):
                for y in (0,1):
                    p=(1-e if x==M1[s] else e)*(1-e if y==M2[q] else e); A[i,M1[n1+2*s+y]*n2+M2[n2+2*q+x]]+=.5*p; r[i]+=p*U[x,y]
            A[i,i]+=.5
    for _ in range(45):
        A=A@A
        for i in range(N): A[i]/=A[i].sum()
    return (A[0]*r).sum()
@nb.njit(parallel=True)
def table(G1,n1,G2,n2,e,U):
    W=np.zeros((len(G1),len(G2)))
    for i in nb.prange(len(G1)):
        for j in range(len(G2)): W[i,j]=pay(G1[i],n1,G2[j],n2,e,U)
    return W
if __name__=='__main__':
    n=int(sys.argv[1]); e=float(sys.argv[2]); Gs={k:machines(k,k>1) for k in range(1,n+1)}; raised=0; pays=settings(int(sys.argv[3]),33)
    for T,R,P,S in pays:
        U=np.array([[R,S],[T,P]],dtype=float); l4=float(max(max(F(N*(R-P)-(T-R),N*(N+1)) for N in range(1,300)),min(F(T-R,2),F(T+S,2)-P)))
        W=table(Gs[n],n,Gs[n],n,e,U); bn=W.max(0); cap=np.full(len(bn),1e9)
        for k in range(1,n): cap=np.minimum(cap,(bn-table(Gs[k],k,Gs[n],n,e,U).max(0))/(n-k))
        ok=(W>=bn[None,:]-1e-9)&(W.T>=bn[:,None]-1e-9); C=np.where(ok,np.minimum(cap[:,None],cap[None,:]),-1)
        best=None
        for f in np.argsort(-C,axis=None)[:400]:
            i,j=np.unravel_index(f,C.shape); c=C[i,j]
            if c<=1e-6: break
            mi=opt(*unpack(Gs[n][i],n),e,U); mj=opt(*unpack(Gs[n][j],n),e,U)
            if W[i,j]+c>=mj-1e-12 and W[j,i]+c>=mi-1e-12: best=(c,W[i,j],W[j,i],Gs[n][i].tolist(),Gs[n][j].tolist()); break
        up=best is not None and best[0]>l4+1e-4; raised+=up
        print((T,R,P,S),'lambda4',round(l4,4),'mistakes',None if best is None else (round(best[0],4),round(best[1],3),round(best[2],3),best[3],best[4]),'RAISED' if up else '',flush=True)
    print('n',n,'e',e,'raised in',raised,'of',len(pays))
