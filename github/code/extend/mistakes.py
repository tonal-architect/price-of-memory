# Execution mistakes: each period each player's action is flipped with probability e; realised actions pay and are read by the other machine.
# Search for equilibria (no finite machine does better) among 2- and 3-state machines at costs above lambda_4 of the error-free game.
# "No finite machine does better" is certified by the value of the decision problem in which the player even sees the opponent's state.
import sys, os, random, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from verify_exact import machines, settings, F
import numpy as np
def unpack(M, n): return M[:n], M[n:].reshape(n,2)
def chain(o1,t1,o2,t2,e,U):
    n1,n2 = len(o1),len(o2); N=n1*n2; A=np.zeros((N,N)); r1=np.zeros(N); r2=np.zeros(N)
    for s in range(n1):
        for q in range(n2):
            for x in (0,1):
                for y in (0,1):
                    p=(1-e if x==o1[s] else e)*(1-e if y==o2[q] else e); A[s*n2+q,t1[s,y]*n2+t2[q,x]]+=p; r1[s*n2+q]+=p*U[x][y]; r2[s*n2+q]+=p*U[y][x]
    return A,r1,r2
def avg(o1,t1,o2,t2,e,U):              # long-run averages from the initial states; Cesaro limit by repeated squaring of the lazy chain
    A,r1,r2 = chain(o1,t1,o2,t2,e,U); B=(A+np.eye(len(A)))/2
    for _ in range(60): B=B@B; B/=B.sum(1,keepdims=True)
    return B[0]@r1, B[0]@r2
def opt(o,t,e,U):                      # best average against (o,t) when its state is seen
    n=len(o); best=-1e9
    for pol in itertools.product((0,1),repeat=n):
        tt=np.zeros((n,n)); r=np.zeros(n)
        for q in range(n):
            for x in (0,1):
                px=1-e if x==pol[q] else e
                tt[q,t[q,x]]+=px
                for y in (0,1): r[q]+=px*(1-e if y==o[q] else e)*U[x][y]
        B=(tt+np.eye(n))/2
        for _ in range(60): B=B@B; B/=B.sum(1,keepdims=True)
        best=max(best,B[0]@r)
    return best
if __name__=='__main__':
    nmax=int(sys.argv[1]); e=float(sys.argv[2]); G={k:[unpack(M,k) for M in machines(k,k>1)] for k in range(1,nmax+1)}
    print({k:len(G[k]) for k in G}); raised=0; pays=settings(int(sys.argv[3]),33)
    for T,R,P,S in pays:
        U=((R,S),(T,P)); l4=float(max(max(F(N*(R-P)-(T-R),N*(N+1)) for N in range(1,300)),min(F(T-R,2),F(T+S,2)-P))); bestv=(0,)
        for n in range(2,nmax+1):
            cand=[]
            for i,(o,t) in enumerate(G[n]):
                m=opt(o,t,e,U); cap=1e9
                for k in range(1,n):
                    cap=min(cap,(m-max(avg(a,b,o,t,e,U)[0] for a,b in G[k]))/(n-k))
                    if cap<=1e-3: break
                if cap>1e-3: cand.append((cap,m,i))
            cand.sort(reverse=True)
            for x,(c1,m1,i) in enumerate(cand):
                if c1<=bestv[0]: break
                for (c2,m2,j) in cand[:x+1]:
                    v1,v2=avg(*G[n][j],*G[n][i],e,U)      # j plays against i: must reach m1; i against j must reach m2
                    if abs(v1-m1)<1e-9 and abs(v2-m2)<1e-9:
                        if min(c1,c2)>bestv[0]: bestv=(min(c1,c2),n,v1,v2,[list(map(int,np.r_[G[n][z][0],G[n][z][1].ravel()])) for z in (j,i)])
        up=bestv[0]>l4+1e-6; raised+=up
        print((T,R,P,S),'lambda4',round(l4,4),'with mistakes',[round(float(z),4) if not isinstance(z,(list,int)) else z for z in bestv],'RAISED' if up else '',flush=True)
    print('raised in',raised,'of',len(pays))
