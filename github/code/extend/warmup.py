# Can an equilibrium on the opposite diagonal have ONE start-up state (n=c+1)?  Payoff-free structural test for each player's side.
# Opponent M: cycle states 0..c-1 with forced moves, free moves anywhere (incl. start-up state e=c), e's output z, move under the equilibrium input -> t, e's other move free.
# A side "survives" if NO reply with <= c states ends in the full equilibrium cycle (then the start-up state could be needed).
import sys, itertools, time
import numpy as np, numba as nb
@nb.njit('b1(i8,i8,i8[:],i8[:,:],i8[:],i8[:],i8[:,:],i8,i8,i8,i8[:,:],i8)')
def sync(c,k,Mo,Mt,w,o,t,used,a,q,seen,step):          # does some lazily built k-state reply end in the equilibrium cycle?
    if seen[a,q]>=0:                                   # cycle closed: it is the equilibrium cycle iff all steps since then were on cycle states with the word's actions
        i=seen[a,q]
        if step-i!=c: return False
        for s in range(k):
            for p in range(c+1):
                if seen[s,p]>=i and (p==c or o[s]!=w[p]): return False
        return True
    for act in (0,1):
        if o[a]>=0 and o[a]!=act: continue
        new=o[a]<0; o[a]=act; seen[a,q]=step; y=Mo[q]; q2=Mt[q,act]; r=False
        if t[a,y]>=0: r=sync(c,k,Mo,Mt,w,o,t,used,t[a,y],q2,seen,step+1)
        else:
            for b in range(min(used+1,k)):
                t[a,y]=b; r=sync(c,k,Mo,Mt,w,o,t,max(used,b+1),b,q2,seen,step+1); t[a,y]=-1
                if r: break
        seen[a,q]=-1
        if new: o[a]=-1
        if r: return True
    return False
@nb.njit
def one(c,w,z,u):                                      # z = output of e; equilibrium input at e is 1-z
    Mo=np.empty(c+1,np.int64); Mt=np.zeros((c+1,2),np.int64)
    for i in range(c): Mo[i]=1-w[i]; Mt[i,w[i]]=(i+1)%c; Mt[i,1-w[i]]=u%(c+1); u=u//(c+1)
    Mo[c]=z; Mt[c,z]=u%(c+1); u=u//(c+1); Mt[c,1-z]=u
    return not sync(c,c,Mo,Mt,w,np.full(c,-1,np.int64),np.full((c,2),-1,np.int64),1,0,c,np.full((c,c+1),-1,np.int64),0)
@nb.njit(parallel=True)
def side(c,w,z):
    N=(c+1)**(c+1)*c; res=np.zeros(N,np.int64)
    for x in nb.prange(N): res[x]=one(c,w,z,x)
    return np.nonzero(res)[0]
if __name__=='__main__':
    for c in map(int,sys.argv[1].split(',')):
        for w in itertools.product((0,1),repeat=c):
            if sum(w) in (0,c) or w!=min(w[i:]+w[:i] for i in range(c)) or any(c%d==0 and w==w[:d]*(c//d) for d in range(1,c)): continue
            t0=time.time(); a=side(c,np.array(w,np.int64),0); b=side(c,np.array([1-x for x in w],np.int64),1)
            print('c',c,'player word',''.join('CD'[x] for x in w),'| facing start-up C: survivors',len(a),'| the other player, facing start-up D: survivors',len(b),'=> impossible' if len(a)*len(b)==0 else '=> possible structurally',f'{time.time()-t0:.0f}s',flush=True)
