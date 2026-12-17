# Largest equal per-state cost of an SPE other than mutual defection with exactly n states each.
# All states lie on the cycle, outcomes on the opposite diagonal, so a pair = a cyclic word w plus the free transitions of each machine, and the two players decouple:
# answer = max over w of min(kappa(w), kappa(complement w)), kappa = best cap over the n^n choices of the opponent's free transitions.
import sys, itertools, time
from fractions import Fraction as F
import numpy as np, numba as nb
LC = 720720
@nb.njit('i8(i8,i8,i8[:],i8[:,:],i8[:],i8[:,:],i8,i8,i8,i8[:,:],i8[:],i8,i8[:,:],i8)')
def dfs(n, k, Mo, Mt, o, t, used, a, q, seen, tot, step, U, stop):     # best average of a lazily built reply with <= k states; returns early once > stop
    if seen[a,q] >= 0:
        i = seen[a,q]; return (tot[step]-tot[i])*(LC//(step-i))
    best = -10**15
    for act in (0,1):
        if o[a] >= 0 and o[a] != act: continue
        new = o[a] < 0; o[a] = act; seen[a,q] = step; tot[step+1] = tot[step]+U[act,Mo[q]]; y = Mo[q]; q2 = Mt[q,act]
        if t[a,y] >= 0: best = max(best, dfs(n,k,Mo,Mt,o,t,used,t[a,y],q2,seen,tot,step+1,U,stop))
        else:
            for b in range(min(used+1,k)):
                t[a,y] = b; best = max(best, dfs(n,k,Mo,Mt,o,t,max(used,b+1),b,q2,seen,tot,step+1,U,stop)); t[a,y] = -1
                if best > stop: break
        seen[a,q] = -1
        if new: o[a] = -1
        if best > stop: break
    return best
@nb.njit
def reply(n,k,Mo,Mt,s,U,stop):
    return dfs(n,k,Mo,Mt,np.full(k,-1,np.int64),np.full((k,2),-1,np.int64),1,0,s,np.full((k,n),-1,np.int64),np.zeros(k*n+2,np.int64),0,U,stop)
@nb.njit(parallel=True)
def kappa(n, w, U, floor):                # w = player's actions; returns best cap*(LC*60) and arg
    N = n**n; res = np.full(N, -1, np.int64); Mo = 1-w; v = 0
    for i in range(n): v += U[w[i],Mo[i]]
    v = v*(LC//n); glob = np.full(1, floor, np.int64)
    for c in nb.prange(N):
        Mt = np.zeros((n,2), np.int64); z = c+0
        for i in range(n): Mt[i,w[i]] = (i+1)%n; Mt[i,1-w[i]] = z%n; z = z//n
        cap = 10**17
        for k in range(1,n+1):
            g = glob[0]; stop = v if k == n else v-(g*(n-k))//60
            for s in range(n):
                b = reply(n,k,Mo,Mt,s,U,stop if k==n else max(stop,-10**15))
                if k == n:
                    if b > v: cap = -1
                else: cap = min(cap, (v-b)*60//(n-k))
                if cap < g: cap = -1
                if cap < 0: break
            if cap < 0: break
        res[c] = cap
        if cap > glob[0]: glob[0] = cap
    j = res.argmax(); return res[j], j
def size_value(n, pay, verbose=False):
    T,R,P,S = pay; U = np.array([[R,S],[T,P]], dtype=np.int64); seenw = set(); best = F(0); arg = None
    for w in itertools.product((0,1), repeat=n):
        if sum(w) in (0,n): continue
        c = min(w[i:]+w[:i] for i in range(n)); cb = tuple(1-x for x in w); cb = min(cb[i:]+cb[:i] for i in range(n))
        if w != c or cb in seenw: continue
        if any(n%d==0 and w == w[:d]*(n//d) for d in range(1,n)): continue
        seenw.add(w); va = F(sum(T if x else S for x in w), n); vb = T+S-va
        if min(va,vb) <= P: continue
        fl = int(best*LC*60); a,ja = kappa(n, np.array(w,np.int64), U, fl)
        if a < 0: continue
        b,jb = kappa(n, np.array([1-x for x in w],np.int64), U, fl)
        if b < 0: continue
        val = F(int(min(a,b)), LC*60)
        if val > best: best = val; arg = (''.join('CD'[x] for x in w), str(F(int(a),LC*60)), str(F(int(b),LC*60)), int(ja), int(jb))
    return best, arg
if __name__ == '__main__':
    ns = [int(x) for x in sys.argv[1].split(',')]; pays = [(5,3,1,0),(10,9,1,0),(3,2,0,-1),(7,4,3,0),(20,13,3,1),(100,99,20,0),(4,3,2,1),(60,40,0,-1),(60,31,0,-1)]
    for p in pays:
        T,R,P,S = p; print(p, 'B',T-R,'F',F(T+S,2)-P, end=' | ')
        for n in ns:
            t0=time.time(); b,a = size_value(n,p); print(f'n={n}: {b} [{float(b):.4f}] {a} {time.time()-t0:.0f}s', end=' | ', flush=True)
        print()
