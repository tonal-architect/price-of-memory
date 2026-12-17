# Checks for version 3, exact integers/fractions.  py -3 v3_checks.py [block|mixed|size3|disc]
import sys, os, random, itertools, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from verify_exact import *
def rndpay(rnd, lim=40):
    while True:
        S,P,R,T = sorted(rnd.sample(range(-lim//2, lim), 4))
        if 2*R > T+S: return T,R,P,S
def block(m):                      # states 0..m-1 play C, m..2m-1 play D
    n = 2*m; o = [0]*m+[1]*m; t = []
    for q in range(n):
        if q < m: t += [m, (q+1)]              # sees C: jump to first D state; sees D: next (last C -> first D)
        else: t += [(q+1) % n, m]              # sees C: next (last D -> first C); sees D: back to first D state
    return np.array(o+t, dtype=np.int64)
which = sys.argv[1]; rnd = random.Random(3); t0 = time.time()
G = {k: machines(k) for k in (1,2,3)}
if which == 'block':               # claims: best average from every state is v=(T+S)/2; 1-state replies <= max(P,(R+mS)/(m+1)); all k<2m replies strictly < v
    bad = 0; cnt = 0
    for _ in range(400):
        T,R,P,S = rndpay(rnd)
        if T+S <= 2*P: continue
        U = np.array([[R,S],[T,P]], dtype=np.int64)
        for m in (2,):
            M = block(m); n = 2*m
            for s in range(n):
                cnt += 1; v = top(M, n, s, U); bad += v*2 != (T+S)*LC
                b1 = max(run(x,0,1,M,s,n,U) for x in G[1]); bad += F(int(b1),LC) != max(F(P), F(R+m*S, m+1))
                for k in (2,3): bad += max(run(x,0,k,M,s,n,U) for x in G[k]) >= v
    print('block m=2 checks', cnt, 'bad', bad)
    # larger m: maximum mean cycle by brute force over stationary policies (m=3,4,5,6) with Fractions
    bad = 0; cnt = 0
    for _ in range(60):
        T,R,P,S = rndpay(rnd)
        if T+S <= 2*P: continue
        U = [[R,S],[T,P]]
        for m in (3,4,5):
            M = block(m); n = 2*m; v = F(T+S,2); cnt += 1; hit = 0
            for pol in range(1<<n):
                for s in range(n):
                    seen = {}; pay = []; q = s
                    while q not in seen:
                        a = (pol>>q)&1; seen[q] = len(pay); pay.append(U[a][M[q]]); q = int(M[n+2*q+a])
                    c = pay[seen[q]:]; x = F(sum(c), len(c))
                    if x > v: bad += 1
                    if x == v and len(c) != n: bad += 1
            # both players in phase
            s, r = m, 0
            for _t in range(2*n):
                bad += M[s] == M[r]; s, r = int(M[n+2*s+M[r]]), int(M[n+2*r+M[s]])
    print('block m=3..5', cnt, 'bad', bad, f'{time.time()-t0:.0f}s')
if which == 'mixed':               # mixture of grim trigger (prob p) and always-defect: best reply of each size 1..3 by enumeration
    grim = np.array([0,1, 0,1, 1,1], dtype=np.int64); md = np.array([1,0,0], dtype=np.int64); bad = cnt = beats = 0
    for _ in range(300):
        T,R,P,S = rndpay(rnd); U = np.array([[R,S],[T,P]], dtype=np.int64); A,q = R-P,P-S; lim = F(A*q, A+q)
        l4 = max(max(F(N*A-(T-R), N*(N+1)) for N in range(1,300)), min(F(T-R,2), F(T+S,2)-P)); beats += lim > l4
        a = {k: [(int(run(x,0,k,grim,0,2,U)), int(run(x,0,k,md,0,1,U))) for x in G[k]] for k in (1,2,3)}
        for f in (F(1,3), F(9,10), F(1), F(11,10)):
            lam = lim*f; p = lam/A
            if p > 1: continue
            cnt += 1; best = {k: max(p*x+(1-p)*y for x,y in a[k])/LC - k*lam for k in a}; uX = p*R+(1-p)*P-2*lam; uD = p*P+(1-p)*P-lam
            ok = uX == uD == max(best.values()); bad += ok != (f <= 1)
    print('mixed', cnt, 'bad', bad, 'payoffs where it beats lambda_4:', beats, 'of 300')
if which == 'size3':               # largest equal cost of a 3-state SPE against the formula min{B/6,(T+2S)/3... }
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    H = machines(3, True); bad = pos = 0
    for _ in range(600):
        T,R,P,S = rndpay(rnd); U = np.array([[R,S],[T,P]], dtype=np.int64); m, c = caps(H,3,U,G[1],G[2],G[3]); idx = np.nonzero(c[:,0]>0)[0]; idx = idx[np.argsort(-c[idx,0],kind='stable')]
        x, y = scan(H,3,U,m,c,idx) if len(idx) else (0,0); got = F(int(y),LC*6); cl = max(F(0), min(F(T-R,6), F(T+2*S-3*P,6)))
        pos += cl > 0; bad += got != cl
        if got != cl and bad < 12: print((T,R,P,S),'got',got,'formula',cl,'B',T-R,'A',R-P,'q',P-S)
    print('size 3: 600 payoffs, positive in', pos, 'mismatches', bad)
