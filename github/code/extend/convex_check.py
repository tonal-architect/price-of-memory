# Exhaustive test of the theorem for player-specific convex memory bills f_1, f_2 (sizes 2..nmax), from the definitions, exact integers.
# Claim: SPE != (P,P) exists iff max d_i <= alt, d_i = f_i(2)-f_i(1).  NE iff max d_i <= alt or, for one common N, f_i(N+1)-f_i(1) <= (N A - B)/(N+1).
# Also: lemma (n = c+1 on the opposite diagonal), and how far concave bills can break the SPE rule.
import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from verify_exact import *
@nb.njit(parallel=True, cache=True)
def gaps(G, n, U, S1, S2, S3):                # m and, for k=1..n-1, m - best k-state reply, for every machine and start (times LC)
    N = len(G); m = np.zeros((N,n), np.int64); g = np.zeros((N,n,4), np.int64)
    for i in nb.prange(N):
        for s in range(n):
            m[i,s] = top(G[i], n, s, U)
            for k in range(1, n):
                S = S1 if k == 1 else (S2 if k == 2 else S3); b = -10**15
                for j in range(len(S)):
                    b = max(b, run(S[j],0,k,G[i],s,n,U))
                    if b == m[i,s]: break
                g[i,s,k] = m[i,s] - b
                if g[i,s,k] == 0: break
    return m, g
@nb.njit(cache=True)
def eqpairs(G, n, U, m, g, idx):              # all lexicographic NE pairs; flags SPE; returns per-k min gap over play for each player
    out = []
    for i in idx:
        for j in idx:
            if run(G[i],0,n,G[j],0,n,U) != m[j,0] or run(G[j],0,n,G[i],0,n,U) != m[i,0]: continue
            a = g[j,0].copy(); b = g[i,0].copy(); a0 = a.copy(); b0 = b.copy(); s = r = 0; seen = np.zeros(16, np.bool_); ok = 1; mm = 0; t = 0; first = np.full(16, -1, np.int64)
            while not seen[4*s+r]:
                seen[4*s+r] = True; first[4*s+r] = t; t += 1
                if m[i,s] != m[i,0] or m[j,r] != m[j,0]: ok = 0
                for k in range(1,n): a[k] = min(a[k], g[j,r,k]); b[k] = min(b[k], g[i,s,k])
                s, r = G[i][n+2*s+G[j][r]], G[j][n+2*r+G[i][s]]
            c = t - first[4*s+r]; diag = G[i][s] == G[j][r]
            out.append((i, j, ok, c, int(diag), a0[1],a0[2],a0[3], b0[1],b0[2],b0[3], a[1],a[2],a[3], b[1],b[2],b[3], G[i][0], G[j][0], m[j,0], m[i,0]))
    return out
if __name__ == '__main__':
    nmax = int(sys.argv[1]); count = int(sys.argv[2]); reps = 200; t0 = time.time(); rnd = random.Random(5); npr = np.random.default_rng(5)
    G = {k: machines(k) for k in (1,2,3)}; H = {n: machines(n, True) for n in range(2, nmax+1)}; bn = bs = yes_n = yes_s = lem = lemn = tests = conc = npairs = maxn4 = 0; ex = None
    for T,R,P,S in settings(count, 21):
        U = np.array([[R,S],[T,P]], dtype=np.int64); A, B = R-P, T-R; alt = min(F(B,2), F(T+S,2)-P); data = {}
        for n in H:
            m, g = gaps(H[n], n, U, G[1], G[2], G[3]); idx = np.nonzero((g[:,0,1:n] > 0).all(axis=1))[0]
            q = eqpairs(H[n], n, U, m, g, idx) if len(idx) else []; data[n] = np.array(q, dtype=np.int64).reshape(-1, 21); npairs += len(q); d = data[n]
            if len(d):
                z = d[(d[:,3] == n-1) & (d[:,4] == 0)]; lemn += len(z)              # lemma: facing a start-up state that cooperates needs payoff >= R
                lem += int(((z[:,18] == 0) & (z[:,19] < R*LC)).sum() + ((z[:,17] == 0) & (z[:,20] < R*LC)).sum())
                if n >= 3:
                    z = d[d[:,2] == 1]
                    if len(z):
                        w = np.minimum(z[:,11], z[:,14]); k = int(w.argmax()); v = F(int(w[k]), LC)
                        if alt > 0 and v > alt:
                            conc += 1
                            if ex is None or (T,R,P,S) == (5,3,1,0): ex = ((T,R,P,S), n, str(alt), str(v), [list(map(int, H[n][z[k][0]])), list(map(int, H[n][z[k][1]]))], [str(F(int(x), LC)) for x in z[k][11:17]])
        for _ in range(reps):
            f = []
            base = float(max(alt, F(A-B,2), F(1,4)))
            for p in range(2):
                inc = [rnd.uniform(0.02, 1.4) * base]
                if rnd.random() < .3: inc[0] = rnd.uniform(0.02, .5) * base
                for _ in range(2): inc.append(inc[-1] * (1 if rnd.random() < .4 else rnd.uniform(1, 2)))
                ii = [int(round(x * LC)) for x in inc]; ii = [max(1, ii[0])] + ii[1:]; ii[1] = max(ii[1], ii[0]); ii[2] = max(ii[2], ii[1]); f.append([0, 0, ii[0], ii[0]+ii[1], sum(ii)])
            ne = sp = False
            for n, d in data.items():
                if not len(d): continue
                o = np.ones(len(d), bool); s_ = d[:,2] == 1
                for k in range(1, n):
                    o &= (d[:,4+k] >= f[0][n]-f[0][k]) & (d[:,7+k] >= f[1][n]-f[1][k]); s_ &= (d[:,10+k] >= f[0][n]-f[0][k]) & (d[:,13+k] >= f[1][n]-f[1][k])
                ne |= bool(o.any()); sp |= bool(s_.any())
            dm = F(max(f[0][2], f[1][2]), LC); ps = dm <= alt
            pn = ps or any(all(F(f[i][N+1], LC) <= F(N*A-B, N+1) for i in (0,1)) for N in range(1, nmax))
            tests += 1; yes_n += pn; yes_s += ps; bn += pn != ne; bs += ps != sp
            if (pn != ne or ps != sp) and bn + bs < 6: print('MISMATCH', (T,R,P,S), f, 'NE', ne, pn, 'SPE', sp, ps)
    print(f'{count} payoffs, sizes 2..{nmax}, {npairs} exact equilibrium pairs, {tests} bill pairs: NE mismatches {bn} (true in {yes_n}), SPE mismatches {bs} (true in {yes_s}); lemma n=c+1: {lem} violations in {lemn} pairs; {time.time()-t0:.0f}s')
    print('payoffs where a concave bill beats the SPE rule:', conc, 'example', ex)
