# Independent exact check of lambda_3 and lambda_4 (arXiv 2611.36033). Shares no code with brute.py and uses no structure theorem.
#
# For EVERY pair of n-state machines it computes the exact highest memory cost at which the pair is an equilibrium, straight from
# Definitions 1 and 2 of the source paper, and reports the maximum over all pairs. All arithmetic is in integers:
# averages are stored times 720720 = lcm(1..16), thresholds times another 6, so there is no rounding anywhere.
#
# Why finitely many deviations suffice: against an n-state machine the best possible average m is reached with at most n states (Lemma 1 of
# the source), so a pair of n-state machines is an equilibrium at cost x > 0 exactly when both earn m and, for each k < n,
# no k-state machine earns more than m - x (n - k).
#
#   py -3 verify_exact.py 3 [number of random payoff settings]      all sizes up to 3
#   py -3 verify_exact.py 4                                         adds every 4-state machine, fewer settings
import itertools, random, sys, time
from fractions import Fraction as F
import numpy as np, numba as nb

LC = 720720
def machines(n, canonical=False):
    out = []
    for o in itertools.product((0, 1), repeat=n):
        for t in itertools.product(range(n), repeat=2 * n):
            if canonical:                           # keep one name per machine: states numbered in breadth-first order from the start, all reachable
                order = [0]
                for q in order:
                    for a in (0, 1):
                        if t[2 * q + a] not in order: order.append(t[2 * q + a])
                if order != list(range(n)): continue
            out.append(o + t)
    return np.array(out, dtype=np.int64)

@nb.njit(cache=True)
def run(A, sa, na, B, sb, nb_, U):                  # average of machine A against machine B, times LC
    seen = np.full(16, -1, np.int64); tot = np.zeros(17, np.int64); k = 0
    while seen[4 * sa + sb] < 0:
        seen[4 * sa + sb] = k; a = A[sa]; b = B[sb]; tot[k + 1] = tot[k] + U[a, b]; k += 1
        sa, sb = A[na + 2 * sa + b], B[nb_ + 2 * sb + a]
    i = seen[4 * sa + sb]; return (tot[k] - tot[i]) * (LC // (k - i))

@nb.njit(cache=True)
def top(M, n, s, U):                                # best average of any finite reply: every stationary reply policy (one action per state) is tried
    best = -10**15
    for pol in range(1 << n):
        seen = np.full(4, -1, np.int64); tot = np.zeros(5, np.int64); q = s; k = 0
        while seen[q] < 0:
            seen[q] = k; a = (pol >> q) & 1; tot[k + 1] = tot[k] + U[a, M[q]]; k += 1; q = M[n + 2 * q + a]
        x = (tot[k] - tot[seen[q]]) * (LC // (k - seen[q]))
        if x > best: best = x
    return best

@nb.njit(parallel=True, cache=True)
def caps(G, n, U, S1, S2, S3):                      # m and the highest cost at which no smaller machine beats m, for every machine and start state
    N = len(G); m = np.zeros((N, n), np.int64); c = np.zeros((N, n), np.int64)
    for i in nb.prange(N):
        for s in range(n):
            m[i, s] = top(G[i], n, s, U); best = 10**17
            for k in range(1, n):
                S = S1 if k == 1 else (S2 if k == 2 else S3)
                for j in range(len(S)):
                    x = (m[i, s] - run(S[j], 0, k, G[i], s, n, U)) * 6 // (n - k)
                    if x < best: best = x
                    if best <= 0: break
                if best <= 0: break
            c[i, s] = best
    return m, c

@nb.njit(parallel=True, cache=True)
def scan(G, n, U, m, c, order):                     # for each first machine: best cost over all partners, start-only and every-period
    N = len(order); a = np.zeros(N, np.int64); b = np.zeros(N, np.int64)
    for x in nb.prange(N):
        i = order[x]
        for y in range(x + 1):                      # order is by falling cap, so each unordered pair is seen once
            j = order[y]
            if run(G[i], 0, n, G[j], 0, n, U) != m[j, 0] or run(G[j], 0, n, G[i], 0, n, U) != m[i, 0]: continue
            t = min(c[i, 0], c[j, 0]); a[x] = max(a[x], t)
            # every period: the long-run averages do not change along the play, but the opponent's state, and so m and c, can
            s, r = 0, 0; seen = np.zeros(16, np.bool_); ok = True
            while not seen[4 * s + r]:
                seen[4 * s + r] = True
                if m[i, s] != m[i, 0] or m[j, r] != m[j, 0]: ok = False; break
                t = min(t, c[i, s], c[j, r]); s, r = G[i][n + 2 * s + G[j][r]], G[j][n + 2 * r + G[i][s]]
            if ok: b[x] = max(b[x], t)
    return a.max(), b.max()

def settings(count, seed=1):
    out = [(5, 3, 1, 0), (3, 2, 0, -1), (10, 9, 1, 0), (6, 5, 0, -5), (9, 6, 3, 0), (9, 6, 5, 0), (4, 3, 2, 1), (4, 3, 2, 0), (7, 4, 3, 0), (20, 13, 3, 1), (24, 23, 0, -1), (9, 8, 7, 0)]
    rnd = random.Random(seed)
    while len(out) < count:
        S, P, R, T = sorted(rnd.sample(range(0, 40), 4))
        if 2 * R > T + S: out.append((T, R, P, S))
    return out[:count]

if __name__ == '__main__':
    nmax = int(sys.argv[1]); count = int(sys.argv[2]) if len(sys.argv) > 2 else (300 if nmax == 3 else 14)
    G = {k: machines(k) for k in (1, 2, 3)}; H = {n: machines(n, True) for n in range(2, nmax + 1)}; t0 = time.time()
    print('machines per size (each behaviour named once, unreachable states dropped):', {n: len(H[n]) for n in H}, flush=True)
    bad3 = bad4 = badsize = kinds = 0; reg = {'2P<=R+S': 0, '2P>R+S': 0, 'T+S<=2P': 0}; win = {}
    for T, R, P, S in settings(count):
        U = np.array([[R, S], [T, P]], dtype=np.int64)
        l2 = max(F(N * (R - P) - (T - R), N * (N + 1)) for N in range(1, 400)); alt = max(F(0), min(F(T - R, 2), F(T + S, 2) - P))
        reg['T+S<=2P' if T + S <= 2 * P else '2P<=R+S' if 2 * P <= R + S else '2P>R+S'] += 1
        r4, r3 = {}, {}
        for n in range(2, nmax + 1):
            m, c = caps(H[n], n, U, G[1], G[2], G[3]); idx = np.nonzero(c[:, 0] > 0)[0]; idx = idx[np.argsort(-c[idx, 0], kind='stable')]
            if n == 4:                              # only caps at or above the claimed limits can matter (2 alt / 3 is the proved size bound); none skipped if alt = 0
                g4 = max(F((k - 1) * (R - P) - (T - R), k * (k - 1)) for k in (2, 3, 4)); floor = min(2 * alt / 3, max(alt, g4)); idx = idx[c[idx, 0] >= int(floor * LC * 6)]
            x, y = scan(H[n], n, U, m, c, idx) if len(idx) else (0, 0); r4[n], r3[n] = F(int(x), LC * 6), F(int(y), LC * 6)
        big3, big4 = max(r3.values()), max(r4.values())
        N2 = max(range(1, 400), key=lambda N: F(N * (R - P) - (T - R), N * (N + 1)))       # cooperation needs N2 + 1 states to reach lambda_2
        want4 = max(alt, *(F((n - 1) * (R - P) - (T - R), n * (n - 1)) for n in range(2, nmax + 1)))   # the claim restricted to sizes <= nmax
        e3 = big3 != alt; e4 = big4 != max(want4, 0); es = any(r3[n] > 2 * alt / (n - 1) for n in r3 if n >= 3)
        bad3 += e3; bad4 += e4; badsize += es
        if e3 or e4 or es or count <= 20: print(f'T,R,P,S={T},{R},{P},{S}: every-period {[str(v) for v in r3.values()]} claim {alt}; start-only {[str(v) for v in r4.values()]} claim {max(want4, 0)} (lambda_2={l2} at N={N2})', 'MISMATCH' if e3 or e4 or es else 'ok', f'{time.time()-t0:.0f}s', flush=True)
    print(f'{count} payoff settings {reg}, sizes 2..{nmax}: lambda_3 mismatches {bad3}, lambda_4 mismatches {bad4}, size-bound violations {badsize}, {time.time()-t0:.0f}s')
