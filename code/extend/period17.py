"""Example of a joint cycle that the former fixed scale could not represent."""
from fractions import Fraction
op = [0,0,0,0,1]
opp_next = [[0,1],[1,2],[2,3],[3,4],[0,4]]
reply = [0,1,0,0]
reply_next = [[1,0],[2,2],[3,2],[0,3]]
for U in [[[3,0],[5,1]], [[9,0],[10,1]]]:
    seen, rewards = {}, []
    i = j = 0
    while (i,j) not in seen:
        seen[i,j] = len(rewards)
        x, y = reply[j], op[i]
        rewards.append(U[x][y])
        i, j = opp_next[i][x], reply_next[j][y]
    cycle = rewards[seen[i,j]:]
    length, total = len(cycle), sum(cycle)
    assert length == 17
    actual = Fraction(total, length)
    scaled = Fraction(total*(720720//length),720720)
    assert scaled != actual
    print(U, 'length', length, 'true', actual, 'fixed scale', scaled, 'error', actual-scaled)


    # Replay the same forced reply through the corrected scoring engine.
    import numpy as np
    from sizes import _search
    arr = lambda z: np.array(z,dtype=np.int64)
    got = _search(4,arr(op),arr(opp_next),arr(reply),arr(reply_next),4,0,0,
                  np.full((4,5),-1,np.int64),np.zeros(21,np.int64),0,arr(U))
    assert Fraction(*got) == actual
