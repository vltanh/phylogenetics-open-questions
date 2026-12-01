"""Compare the exact graph language with an independent pairwise edit table."""
from itertools import product
from detours import Graph, detours, string_graph


def edit(s,t):
    prev = list(range(len(t)+1))
    for i,a in enumerate(s,1):
        cur=[i]
        for j,b in enumerate(t,1):
            cur.append(min(prev[j]+1,cur[-1]+1,prev[j-1]+(a!=b)))
        prev=cur
    return prev[-1]


def words(n):
    return [''.join(x) for k in range(n+1) for x in product('01',repeat=k)]


def main():
    inputs = [string_graph(s) for s in words(2)]
    inputs.append(Graph(0,[2,3],[(0,None,1),(1,'0',2),(0,'1',2),(2,'0',3)]))
    tested = 0
    for g,h in product(inputs,repeat=2):
        xs, ys = g.words(), h.words()
        D = min(edit(x,y) for x in xs for y in ys)
        for slack in range(4):
            B = D+slack
            candidates = words(min(max(map(len,xs)),max(map(len,ys)))+B)
            oracle = {z for z in candidates if min(edit(z,x) for x in xs)
                      + min(edit(z,y) for y in ys) <= B}
            got = detours(g,h,'01',B).words()
            assert got == oracle, (xs,ys,B,oracle-got,got-oracle)
            if slack < 2:
                assert got == detours(g,h,'01',B,regular=True).words()
            tested += 1
    empty=string_graph('')
    assert detours(empty,empty,'01',2).words() == {'','0','1'}
    assert detours(empty,empty,'01',2,regular=True).words() == {''}
    print(f'{tested} full-language comparisons and the sharp slack-two example passed.')


if __name__ == '__main__':
    main()
