from itertools import product
from random import Random
from graph_check import canonical, graph, restricted_graph
from solve import amalgamate, decode, labels, maximize, states, trace
from networks import networks, paste, restrict, subsets


def main():
    X, Y = frozenset('abc'), frozenset('ade')
    outer, inner = networks(X), networks(Y)
    for a, b in product(outer, inner):
        joined = paste(a, b, 'a')
        assert restrict(joined, X) == a and restrict(joined, Y) == b
    print('Singleton-paste tests:', len(outer)*len(inner))
    X, Y = frozenset('abc'), frozenset('abd')
    common = X & Y
    compatible = {(restrict(n, X), restrict(n, Y)) for n in networks(X | Y)}
    shared_agreement = {(a,b) for a,b in product(networks(X),networks(Y))
                        if restrict(a,common) == restrict(b,common)}
    assert compatible <= shared_agreement
    print('Labelled one-, two-, three-, four-taxon networks:',
          *(len(networks(frozenset('abcd'[:i]))) for i in range(1,5)))
    print('Matching shared binet, globally compatible:',len(shared_agreement),len(compatible))
    if shared_agreement != compatible:
        print('Incompatible shared-binet example:',min(shared_agreement-compatible))

    graph_cases = 0
    for n in networks(X | Y):
        for kept in subsets(X | Y):
            assert canonical(restricted_graph(n, kept)) == canonical(graph(restrict(n, kept)))
            graph_cases += 1
    print('Independent lowest-stable-ancestor graph restrictions:', graph_cases)
    decode_cases = 0
    for state in states(X | Y):
        for kept in subsets(X | Y):
            assert decode(trace(state, kept)) == restrict(decode(state), kept)
            decode_cases += 1
    print('Decoded decorated restrictions:', decode_cases)
    pairs = 0
    extensions = set()
    for a, b in product(states(X), states(Y)):
        if trace(a,common) == trace(b,common):
            joined = amalgamate(a,b)
            assert trace(joined,X) == a and trace(joined,Y) == b
            extensions.add((decode(a),decode(b))); pairs += 1
    assert extensions == compatible
    print('Compatible decorated trinet traces glued:',pairs)
    rng = Random(19443)
    for _ in range(40):
        requests = [(rng.choice(networks(domain)), rng.randrange(1,10))
                    for domain in [X, Y, X, Y, X, Y]]
        score, witness = maximize([X, Y],[None,0], requests)
        def weight(n):
            return sum(w for t,w in requests if restrict(n,labels(t)) == t)
        assert score == weight(witness) == max(map(weight,networks(X|Y)))
    print('Weighted tree-decomposition instances versus all networks:',40)


if __name__ == '__main__':
    main()
