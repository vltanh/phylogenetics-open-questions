"""Exact synthetic validation for larger SNAP core branch-and-bound."""

from collections import Counter
from fractions import Fraction as F
from random import Random

from blocks import Blocks, chunk_sites
from pairwise import exact_site, split_caps
from snap_search import FixedCFN, completions, geometry, moves, parity, refinements

PEAK_COUNTS = {8:3,28:5,1:5,26:3,16:5,12:5,23:4,27:5,19:4,18:3,10:5,14:2}
LARGE_COUNTS = {0:14,1:1,2:1,4:2,12:3,14:6,15:4,16:1,31:1,32:2,45:1,47:3,48:3,50:1,
                51:1,52:1,54:1,55:1,62:1,63:1,64:1,67:1,76:1,77:1,112:1,114:1,115:1,127:4}


def nni_case():
    root = tuple(range(1,6))
    anchor = (((1,3),4),(2,5))
    target = ((1,4),((2,3),5))
    model = FixedCFN(6,(3,4),(3,4),PEAK_COUNTS)
    values = {tree:model.bound(tree)[0] for tree in completions(root)}
    assert len(values) == 105 and max(values,key=values.get) == target
    assert len(set(moves(anchor))) == 6 and all(values[m]<values[anchor] for m in moves(anchor))
    assert F(800) < F(values[target],values[anchor]) < F(900)
    blocks = Blocks(model,chunk_sites(PEAK_COUNTS,3))
    stopped = model.search(root,anchor,budget=1,block_bound=blocks)
    assert stopped.lower <= values[target] <= stopped.upper and not stopped.exact
    found = model.search(root,anchor,block_bound=blocks)
    assert found.tree == target and found.exact
    print('Six ports: strict local optimum against all six NNI neighbors; '
          f'larger SNAP likelihood ratio {float(F(values[target],values[anchor])):.6f}.')


def eight_ports():
    root = tuple(range(1,8))
    target = ((1,(2,3)),((4,5),(6,7)))
    model = FixedCFN(8,(7,8),(1,2),LARGE_COUNTS)
    scores = {t:model.bound(t)[0] for t in completions(root)}
    assert len(scores) == 10395 and max(scores,key=scores.get) == target
    assert sum(v == scores[target] for v in scores.values()) == 1
    plain = model.search(root,target)
    size_one = model.search(root,target,block_bound=Blocks(model,chunk_sites(LARGE_COUNTS,1)))
    size_three = model.search(root,target,block_bound=Blocks(model,chunk_sites(LARGE_COUNTS,3)))
    assert all(trial.exact and trial.lower == scores[target] for trial in (plain,size_one,size_three))
    assert (plain.exact_topologies,size_one.exact_topologies,size_three.exact_topologies)==(10396,100,49)
    print('Eight ports: 10,395 complete topologies. Fourier alone scores all; '
          f'single-pattern bounds score {size_one.exact_topologies-1}, '
          f'triples score {size_three.exact_topologies-1}, excluding one shared incumbent evaluation.')
    print(f'Triples score {size_three.bounds} partial or completed cores and expand '
          f'{size_three.expanded}, with {size_three.pruned} pruned queue entries.')


def parity_extrema():
    checked = 0
    for n in range(4,9):
        trees = tuple(completions(tuple(range(1,n))))
        cuts = tuple(geometry(t)[0] for t in trees)
        for k in range(0,n+1,2):
            marks = (1 << k)-1
            counts = [sum((c & marks).bit_count()%2 for c in view) for view in cuts]
            predicted = parity(tuple(1 << i for i in range(n)),marks)
            assert min(counts)==0 and max(counts)==predicted
            checked += len(cuts)
    print(f'Parity extrema: {checked} topology and marked-count combinations.')


def independent_bounds():
    rng = Random(48072)
    checks = Counter()
    stationary = (F(1,2),F(3,10),F(1,5))
    for n in range(4,7):
        root = tuple(range(1,n))
        for trial in range(10):
            partial = rng.choice((root,*refinements(root)))
            terms = {i:rng.randrange(1,4) for i in rng.sample(range(1<<(n-1)),3)}
            model = FixedCFN(n,(4,5),(7,9),terms)
            blocks = tuple(Blocks(model,chunk_sites(terms,k)) for k in (1,2,3))
            actual = [model.bound(t)[0] for t in completions(partial)]
            assert max(actual)==blocks[-1](partial)
            assert blocks[0](partial) >= blocks[1](partial) >= blocks[2](partial)
            assert model.bound(partial)[0] >= max(actual)
            checks['block bounds'] += len(actual)

            pendant = tuple(F(rng.randrange(3,9),9) for _ in range(n))
            messages = tuple(tuple(F(rng.randrange(0,9),8) for _ in range(3)) for _ in range(n))
            softcap = split_caps(partial,stationary,messages,pendant,F(1,3),F(5,6))
            for t in completions(partial):
                for f in (F(1,3),F(1,2),F(5,6)):
                    actual_site = exact_site(t,stationary,messages,pendant,f)
                    assert 0 <= actual_site <= softcap <= 1
                    checks['soft pair bounds'] += 1
            # Independent pruning at the first tree checks the integer Fourier evaluator.
            t=next(completions(partial))
            for (pattern,_), val in zip(model.sites, model.site_upper(t)[0]):
                observations=tuple(tuple(int((pattern >> i)%2 == s) for s in (0,1))
                                   for i in range(n))
                site = exact_site(t,(F(1,2),F(1,2)),observations,(F(4,5),)*n,F(7,9))
                assert F(val,model.scale) == site
                checks['Fourier versus pruning']+=1
    print(dict(checks))


if __name__ == '__main__':
    independent_bounds()
    parity_extrema()
    nni_case()
    eight_ports()
