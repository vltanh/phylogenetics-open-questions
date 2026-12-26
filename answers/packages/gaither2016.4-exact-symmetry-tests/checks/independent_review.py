"""Independent raw-alignment enumeration for exact quartet calibration."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path
import importlib.util
import random
import sys

module_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / 'tools/quartet_symmetry.py'
spec = importlib.util.spec_from_file_location('target', module_path)
target = importlib.util.module_from_spec(spec)
spec.loader.exec_module(target)


def apply_swaps(loci, bits):
    return [[tuple(p[:2]) + ((p[3], p[2]) if bit else (p[2], p[3])) for p in locus]
            for locus, bit in zip(loci, bits)]


def raw_score(loci):
    counts = Counter(tuple(p) for locus in loci for p in locus)
    alphabet = sorted({x for p in counts for x in p})
    return sum(abs(counts[(a,b,c,d)]-counts[(a,b,d,c)])
               for a in alphabet for b in alphabet for c in alphabet for d in alphabet if c<d)


def raw_histogram(loci):
    return Counter(raw_score(apply_swaps(loci,bits)) for bits in product((0,1),repeat=len(loci)))


def audit():
    rng=random.Random(20261129)
    locus_cases=site_cases=rank_checks=0
    for _ in range(48):
        loci=[[[rng.randrange(3) for _ in range(4)] for _ in range(rng.randrange(4))]
              for _ in range(rng.randrange(1,5))]
        independent=raw_histogram(loci)
        answer=target.analyze(loci)
        assert answer['histogram']==dict(sorted(independent.items()))
        assert answer['raw_count_statistic']==raw_score(loci)
        locus_cases+=1
        if sum(map(len,loci)) <= 8:
            site_hist=raw_histogram([[p] for locus in loci for p in locus])
            assert target.analyze(loci,units='sites')['histogram']==dict(sorted(site_hist.items()))
            site_cases+=1
        count=2**len(loci)
        for alpha in [Q(0),Q(1,20),Q(1,4),Q(1,2),Q(1)]:
            rejected=0
            for value,mass in independent.items():
                tail=Q(sum(c for score,c in independent.items() if score>=value),count)
                rejected+=mass*(tail<=alpha)
            assert Q(rejected,count)<=alpha
            rank_checks+=1
    graph_cases=graph_assignments=0
    possible=list(combinations(range(4),2))
    for flags in product((0,1),repeat=len(possible)):
        edges=[e for e,f in zip(possible,flags) if f]
        if not edges:continue
        data=target.graph_alignment(4,edges)['loci']
        for bits in product((0,1),repeat=4):
            assert raw_score(apply_swaps(data,bits))==2*sum(bits[u]!=bits[v] for u,v in edges)
            graph_assignments+=1
        graph_cases+=1
    linked=[[[0,0,0,1]]*5]
    assert target.analyze(linked)['tail_probability']=='1'
    assert target.analyze(linked,units='sites')['tail_probability']=='1/16'
    for m in range(1,8):
        same=[[[0,0,0,1]]] * m
        assert Q(target.analyze(same)['tail_probability'])==Q(2,2**m)
    print(dict(locus_histograms=locus_cases,site_histograms=site_cases,
               rank_size_checks=rank_checks,graphs=graph_cases,
               graph_assignments=graph_assignments,linked_counterexample=True,
               sharp_p_floors=7))


if __name__=='__main__':
    audit()
