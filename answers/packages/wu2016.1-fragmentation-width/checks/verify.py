#!/usr/bin/env python3
"""Independent exact checks; no simulation and no floating-point tolerance."""
import json
import sys
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from algorithm import (Population, apply_count_plan, assembly_plan, components,
                       from_topology, graft_factor, history_weight, leaves,
                       nodes, probability, product_q, rate)


@lru_cache(maxsize=None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    first, rest = labels[0], labels[1:]
    result = []
    for mask in range(1 << len(rest)):
        left = (first,) + tuple(x for i, x in enumerate(rest) if mask >> i & 1)
        right = tuple(x for i, x in enumerate(rest) if not mask >> i & 1)
        if right:
            result.extend((a, b) for a in trees(left) for b in trees(right))
    return tuple(result)


def ordinary(gene, species, mapping=None):
    """Enumerate ordinary ancestral configurations, never using compression.

    A state is the SET OF GENE NODES representing all actual extant lineages.
    At every event enumerate only pairs that are siblings in the fixed gene
    tree. Distinct event orders are counted separately. No history counts,
    coarse skeleton weights, or component-count vectors are used here.
    """
    mapping = mapping or {x: x for x in leaves(gene)}
    internals = [t for t in nodes(gene) if not isinstance(t, str)]

    def advance(table, survival, root):
        out = defaultdict(Q)
        for entering, mass in table.items():
            configurations = {entering: 1}
            n = len(entering)
            for k in range(n, 0, -1):
                for configuration, multiplicity in configurations.items():
                    if root:
                        if k == 1:
                            out[configuration] += mass*multiplicity/product_q(
                                rate(j) for j in range(2, n+1))
                    else:
                        out[configuration] += mass*multiplicity*history_weight(n,k,survival)
                new = defaultdict(int)
                for configuration, multiplicity in configurations.items():
                    for node in internals:
                        if node[0] in configuration and node[1] in configuration:
                            new[(configuration-{node[0],node[1]})|{node}] += multiplicity
                configurations = new
        return {key:value for key,value in out.items() if value}

    def recurse(pop, root=False):
        if pop.children is None:
            table = {frozenset(g for g,s in mapping.items() if s == pop.name): Q(1)}
        else:
            left, right = recurse(pop.children[0]), recurse(pop.children[1])
            table = defaultdict(Q)
            for F,p in left.items():
                for H,q in right.items():
                    table[F|H] += p*q
        output = advance(table, pop.survival, root)
        return output.get(frozenset([gene]),Q(0)) if root else output
    return recurse(species,True)


def verify_assembly(gene, species, mapping=None):
    mapping=mapping or {x:x for x in leaves(gene)}
    checked=0
    def recurse(pop):
        nonlocal checked
        present=frozenset(g for g,s in mapping.items() if s in pop.taxa())
        target=components(gene,present)
        if pop.children is not None:
            old=recurse(pop.children[0])+recurse(pop.children[1])
            plan=assembly_plan(old,target,gene)
            for r in product(*(range(1,len(leaves(c))+1) for c in old)):
                direct=[graft_factor(c,dict(zip(old,r))) for c in target]
                expected=(tuple(x[0] for x in direct),int(product_q(x[1] for x in direct)))
                assert apply_count_plan(plan,r)==expected
                checked+=1
        return target
    recurse(species)
    return checked


def run():
    scalar_count=0
    for x in (Q(0),Q(1),Q(1,2),Q(2,3)):
        for a in range(1,13):
            for b in range(1,a+1):
                direct=sum((x**rate(j)/product_q(rate(k)-rate(j)
                    for k in range(b,a+1) if k!=j)
                    for j in range(b,a+1)),Q(0))
                assert history_weight(a,b,x)==direct
                scalar_count+=1
    pair_count=0
    norm_count=0
    assembly_count=0
    for n in range(2,6):
        alltrees=trees(tuple(str(i) for i in range(n)))
        for species_topology in alltrees:
            species=from_topology(species_topology)
            total=Q(0)
            for gene in alltrees:
                p,stats=probability(gene,species)
                assert p==ordinary(gene,species),(gene,species_topology,p)
                total+=p
                pair_count+=1
                assembly_count+=verify_assembly(gene,species)
            assert total==1,(species_topology,total)
            norm_count+=1
        print(f"all {len(alltrees)**2} gene/species pairs on {n} leaves: exact agreement",flush=True)

    mapping={str(i):str(i//2) for i in range(6)}
    species=from_topology((("0","1"),"2"))
    for gene in trees(tuple(str(i) for i in range(6)))[::9]:
        p,_=probability(gene,species,mapping)
        assert p==ordinary(gene,species,mapping)
        pair_count+=1
        assembly_count+=verify_assembly(gene,species,mapping)

    # Heterogeneous finite, zero-duration, and infinite limiting branches.
    for survival in (Q(0),Q(1),Q(1,3),Q(2,3)):
        species=Population(children=(
            Population(children=(Population(name="0",survival=Q(1,3)),
                                 Population(name="1",survival=Q(2,3))), survival=survival),
            Population(name="2",survival=Q(1))), survival=Q(1,2))
        for gene in trees(tuple(str(i) for i in range(6)))[::63]:
            p,_=probability(gene,species,mapping)
            assert p==ordinary(gene,species,mapping)
            pair_count+=1

    # A direct known three-lineage check, separate from the oracle.
    species=from_topology((("A","B"),"C"),Q(1,2))
    assert probability((("A","B"),"C"),species)[0]==Q(2,3)
    assert probability((("A","C"),"B"),species)[0]==Q(1,6)
    assert probability((("B","C"),"A"),species)[0]==Q(1,6)

    result={"status":"passed","exact_probability_comparisons":pair_count,
            "normalization_checks":norm_count,"assembly_state_checks":assembly_count,
            "scalar_branch_checks":scalar_count,
            "arithmetic":"fractions.Fraction; exact equality",
            "lean_compilation":"not run"}
    print(json.dumps(result,indent=2))
    return result

if __name__=="__main__":
    result=run()
    if len(sys.argv)>1:
        Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+"\n")
