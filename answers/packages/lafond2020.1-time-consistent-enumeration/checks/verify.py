"""Independent finite checks for the source model and both enumerators."""
import json
from collections import defaultdict
from itertools import combinations, product
from functools import lru_cache
from solver import *


def partitions(xs):
    if not xs:
        yield []
        return
    a, *rest = xs
    for p in partitions(rest):
        yield [frozenset([a])] + p
        for i in range(len(p)):
            yield p[:i] + [p[i] | {a}] + p[i+1:]


@lru_cache(None)
def all_phylogenies(labels):
    """Independent set-partition recursion, permitting every polytomy."""
    if len(labels) == 1:
        return (labels[0],)
    out = []
    for p in partitions(list(labels)):
        if len(p) < 2:
            continue
        for kids in product(*(all_phylogenies(tuple(sorted(c))) for c in p)):
            out.append(tree(*kids))
    assert len(out) == len(set(out))
    return tuple(out)


def direct_reconciliation_exists(g, s):
    """Exponential independent oracle: enumerate literal species-edge maps.

    Uses source (M1)--(M3), then the B1/B2 time inequalities, rather than
    source auxiliary A1--A4 or informative-triplet compatibility.
    """
    ns, gedges, ds = records(g)
    cs, se = hierarchy(s)
    root = taxa(s)
    plant = root | {-1}
    sedges = se + [(plant, root)]
    lcas = {v: min((c for c in cs if ds[v] <= c), key=len) for v in range(len(ns))}
    def ancestral(a, b):
        if a[0] == b[0] == 'n':
            return b[1] <= a[1]
        if a[0] == b[0] == 'e':
            return b[2] <= a[2]
        if a[0] == 'n':
            return b[1] <= a[1]
        return b[1] <= a[2]
    def incomparable(a, b):
        return not ancestral(a, b) and not ancestral(b, a)
    ds_nodes = [v for v, nd in enumerate(ns) if nd.kind in {'D','T'}]
    choices = [[('e',p,c) for p,c in sedges if ds[v] <= c] for v in ds_nodes]
    fixed = {v: ('n',lcas[v]) for v,nd in enumerate(ns) if nd.kind in {'L','S'}}
    for select in product(*choices):
        mu = fixed | dict(zip(ds_nodes, select))
        ok = True
        for u,v,tr in gedges:
            if tr:
                ok &= incomparable(mu[u], mu[v])
            else:
                ok &= ancestral(mu[u], mu[v])
                if ns[u].kind == 'S' or ns[v].kind == 'S':
                    ok &= mu[u] != mu[v]
        for u,nd in enumerate(ns):
            if nd.kind == 'S':
                ch = [v for a,v,tr in gedges if a == u]
                ok &= all(incomparable(mu[a],mu[b]) for a,b in combinations(ch,2))
        if not ok:
            continue
        def time_node(v):
            return ('s',mu[v][1]) if mu[v][0] == 'n' else ('g',v)
        es = {(('s',p),('s',c)) for p,c in sedges}
        es |= {(time_node(u),time_node(v)) for u,v,_ in gedges}
        for v in ds_nodes:
            _,p,c = mu[v]
            es.add((('s',p),('g',v)))
            es.add((('g',v),('s',c)))
        vs = {x for e in es for x in e}
        if peeled(vs,es) == vs:
            return True
    return False


def event_variants(t):
    if isinstance(t,int):
        yield leaf(t)
    else:
        assert len(t)==2
        for a,b in product(event_variants(t[0]),event_variants(t[1])):
            yield event('S',a,b)
            yield event('D',a,b)
            yield event('T',(a,True),b)
            yield event('T',a,(b,True))


def main():
    count = defaultdict(int)
    # Complete defining-triple test on every binary tree through six taxa.
    for n in range(1,7):
        labels = tuple(range(n))
        bs = list(all_binary(labels))
        for b in bs:
            rs = defining_triples(b)
            assert build(labels,rs)==b
            count['defining_codes'] += 1
        if n<=5:
            for b in bs:
                code=defining_triples(b)
                matches=[s for s in all_phylogenies(labels) if all(displays(s,r) for r in code)]
                assert matches==[b]
                count['independent_unique_code_checks'] += 1
    # Actual source-model maps independently validate A(T,S) on both binary
    # and nonbinary species trees, including transfer-rich inputs.
    cases=[]
    for n in (2,3,4):
        gs=[g for b in all_binary(range(n)) for g in event_variants(b)]
        cases.extend(gs if n<4 else gs[::11])
    # Repeated species and speciation polytomies.
    cases += [event('D',event('S',leaf(0),leaf(1)),event('S',leaf(0),leaf(2))),
              event('S',leaf(0),leaf(1),leaf(2),leaf(3)),
              event('T',event('D',leaf(0),leaf(0)),(event('S',leaf(1),leaf(2)),True))]
    for g in cases:
        labels=tuple(sorted(validate_gene(g)))
        ss=all_phylogenies(labels)
        exact=[]
        for s in ss:
            truth=direct_reconciliation_exists(g,s)
            assert truth==time_consistent(g,s),(g,s,truth)
            if truth:exact.append(s)
            count['literal_mapping_comparisons'] += 1
        witness=completion(g)
        assert (witness is not None)==bool(exact)
        if witness is not None:assert witness in exact
        bs=list(enumerate_binary(g))
        assert len(bs)==len(set(bs))
        assert set(bs)=={s for s in exact if binary(s)}
        got=list(enumerate_all(g))
        assert len(got)==len(set(got))
        assert set(got)==set(exact)
        count['gene_instances'] += 1
        count['binary_outputs'] += len(bs)
        count['all_topology_outputs'] += len(got)
        for r in [triple(*p) for p in combinations(labels,3)]:
            ag=attach(g,[r])
            assert informative(ag)==informative(g)|{r}
            for s in ss:
                assert time_consistent(ag,s)==(time_consistent(g,s) and displays(s,r))
                count['gadget_semantic_comparisons'] += 1
    # Canonical owner stability, all intermediates through five taxa.
    for n in range(2,6):
        for u in all_phylogenies(tuple(range(n))):
            b=canonical_refinement(u)
            cu,cb=clusters(u),clusters(b)
            optional=sorted(cb-cu,key=lambda c:(len(c),tuple(sorted(c))))
            for mask in range(1<<len(optional)):
                mid=from_clusters(cu|{c for i,c in enumerate(optional) if mask>>i&1})
                assert canonical_refinement(mid)==b
                count['canonical_interval_checks'] += 1
    # Unconstrained all-duplication data attain the entire search space.
    g=event('D',*(leaf(i) for i in range(5)))
    stats=defaultdict(int)
    got=list(enumerate_all(g,stats))
    assert len(got)==len(set(got))==236
    assert set(got)==set(all_phylogenies(tuple(range(5))))
    count['unconstrained_five_taxon_outputs']=len(got)
    count['unconstrained_oracle_calls']=stats['oracle_calls']
    count['unconstrained_contraction_tests']=stats['contraction_tests']
    print(json.dumps(dict(count),indent=2,sort_keys=True))


if __name__=='__main__':main()
