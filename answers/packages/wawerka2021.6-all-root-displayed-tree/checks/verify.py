"""Independent LCA/switch-enumeration checks for the new all-root solver."""
from pathlib import Path
import json
import random
import sys
from fractions import Fraction
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"solver"))
from allroot import Network,Gene,AllRootDP,solve,brute_force,displayed_trees,tree_dc


def random_tree(rng,n,labels=None):
    labels=list(range(n)) if labels is None else list(labels)
    groups=list(range(n));edges=[];next_id=n
    while len(groups)>1:
        a=groups.pop(rng.randrange(len(groups)))
        b=groups.pop(rng.randrange(len(groups)))
        edges.extend([(next_id,a),(next_id,b)])
        groups.append(next_id);next_id+=1
    return Network(edges,dict(enumerate(labels)))


def add_retic(rng,n):
    for _ in range(200):
        a,b=rng.choice(n.edges);c,d=rng.choice(n.edges)
        if (a,b)==(c,d):continue
        t,r=max(n.nodes)+1,max(n.nodes)+2
        es=set(n.edges)-{(a,b),(c,d)}
        es.update({(a,t),(t,b),(c,r),(r,d),(t,r)})
        try:return Network(es,n.labels)
        except ValueError:pass
    return n


def random_gene(rng,n,alphabet,restrict=False):
    t=random_tree(rng,n)
    a,b=t.ch[t.root]
    es=[e for e in t.edges if t.root not in e]+[(a,b)]
    labels={v:rng.choice(alphabet) for v in t.labels}
    g=Gene(es,labels)
    if restrict:g=Gene(es,labels,[e for e in g.edges if rng.random()<.45] or [g.edges[0]])
    return g


def serial_gene(g):
    return {"edges":[list(e) for e in g.edges],"labels":g.labels,"allowed_roots":[list(e) for e in g.allowed]}


def run():
    rng=random.Random(20261129)
    counters={"network_instances":0,"root_relaxation_checks":0,"regular_certificates":0,
              "joint_optimum_checks":0,"displayed_tree_scores":0,"cross_gene_conflict_examples":0,
              "nontrivial_branching_cases":0,"restricted_root_cases":0,"zero_weight_cases":0}
    cross_example=None
    largest={"row_cells":0}
    for case in range(240):
        taxa=2+case%6
        n=random_tree(rng,taxa)
        for _ in range(case%5):n=add_retic(rng,n)
        counters["network_instances"]+=1
        genes=[random_gene(rng,2+rng.randrange(7),list(n.labels.values()),case%3==0) for _ in range(1+case%3)]
        weights=[Fraction(rng.randrange(4),1+rng.randrange(3)) for _ in genes]
        if any(w==0 for w in weights):counters["zero_weight_cases"]+=1
        if case%3==0:counters["restricted_root_cases"]+=1
        trees=list(displayed_trees(n))
        dps=[AllRootDP(g,n) for g in genes]
        for g,dp in zip(genes,dps):
            assert dp.cells==2*len(g.edges)*len(n.nodes)
            for e in g.allowed:
                exact=min(tree_dc(g,t,e) for t in trees)
                counters["displayed_tree_scores"]+=len(trees)
                assert dp.root_values[e]<=exact,(case,e,dp.root_values[e],exact)
                counters["root_relaxation_checks"]+=1
                demands=dp.demands(e)
                regular=all(sum((p,r) in demands for p in n.pa[r])<=1 for r in n.retics)
                if regular:
                    s=n.complete(demands)
                    assert tree_dc(g,s,e)==dp.root_values[e]
                    counters["regular_certificates"]+=1
        union=set().union(*(dp.demands() for w,dp in zip(weights,dps) if w))
        individually_regular=all(all(sum((p,r) in dp.demands() for p in n.pa[r])<=1 for r in n.retics) for w,dp in zip(weights,dps) if w)
        union_conflict=any(all((p,r) in union for p in n.pa[r]) for r in n.retics)
        if individually_regular and union_conflict:
            counters["cross_gene_conflict_examples"]+=1
            if cross_example is None:
                cross_example={"network":n.serial(),"genes":[serial_gene(g) for g in genes],"weights":[str(w) for w in weights]}
        result=solve(n,genes,weights)
        expected=brute_force(n,genes,weights)
        assert Fraction(result["score"])==expected,(case,result,expected)
        assert result["stats"]["search_nodes"]<=2**(len(n.retics)+1)-1
        counters["joint_optimum_checks"]+=1
        if result["stats"]["search_nodes"]>1:counters["nontrivial_branching_cases"]+=1
        if result["stats"]["row_cells"]>largest["row_cells"]:largest={"case":case,**result["stats"]}
    # A larger instance verifies the shared-message count without exponential enumeration.
    n=random_tree(rng,80)
    for _ in range(8):n=add_retic(rng,n)
    g=random_gene(rng,300,list(n.labels.values()))
    dp=AllRootDP(g,n)
    assert dp.cells==2*len(g.edges)*len(n.nodes)
    assert cross_example is not None
    out={"status":"passed","seed":20261129,**counters,"largest_exact_search":largest,
         "large_message_check":{"gene_vertices":len(g.nodes),"gene_edges":len(g.edges),"network_vertices":len(n.nodes),"row_cells":dp.cells}}
    p=Path(__file__).resolve().parent
    (p/"results.json").write_text(json.dumps(out,indent=2)+"\n")
    (p.parent/"solver"/"example.json").write_text(json.dumps(cross_example,indent=2)+"\n")
    nn=Network(cross_example["network"]["edges"],cross_example["network"]["labels"])
    gg=[Gene(x["edges"],x["labels"],x["allowed_roots"]) for x in cross_example["genes"]]
    (p.parent/"solver"/"example-output.json").write_text(json.dumps(solve(nn,gg,cross_example["weights"]),indent=2)+"\n")
    print(json.dumps(out,indent=2))


if __name__=="__main__":run()
