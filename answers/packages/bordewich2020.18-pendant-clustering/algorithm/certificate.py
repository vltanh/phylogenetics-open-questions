"""Check an emitted packing, both agreement backbones, and per-quotient local budgets."""
from pathlib import Path
import json
import sys
from solver import Tree, quotients, read_instance


def canonical(expr,intern):
    tree=Tree(expr)
    codes=[]
    for i,pair in enumerate(tree.child):
        key=('leaf',tree.label[i]) if not pair else tuple(sorted(codes[v] for v in pair))
        codes.append(intern.setdefault(key,len(intern)))
    return codes[-1]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(trees,result,ell):
    side=result['packing_tree']-1
    if side not in (0,1):
        raise ValueError('invalid packing side')
    t,u=trees[side],trees[1-side]
    used=set()
    for q in result['triples']:
        require(len(q) == len(set(q)) == 3, 'a packed triple must contain three distinct labels')
        for tree,first in [(t,True),(u,False)]:
            a,b,c=(tree.leaf[x] for x in q)
            pair=tree.lca(a,b)
            root=tree.lca(pair,c)
            require((pair != root) == first, 'a packed triple must have different resolutions')
            if first:
                hull={root}
                for v in (a,b,c):
                    while v!=root:
                        hull.add(v)
                        v=tree.up[0][v]
                require(hull.isdisjoint(used), 'packed hulls overlap')
                used.update(hull)
    require(len(result['triples']) == result['lower_bound'], 'packing size differs from reported lower bound')
    ans=result['witness']
    if ans is None:
        require(not result['unrestricted_optimal'], 'an optimal result needs a witness')
        return
    x=set(trees[0].leaf)
    matched='global_clade' in ans
    global_labels=set(ans['global_clade'] if matched else ans['global_cuts'])
    require(global_labels < x, 'global cuts must leave a nonempty outside')
    parts=[('outside',x-global_labels)]
    if matched and global_labels:
        for tree in trees:
            indices=[tree.leaf[a] for a in global_labels]
            lca=indices[0]
            for v in indices[1:]:
                lca=tree.lca(lca,v)
            require(tree.size[lca] == len(global_labels), 'matched global cut is not a shared clade')
        parts.append(('inside',global_labels))
    total=int(bool(global_labels)) if matched else len(global_labels)
    consumed=set()
    for region,labels in parts:
        a,b=(Tree(tree.restricted(x-labels)) for tree in trees)
        by_index={idx:set(Tree(left).leaf) for idx,left,right in quotients(a,b)}
        gone=set()
        clusters=set()
        for i,group in enumerate(ans['local_cuts']):
            if group.get('component','outside')!=region:
                continue
            K=group['cluster']
            D=set(group['cuts'])
            require(K not in clusters and K in by_index and D <= by_index[K] and D <= labels
                    and len(D) == len(group['cuts']) <= ell, 'invalid local cut list or budget')
            require(gone.isdisjoint(D), 'a pendant cut is repeated')
            consumed.add(i)
            clusters.add(K)
            gone.update(D)
        require(gone < labels, 'local cuts removed the entire backbone')
        names={}
        require(canonical(a.restricted(gone),names) == canonical(b.restricted(gone),names), 'the reduced backbones disagree')
        total+=len(gone)
    require(len(consumed) == len(ans['local_cuts']), 'a local cut has an unknown component')
    require(total == ans['cuts'] >= result['lower_bound'], 'cut counts disagree')
    require(result['unrestricted_optimal'] == (total == result['lower_bound']), 'incorrect optimality flag')


if __name__=='__main__':
    filename,resultfile,ell=sys.argv[1:]
    with Path(filename).open() as source:
        trees=read_instance(source)
    verify(trees,json.loads(Path(resultfile).read_text()),int(ell))
    print('All supplied lower and upper witnesses checked.')
