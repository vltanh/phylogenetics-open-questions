"""Check an emitted packing, both agreement backbones, and per-quotient local budgets."""
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from solver import Tree, quotients, read_instance


def canonical(expr,intern):
    tree=Tree(expr)
    codes=[]
    for i,pair in enumerate(tree.child):
        key=('leaf',tree.label[i]) if not pair else tuple(sorted(codes[v] for v in pair))
        codes.append(intern.setdefault(key,len(intern)))
    return codes[-1]


def verify(trees,result,ell):
    side=result['packing_tree']-1
    if side not in (0,1):
        raise ValueError('invalid packing side')
    t,u=trees[side],trees[1-side]
    used=set()
    for q in result['triples']:
        assert len(q)==len(set(q))==3
        for tree,first in [(t,True),(u,False)]:
            a,b,c=(tree.leaf[x] for x in q)
            pair=tree.lca(a,b)
            root=tree.lca(pair,c)
            assert (pair!=root)==first
            if first:
                hull={root}
                for v in (a,b,c):
                    while v!=root:
                        hull.add(v)
                        v=tree.up[0][v]
                assert hull.isdisjoint(used)
                used.update(hull)
    assert len(result['triples'])==result['lower_bound']
    ans=result['witness']
    if ans is None:
        assert not result['unrestricted_optimal']
        return
    x=set(trees[0].leaf)
    matched='global_clade' in ans
    global_labels=set(ans['global_clade'] if matched else ans['global_cuts'])
    assert global_labels < x
    parts=[('outside',x-global_labels)]
    if matched and global_labels:
        for tree in trees:
            indices=[tree.leaf[a] for a in global_labels]
            lca=indices[0]
            for v in indices[1:]:
                lca=tree.lca(lca,v)
            assert tree.size[lca]==len(global_labels)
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
            assert K not in clusters and D<=by_index[K] and D<=labels and len(D)==len(group['cuts'])<=ell
            assert gone.isdisjoint(D)
            consumed.add(i)
            clusters.add(K)
            gone.update(D)
        assert gone<labels
        names={}
        assert canonical(a.restricted(gone),names)==canonical(b.restricted(gone),names)
        total+=len(gone)
    assert len(consumed)==len(ans['local_cuts'])
    assert total==ans['cuts']>=result['lower_bound']
    assert result['unrestricted_optimal']==(total==result['lower_bound'])


if __name__=='__main__':
    filename,resultfile,ell=sys.argv[1:]
    with Path(filename).open() as source:
        trees=read_instance(source)
    verify(trees,json.loads(Path(resultfile).read_text()),int(ell))
    print('All supplied lower and upper witnesses checked.')
