"""Construct a reduced binary level-at-most-two network for positive dense observations."""
from collections import Counter
from itertools import combinations,combinations_with_replacement
from math import comb
from attachments import failures
from graph import graft,substitute,tidy,tree
from hierarchy import as_tree,hierarchy,inside


def project(rows,index):
    out=set()
    for a,b,c in rows:
        x,y,z=index[a],index[b],index[c]
        if x!=y and y!=z and x!=z:
            out.add((min(x,y),max(x,y),z))
    return sorted(out)


def tables(rows,x):
    return [(a,b,c,1) for a,b,c in rows if x in (a,b,c)]


def first_arcs(g):
    parents,kids=g.maps()
    high={g.root}|set(kids[g.root])
    for v in tuple(high):
        high.update(kids[v])
    low={i for i,(u,v) in enumerate(g.edges) if not kids[v] and all(not kids[z] for z in kids[u])}
    if len(low)>40:
        return set()
    return low|{i for i,(u,v) in enumerate(g.edges) if u in high}


def root_module(labels,rows,retic_pair,stats,level):
    """Return any fitting quotient. The simple-network coverage theorem supplies completeness."""
    h=hierarchy(labels,rows)
    plain=as_tree(labels,h)
    if plain is not None:
        return tree(plain)
    if level==0:
        return None
    for x in (sorted(labels) if retic_pair is None else retic_pair):
        old=labels-{x}
        without=inside(rows,old)
        h_old=hierarchy(old,without)
        final_rows=tables(rows,x)
        if retic_pair is None:
            base_shape=as_tree(old,h_old)
            if base_shape is not None:
                base=tree(base_shape,stem=True)
                loss=failures(base,x,final_rows)
                for i,j in combinations_with_replacement(range(len(base.edges)),2):
                    if loss[i][j]==0:
                        return tidy(graft(base,i,j,x))
        if level==1:
            continue
        candidates=([frozenset()]+list(h_old) if retic_pair is None else
                    [frozenset(y for y in retic_pair if y!=x)])
        for clade in candidates:
            clade_shape=as_tree(clade,h_old) if clade else None
            if clade and clade_shape is None:
                continue
            rest=old-clade
            base_shape=as_tree(rest,hierarchy(rest,inside(without,rest))) if rest else None
            if rest and base_shape is None:
                continue
            first=set()
            for a,b,c in without:
                membership=[t in clade for t in (a,b,c)]
                if sum(membership)==2 and c in clade:
                    break
                if sum(membership)==1:
                    u,v,z=(-1 if yes else t for yes,t in zip(membership,(a,b,c)))
                    first.add((min(u,v),max(u,v),z,1))
            else:
                base=tree(base_shape,stem=True)
                eligible=first_arcs(base)
                if not eligible:
                    continue
                first_loss=failures(base,-1,first)
                for i in sorted(eligible):
                    for j in range(len(base.edges)):
                        if j in eligible and j<i or first_loss[i][j]:
                            continue
                        stage=graft(base,i,j,clade_shape)
                        stats['rank_one_scaffolds']+=1
                        loss=failures(stage,x,final_rows)
                        m=len(stage.edges)
                        stats['parent_pairs_scored']+=m*(m+1)//2
                        for a,b in combinations_with_replacement(range(m),2):
                            if loss[a][b]==0:
                                return tidy(graft(stage,a,b,x))
    return None


def reconstruct(taxa,observations,level=2):
    """Return a Graph or None, and the number of rank-one scaffolds and pairs tested."""
    names=sorted(set(taxa))
    if not names:
        raise ValueError("expected at least one taxon")
    if level not in (0,1,2):
        raise ValueError("the complete constructor supports caps zero through two")
    numbers={x:i for i,x in enumerate(names)}
    obs=set()
    for a,b,c in observations:
        if len({a,b,c})!=3 or not {a,b,c} <= numbers.keys():
            raise ValueError("bad triplet")
        x,y=sorted((numbers[a],numbers[b]))
        obs.add((x,y,numbers[c]))
    if len({frozenset(t) for t in obs})!=comb(len(names),3):
        raise ValueError("expected at least one positive observation per triple")
    full=frozenset(numbers.values())
    stats=Counter()
    h=hierarchy(full,obs)
    def visit(S,rows):
        if len(S)==1:
            return tree(next(iter(S)))
        maximal=h[S]
        if len(maximal)==2:
            selected=maximal
            quotient=tree((0,1))
        else:
            cuts=[(maximal,None)]
            for i,part in enumerate(maximal):
                pair=h[part]
                if level==2 and len(pair)==2:
                    cuts.append((maximal[:i]+maximal[i+1:]+pair,(len(maximal)-1,len(maximal))))
            for selected,anchors in cuts:
                index={x:i for i,v in enumerate(selected) for x in v}
                quotient=root_module(frozenset(index.values()),project(rows,index),anchors,stats,level)
                if quotient is not None:
                    break
            else:
                return None
        children={}
        for i,part in enumerate(selected):
            children[i]=visit(part,inside(rows,part))
            if children[i] is None:
                return None
        return substitute(quotient,children)
    graph=visit(full,sorted(obs))
    if graph is not None:
        graph.labels={names[x]:v for x,v in graph.labels.items()}
    return graph,stats
