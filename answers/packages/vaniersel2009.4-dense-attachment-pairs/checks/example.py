"""Read the three-column LEVEL2 format, construct a graph and check its display profile."""
import argparse,json
from pathlib import Path
from time import monotonic
from graph import blocks,full_display
from reconstruct import reconstruct


def run(path):
    data=[tuple(s.split()) for s in Path(path).read_text().splitlines() if s.strip()]
    taxa=sorted({x for t in data for x in t})
    start=monotonic()
    graph,stats=reconstruct(taxa,data)
    elapsed=monotonic()-start
    record=dict(input=Path(path).name,taxa=len(taxa),triplets=len(data),witness=graph is not None,
                seconds=round(elapsed,6),scaffolds=stats['rank_one_scaffolds'],
                parent_pairs=stats['parent_pairs_scored'])
    if graph is not None:
        assert {(min(a,b),max(a,b),c) for a,b,c in data} <= full_display(graph)
        parents,_=graph.maps()
        record.update(reticulations=sum(len(p)==2 for p in parents.values()),
                      level=max((sum(len(parents[v])==2 for v in group) for group in blocks(graph)),default=0))
        record['minimum_level']=next(k for k in range(3) if reconstruct(taxa,data,k)[0] is not None)
    return record,graph


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs',nargs='+')
    parser.add_argument('--graphs',action='store_true',help='also print each constructed labelled arc list')
    arg=parser.parse_args()
    for path in arg.inputs:
        record,g=run(path)
        if arg.graphs and g is not None:
            record.update(root=g.root,leaf_vertices=g.labels,edges=g.edges)
        print(json.dumps(record))
