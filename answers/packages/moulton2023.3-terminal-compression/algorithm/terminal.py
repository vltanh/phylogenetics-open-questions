"""Compress eligible arcs and transport planar terminal certificates."""
from collections import deque
import argparse
import json


def adjacency(vertices,edges):
    out={v:set() for v in vertices};parents={v:set() for v in vertices}
    for u,v in edges:
        if v in out[u]:
            raise ValueError('duplicate arc')
        out[u].add(v);parents[v].add(u)
    return parents,out


def graph_info(data):
    root=data['root'];leaves=data['leaves'];arcs=list(map(tuple,data['arcs']))
    verts={root,*leaves,*[v for e in arcs for v in e]}
    if any(type(v)!=int or v<0 for v in verts) or len(leaves)!=len(set(leaves)):
        raise ValueError('distinct nonnegative integer vertex IDs and leaf IDs required')
    parents,out=adjacency(verts,arcs)
    if {v for v in verts if not out[v]}!=set(leaves) or {v for v in verts if not parents[v]}!={root}:
        raise ValueError('require one source and label every sink')
    todo=deque([root]);degree={v:len(parents[v]) for v in verts};order=[]
    while todo:
        v=todo.popleft();order.append(v)
        for w in out[v]:
            degree[w]-=1
            if degree[w]==0:todo.append(w)
    if len(order)!=len(verts):
        raise ValueError('input is not acyclic')
    return verts,parents,out,order


def compress(data):
    verts,parents,out,order=graph_info(data)
    arcs=list(map(tuple,data['arcs']))
    follow={u:v for u,v in arcs if len(out[u])==len(parents[v])==1}
    tails=set(follow.values());q={};chains={}
    for head in order:
        if head in tails:continue
        chain=[head]
        while chain[-1] in follow:chain.append(follow[chain[-1]])
        chains[head]=chain
        q.update(dict.fromkeys(chain,head))
    result={'root':q[data['root']],'leaves':[q[v] for v in data['leaves']],
            'arcs':[(q[u],q[v]) for u,v in arcs if q[u]!=q[v]]}
    return result,chains,q,max(verts)+1


def augmented(data,apex):
    return list(map(tuple,data['arcs']))+[(v,apex) for v in dict.fromkeys([data['root'],*data['leaves']])]


def verify_rotation(edges,rotation):
    """Check neighbor darts and Euler genus zero for the connected augmented graph."""
    nbr={}
    for a,b in edges:
        if a == b or b in nbr.get(a, ()):
            return False
        nbr.setdefault(a,set()).add(b);nbr.setdefault(b,set()).add(a)
    if not nbr or set(nbr)!=set(rotation) or any(len(rotation[v])!=len(nbr[v]) or set(rotation[v])!=nbr[v] for v in nbr):
        return False
    root = next(iter(nbr))
    reached = {root}
    pending = [root]
    while pending:
        unseen = nbr[pending.pop()] - reached
        reached.update(unseen)
        pending.extend(unseen)
    if len(reached) != len(nbr):
        return False
    nxt={(v,w):order[(i+1)%len(order)] for v,order in rotation.items() for i,w in enumerate(order)}
    seen=set();faces=0
    for dart in nxt:
        if dart in seen:continue
        faces+=1
        a,b=dart
        while (a,b) not in seen:
            seen.add((a,b))
            a,b=b,nxt[b,a]
    return len(nbr)-len(edges)+faces==2


def after(word,marker):
    i=word.index(marker)
    return word[i+1:]+word[:i]


def contract_rotation(data,rotation):
    comp,chains,q,apex=compress(data)
    if not verify_rotation(augmented(data,apex),rotation):
        raise ValueError('input is not an augmented sphere rotation')
    if comp['root'] in comp['leaves']:
        return {comp['root']:[apex],apex:[comp['root']]}
    q[apex]=apex
    output={apex:[q[w] for w in rotation[apex]]}
    for head,chain in chains.items():
        if len(chain)==1:
            order=rotation[head]
        else:
            order=after(rotation[head],chain[1])+after(rotation[chain[-1]],chain[-2])
        output[head]=[q[w] for w in order]
    return output


def lift_rotation(data,rotation):
    comp,chains,q,apex=compress(data)
    if not verify_rotation(augmented(comp,apex),rotation):
        raise ValueError('input is not a compressed augmented sphere rotation')
    if comp['root'] in comp['leaves']:
        # One directed chain. Every rotation has degree at most two.
        output={v:[] for v in [*q,apex]}
        for a,b in augmented(data,apex):
            output[a].append(b);output[b].append(a)
        return output
    endpoint={}
    q[apex]=apex
    for u,v in augmented(data,apex):
        if q[u]!=q[v]:
            endpoint[q[u],q[v]]=(u,v)
            endpoint[q[v],q[u]]=(v,u)
    lifted={apex:[endpoint[apex,v][1] for v in rotation[apex]]}
    for h,chain in chains.items():
        ports=[endpoint[h,v] for v in rotation[h]]
        if len(chain)==1:
            lifted[h]=[w for _,w in ports]
            continue
        # Rotate at the unique boundary from tail ports to head ports.
        i=next(i for i,(owner,_) in enumerate(ports) if owner==h and ports[i-1][0]!=h)
        ports=ports[i:]+ports[:i]
        headports=[w for owner,w in ports if owner==h]
        tailports=[w for owner,w in ports if owner==chain[-1]]
        if [owner for owner,_ in ports]!=[h]*len(headports)+[chain[-1]]*len(tailports):
            raise ValueError('interleaved incident directions')
        lifted[h]=headports+[chain[1]]
        lifted[chain[-1]]=tailports+[chain[-2]]
        for j in range(1,len(chain)-1):
            lifted[chain[j]]=[chain[j-1],chain[j+1]]
    return lifted


def recognize(data,obstruction=False,drawing=False):
    import networkx as nx
    comp,chains,q,apex=compress(data)
    E=augmented(comp,apex)
    ok,cert=nx.check_planarity(nx.Graph(E),counterexample=obstruction)
    result={'terminal_planar':ok,'compressed':comp,'chains':chains,'apex':apex}
    if not ok:
        if obstruction:result['compressed_obstruction']=list(cert.edges)
        return result
    rotation={v:list(cert.neighbors_cw_order(v)) for v in cert}
    result['compressed_rotation']=rotation
    result['rotation']=lift_rotation(data,rotation)
    if not verify_rotation(augmented(data,apex),result['rotation']):
        raise AssertionError('lifted rotation failed verification')
    result['terminal_order']=result['rotation'][apex]
    if drawing:
        embedding=nx.PlanarEmbedding()
        embedding.set_data(result['rotation'])
        positions=nx.combinatorial_embedding_to_pos(embedding)
        result['drawing']={'reference_positions':positions,'inversion_center':positions[apex]}
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('network')
    parser.add_argument('--obstruction',action='store_true')
    parser.add_argument('--drawing',action='store_true')
    args=parser.parse_args()
    with open(args.network) as f:data=json.load(f)
    print(json.dumps(recognize(data,args.obstruction,args.drawing),indent=2))
