"""Reproducible exact checks of small structural certificates and minimality.

Run: python checks/verify.py
Full no-dedup network enumeration: python checks/verify.py --full 0 105
The --full enumeration may take significantly longer; split into 0:35/35:70/70:105.
"""
import os,sys,json,itertools,argparse
from pathlib import Path
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parent))
from network_model import N0,rset,trees,tree_graph,add_retic,iso,is_level1

X=range(5)
TRIPLES=sorted((a,b,c) for a in X for b in range(a+1,5) for c in X if c not in (a,b))
INDEX={t:i for i,t in enumerate(TRIPLES)}
bit=lambda T:sum(1<<INDEX[t] for t in T)
TARGET=N0()
S={(0,1,2),(0,2,4),(0,4,3),(2,4,0),(3,4,2)}
CORE=S-{(0,1,2)}

def gall_rset(a,b,c,h):
    # Long arm leaves a then b, short arm c, reticulation child h.
    norm=lambda x,y,z:(min(x,y),max(x,y),z)
    return {norm(a,b,c),norm(a,b,h),norm(b,h,a),norm(a,h,c),
            norm(c,h,a),norm(b,h,c),norm(c,h,b)}

def core_network():
    G=TARGET.copy()
    G.remove_node(1); G.remove_node(10)
    G.add_edge(6,0)
    return G

def attach_networks():
    G=core_network()
    R=[]
    for edge in sorted(G.edges):
        H=G.copy();H.remove_edge(*edge)
        H.add_node(1,kind='leaf',label=1)
        H.add_node(10,kind='tree')
        H.add_edges_from([(edge[0],10),(10,edge[1]),(10,1)])
        R.append((edge,H))
    H=G.copy()
    root=next(v for v in H if H.nodes[v]['kind']=='root')
    H.nodes[root]['kind']='tree'
    H.add_node(1,kind='leaf',label=1)
    H.add_node(10,kind='root')
    H.add_edges_from([(10,root),(10,1)])
    R.append(('new root',H))
    return R

def load_witnesses():
    data=json.loads((Path(__file__).resolve().parents[1]/'research/five_competitors.json').read_text())
    R=[]
    for key,x in data.items():
        G=nx.DiGraph()
        for node,kind in x['nodes']:
            G.add_node(node,kind=kind,**({'label':node} if kind=='leaf' else {}))
        G.add_edges_from(x['arcs'])
        R.append((int(key),G))
    return R

def verify_basic():
    assert is_level1(TARGET)
    T=rset(TARGET,5)
    assert bit(T)==1058039863 and bit(S)==553650209
    assert S<=T and len(T)==15
    # The cherry parent 10 has exactly three incident cut arcs.
    assert TARGET.in_degree(10)==1 and TARGET.out_degree(10)==2
    for e in [(6,10),(10,0),(10,1)]:
        g=TARGET.to_undirected().copy();g.remove_edge(*e)
        assert not nx.has_path(g,*e)
    # Four core triplets uniquely force one simple four-leaf gall.
    good=[p for p in itertools.permutations((0,2,3,4)) if CORE<=gall_rset(*p)]
    assert good==[(0,2,3,4)],good
    assert len(set.union(*(gall_rset(*p) for p in good)))==7
    # Every possible cherry on the four leaves is excluded by a core triplet.
    for a,b in itertools.combinations((0,2,3,4),2):
        assert any(a in t and b in t and (t[0],t[1])!=(a,b) for t in CORE)
    # Exactly one of the ten possible attachments has the fifth triplet 01|2.
    attachments=attach_networks()
    vals=[]
    for edge,H in attachments:
        assert is_level1(H)
        R=rset(H,5)
        assert CORE<=R
        vals.append((edge,bit(R),(0,1,2) in R))
    assert len(vals)==10
    assert [x[2] for x in vals].count(True)==1
    assert vals[2][0]==(6,0) and vals[2][2]
    assert iso(attachments[2][1],TARGET)
    # Five real competitors force at least five target triplets.
    witnesses=load_witnesses(); om=[]
    for signature,G in witnesses:
        assert is_level1(G)
        assert not iso(G,TARGET)
        assert bit(rset(G,5))==signature
        missing=set(T)-set(rset(G,5))
        assert missing
        om.append(missing)
    for A,B in itertools.combinations(om,2):
        assert A.isdisjoint(B)
    assert len(set.union(*om))==11
    # Five triplets are sufficient within the structural 24+10 case analysis.
    return {'four_leaf_patterns':24,'compatible_patterns':1,
            'five_leaf_attachment_sites':10,'matching_sites':1,
            'explicit_minimality_witnesses':len(witnesses),'witness_missing_sizes':sorted(map(len,om)),
            'target_triplets':len(T),'selected_triplets':len(S)}

def verify_full(begin,end):
    # Any binary L1 network with <=2 retics can be formed by this recursive
    # arc insertion (reverse a reticulation by deletion and suppression).
    # Bound <=2 for n=5 from source g <= n-c-2, c >= g-1.
    target=TARGET
    checked={'trees':0,'one_retic':0,'two_retic':0,'matching_one':0,'matching_two':0}
    for ix,t in enumerate(trees(range(5))):
        if not begin<=ix<end:continue
        G=tree_graph(t,5);checked['trees']+=1
        assert not S<=rset(G,5)
        for e in list(G.edges):
            for f in list(G.edges):
                H=add_retic(G,e,f)
                if H is None:continue
                checked['one_retic']+=1
                if S<=rset(H,5):
                    checked['matching_one']+=1
                    assert iso(H,target)
                for E in list(H.edges):
                    for F in list(H.edges):
                        K=add_retic(H,E,F)
                        if K is None:continue
                        checked['two_retic']+=1
                        if S<=rset(K,5):
                            checked['matching_two']+=1
                            assert iso(K,target)
    return checked

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--full',nargs=2,type=int)
    args=parser.parse_args()
    print(json.dumps(verify_basic(),indent=2))
    if args.full:print(json.dumps(verify_full(*args.full),indent=2))
