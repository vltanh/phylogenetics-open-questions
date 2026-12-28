"""Validate non-clock calibration from site-pattern probabilities and attainable rivals."""
import itertools
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np
from scipy.linalg import expm
from scipy.optimize import brentq
from scipy.stats import gamma

from gamma_tripod import inverse, mixed_from_law, mixed_residual, ordered_root, quartet_profiles
from verify_gamma_tripod import patterns, population_modes


def certified_tripods():
    cases=[((1.,2.,4.),(1.7,.65,.025),.09),((0.,2.,4.),(1.2,.43,.012),.13),
           ((0.,2.,4.),(2.1,.58,0.),0.)]
    pi=np.ones(4)/4
    max_error=0.
    for (x,y,z),arms,p in cases:
        q=np.array([[0,x,y,z],[x,0,z,y],[y,z,0,x],[z,y,x,0]])/4.
        np.fill_diagonal(q,-q.sum(axis=1))
        law=patterns(pi,q,arms,.83,4,"mean",p)
        basis,_,_,_=population_modes(law,pi)
        decay=-np.diag(basis.T@(pi[:,None]*q)@basis)
        assert np.max(abs(pi@basis**3))<1e-9
        assert (decay[0]-decay[1])*arms[1]>decay[2]*arms[2]+1e-5
        for perm in itertools.permutations(range(3)):
            obs=mixed_from_law(law.transpose(perm),pi,basis,p,2e-12,1e-8)
            assert obs is not None
            def pivot(a):
                return mixed_residual(inverse([obs[0]],a,4,"mean",p))[0]
            grid=np.array([pivot(a) for a in (.31,.55,.83,1.2,2.7)])
            assert np.all(np.diff(grid)>0)
            max_error=max(max_error,abs(brentq(pivot,.2,4.)-.83))
    # An irreducible 5-state reversible generator, with all five frequencies fitted.
    pi=np.array([.12,.24,.17,.19,.28])
    E=np.array([[0,1,3,2,.8],[1,0,.5,2.4,1],[3,.5,0,1.1,2],[2,2.4,1.1,0,.5],[.8,1,2,.5,0]])
    q=E*pi
    np.fill_diagonal(q,-q.sum(axis=1))
    law=patterns(pi,q,[1.7,.65,.025],.83,4,"median",0.)
    basis,_,_,_=population_modes(law,pi)
    obs=mixed_from_law(law,pi,basis,0.,2e-12,1e-8)
    assert obs is not None
    est=brentq(lambda a:mixed_residual(inverse([obs[0]],a,4,"median",0.))[0],.2,4.)
    max_error=max(max_error,abs(est-.83))
    fit=fasta_fit(law,"ABCDE",["--discretization","median"],500000)
    assert abs(fit["gamma_shape"]-.83)<.01 and len(fit["normalized_generator"])==5
    assert max_error<1e-8
    print(f"18 permuted scalene or zero-arm fits and 5-state fit, largest shape error {max_error:.2g}")


def rates_at(shape,count):
    b=gamma.ppf(np.linspace(0,1,count+1),shape)
    return count*np.diff(gamma.cdf(b,shape+1))


def quartet_law(q,pi,edges,shape,count,p):
    a,b,e,c,d=edges
    def conditional(r):
        m=[expm(q*x*r) for x in (a,b,e,c,d)]
        return np.einsum('s,si,sj,st,tk,tl->ijkl',pi,*m,optimize=True)
    return p*conditional(0.)+(1-p)*sum(conditional(r/(1-p)) for r in rates_at(shape,count))/count


def joint_recovery():
    pi=np.array([.28,.32,.12,.28])
    q=np.tile(pi,(4,1))-np.eye(4)
    law=quartet_law(q,pi,(.14,.88,.41,.35,1.31),.72,4,.16)
    modes=np.linalg.qr(np.column_stack([np.sqrt(pi),np.eye(4)[:,:3]]))[0][:,1:]/np.sqrt(pi)[:,None]
    rows=[]
    for omitted in range(4):
        obs=mixed_from_law(law.sum(axis=omitted),pi,modes,0.,1e-12,1e-8)
        assert obs is not None
        rows.append(obs[0])
    vals=[]
    for i,j in itertools.combinations(range(4),2):
        pair=law.sum(axis=tuple(k for k in range(4) if k not in (i,j)))
        vals.append([1-(1-np.trace(pair))/(1-pi@pi)])
    fits=quartet_profiles(rows,vals,[.25,2.5],[0,2,4,8],"mean",None)
    assert fits[0]["categories"]==4 and abs(fits[0]["shape"]-.72)<2e-6 and abs(fits[0]["invariant"]-.16)<2e-6, fits
    print("Four-taxon fit on 256 exact F81 patterns",[(f["categories"],round(f["shape"],5),
           round(f["invariant"],5),f"{f['rms_residual']:.2g}") for f in fits])
    # Changing the fraction and fitting the shape reproduces every three-taxon pattern.
    tri=law.sum(axis=3)
    f=np.arange(4)==2
    f=(f-pi[2])/np.sqrt(pi[2]*(1-pi[2]))
    s=[f@tri.sum(axis=i)@f for i in (2,1,0)]
    v=np.einsum("abc,a,b,c",tri,f,f,f)/(pi@f**3)
    p2=.14
    a2,_=ordered_root([[*s,v]],[.25,2.5],4,"mean",p2)
    xy,xz,yz=inverse(s,a2,4,"mean",p2)
    arms=np.array([xy+xz-yz,xy+yz-xz,xz+yz-xy])/2
    other=patterns(pi,q,arms,a2,4,"mean",p2)
    np.testing.assert_allclose(tri,other,atol=2e-12,rtol=0)
    print("All 64 triplet cells agree with rival shape/fraction",round(a2,6),p2)


def fasta_fit(law,alphabet,args,sites):
    columns=np.array(np.unravel_index(np.arange(law.size),law.shape))
    data=np.repeat(columns,np.rint(sites*law.ravel()).astype(int),axis=1)
    with tempfile.TemporaryDirectory() as temp:
        f=Path(temp)/"patterns.fa"
        symbols=np.frombuffer(alphabet.encode(),dtype="S1")
        f.write_bytes(b"".join(f">tip{i}\n".encode()+symbols[row].tobytes()+b"\n"
                               for i,row in enumerate(data)))
        raw=subprocess.check_output([sys.executable,str(Path(__file__).with_name("gamma_tripod.py")),
                                     str(f),"--alphabet",alphabet,*args])
    return json.loads(raw)


def independent_edges():
    # Edge order is pendant 0, pendant 1, internal, pendant 2, pendant 3.
    triples=[(.44,.06,1.6),(.13,1.2,.23),(.47,.19,.69),(.24,1.,2.3),(.83,.12,.09)]
    worst=0.
    for model,pi in [("tn93",np.full(4,.25)),("hky85",np.array([.32,.18,.21,.29])),
                     ("t92",np.array([.18,.32,.32,.18]))]:
        generators=[]
        for tv,ag,ct in triples:
            exchange=np.full((4,4),tv)
            exchange[0,2]=exchange[2,0]=ag
            exchange[1,3]=exchange[3,1]=ct if model=="tn93" else ag
            q=exchange*pi
            np.fill_diagonal(q,0.)
            np.fill_diagonal(q,-q.sum(axis=1))
            generators.append(q)
        def at(rate):
            mats=[expm(rate*q) for q in generators]
            return np.einsum("s,si,sj,st,tk,tl->ijkl",pi,*mats,optimize=True)
        p=.08
        law=p*at(0.)+(1-p)*sum(at(r/(1-p)) for r in rates_at(.83,4))/4
        fit=fasta_fit(law,"ACGT",["--model",model,"--branch-specific","--known-invariant",str(p)],650000)
        assert abs(fit["gamma_shape"]-.83)<.008
        assert len(fit["edges"])==5
        for edge in fit["edges"]:
            side=[int(x[3:]) for x in edge["split_side"]]
            if len(side)==3:
                side=list(set(range(4))-set(side))
            if len(side)==2:
                assert set(side) in ({0,1},{2,3})
                idx=2
            else:
                idx=[0,1,3,4][side[0]]
            error=np.max(abs(np.array(edge["integrated_generator"])-generators[idx]))
            worst=max(worst,error)
    assert worst<.009
    print(f"15 branch-specific edge matrices from three four-taxon FASTAs, maximum entry error {worst:.3g}")


def binary_design():
    pi=np.ones(2)/2
    q=np.array([[-.5,.5],[.5,-.5]])
    law=quartet_law(q,pi,(.18,.74,.41,.32,1.09),.83,4,.11)
    result=fasta_fit(law,"01",["--design","binary","--known-invariant",".11"],500000)
    assert abs(result["gamma_shape"]-.83)<.002
    print("Four-sign FASTA shape",round(result["gamma_shape"],6))


if __name__=="__main__":
    certified_tripods()
    joint_recovery()
    binary_design()
    independent_edges()
