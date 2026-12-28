"""Check three-taxon gamma reconstruction by independently pruning all 64 patterns."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from scipy.integrate import quad, quad_vec
from scipy.linalg import expm
from scipy.stats import gamma

from gamma_tripod import mixed_root, ordered_root, pairs_shape, spectral_data
from nucleotide import contrast_basis


def patterns(pi,q,arms,shape,count,method,invariant):
    def fixed(rate):
        mats = [expm(q*t*rate) for t in arms]
        return np.einsum("s,sa,sb,sc->abc",pi,*mats)
    law=gamma(shape,scale=1/shape)
    if count:
        if method=="mean":
            ends=law.ppf(np.arange(count+1)/count)
            rates=[count*quad(lambda x: x*law.pdf(x),l,r,epsabs=2e-12)[0]
                   for l,r in zip(ends,ends[1:])]
        else:
            rates=law.ppf((np.arange(count)+.5)/count)
            rates=rates/rates.mean()
        positive=sum(fixed(r/(1-invariant)) for r in rates)/count
    else:
        # Integrate in log-rate coordinates to avoid a density singularity at zero.
        positive=quad_vec(lambda u: fixed(np.exp(u)/(1-invariant))*law.pdf(np.exp(u))*np.exp(u),
                          -60.,5.,epsabs=2e-11)[0]
    return (1-invariant)*positive+invariant*fixed(0.)


def population_modes(tensor,pi):
    pairs=[tensor.sum(axis=k) for k in (2,1,0)]
    root=np.sqrt(pi)
    tables=np.array([j/np.outer(root,root) for j in pairs])
    e,b=np.linalg.eigh(tables.mean(axis=0))
    f=b[:,:-1]/root[:,None]
    return f,pairs,tables,e[:-1]


def common_shape_checks():
    pi=np.array([.31,.19,.27,.23])
    exchange=np.array([[0.,.7,3.,.5],[.7,0.,.4,2.],[3.,.4,0.,1.],[.5,2.,1.,0.]])
    q=exchange*pi
    np.fill_diagonal(q,-q.sum(axis=1))
    worst=0.
    checks=0
    for count,method,p in [(0,"mean",0.),(2,"mean",0.),(4,"mean",0.),
                           (4,"median",0.),(4,"mean",.17),(8,"median",.11)]:
        shape=.83
        tensor=patterns(pi,q,[.18,.63,1.2],shape,count,method,p)
        f,pairs,tables,_=population_modes(tensor,pi)
        m=pi@(f**3)
        index=np.argmax(abs(m))
        contrast=f[:,index]
        obs=[contrast@j@contrast for j in pairs]
        obs.append(np.einsum("abc,a,b,c",tensor,contrast,contrast,contrast)/m[index])
        fitted,_=ordered_root([obs],[.2,4.],count,method,p)
        worst=max(worst,abs(fitted-shape))
        assert abs(fitted-shape)<2e-7
        basis=contrast_basis(pi,"gtr","ACGT")
        pair_fit,loss,_=pairs_shape(basis.T@tables@basis,[.2,4.],count,method,p,10**9)
        assert abs(pair_fit-shape)<1e-6 and loss<1e-14
        checks+=1
    return checks,worst


def balanced_checks():
    pi=np.ones(4)/4
    exchange=np.array([[0.,1,2,4],[1,0,4,2],[2,4,0,1],[4,2,1,0.]])
    q=exchange*pi
    np.fill_diagonal(q,-q.sum(axis=1))
    for shape in [.38,1.4,3.]:
        law=patterns(pi,q,[.65]*3,shape,4,"mean",0.)
        f,pairs,_,s=population_modes(law,pi)
        assert np.max(abs(pi@f**3))<1e-10
        c=pi@f.prod(axis=1)
        assert abs(c)>.99
        z=np.einsum("abc,a,b,c",law,*f.T)/c
        fitted,_=ordered_root([[*s,z]],[.15,7.],4,"mean",0.)
        assert abs(fitted-shape)<1e-8
    # A data-based direction from a repeated eigenspace (JC).
    f=(np.arange(4)==0)-.25
    f=f/np.sqrt(pi@f**2)
    q=np.broadcast_to(pi,(4,4))-np.eye(4)
    law=patterns(pi,q,[.3,.5,.9],.8,4,"mean",0.)
    _,pairs,_,_=population_modes(law,pi)
    obs=[f@j@f for j in pairs]+[np.einsum("abc,a,b,c",law,f,f,f)/(pi@f**3)]
    assert abs(ordered_root([obs],[.1,8.],4,"mean",0.)[0]-.8)<1e-8
    return law


def mixed_checks():
    pi=np.ones(4)/4
    cases=[((1.,2.,4.),(.26,.26,1.1),0.),    # skewless K3P on a clock triple
           ((0.,2.,4.),(.26,.26,1.1),0.),    # equality in the decay triangle
           ((1.,2.,4.),(.4,.43,.91),.13),    # scalene and a known invariant class
           ((1.,4.,1.),(.11,.7,1.3),0.)]     # repeated fastest decay on a scalene tree
    worst=0.
    for (a,b,c),arms,p in cases:
        exchange=np.array([[0,a,b,c],[a,0,c,b],[b,c,0,a],[c,b,a,0]])
        q=exchange*pi
        np.fill_diagonal(q,-q.sum(axis=1))
        law=patterns(pi,q,arms,.83,4,"mean",p)
        # Deterministic rounded pattern frequencies exercise the estimator's data path.
        ids=np.repeat(np.arange(64),np.rint(law.ravel()*250000).astype(int))
        data=np.array(np.unravel_index(ids,(4,4,4)))
        eps_pi=np.bincount(data.ravel(),minlength=4)/data.size
        _,_,basis=spectral_data(data,eps_pi,3)
        shape,_=mixed_root(data,eps_pi,basis,[.15,8.],4,"mean",p)
        worst=max(worst,abs(shape-.83))
    assert worst<.004, worst
    print("Four mixed fits on rounded joint laws, largest shape error",round(worst,6))


def gtr_sampling():
    pi=np.array([.31,.19,.27,.23])
    q=np.array([[0.,.7,3.,.5],[.7,0.,.4,2.],[3.,.4,0.,1.],[.5,2.,1.,0.]])*pi
    np.fill_diagonal(q,-q.sum(axis=1))
    law=patterns(pi,q,[.19,.62,1.15],.83,4,"mean",0.)
    rng=np.random.default_rng(88653)
    states=np.array(np.unravel_index(np.arange(64),(4,4,4)))
    for n in (10000,100000):
        fits=[]
        for _ in range(30):
            counts=rng.multinomial(n,law.ravel())
            data=np.repeat(states,counts,axis=1)
            fitted_pi=np.bincount(data.ravel(),minlength=4)/data.size
            _,_,basis=spectral_data(data,fitted_pi,3)
            try:
                estimate,_=mixed_root(data,fitted_pi,basis,[.1,8.],4,"mean",0.)
            except ValueError:
                continue
            fits.append(estimate)
        print("GTR+G4",n,"sites, bracketed",len(fits),"/30, quartiles",
              np.round(np.quantile(fits,[.25,.5,.75]),3) if fits else None)


def cli_and_noise(law):
    rng=np.random.default_rng(16593)
    pi=np.ones(4)/4
    f=(np.arange(4)==0)-.25
    f=f/np.sqrt(pi@f**2)
    for n in (10000,100000):
        fits=[]
        for _ in range(30):
            freq=rng.multinomial(n,law.ravel()).reshape((4,4,4))/n
            _,pairs,_,_=population_modes(freq,pi)
            z=np.einsum("abc,a,b,c",freq,f,f,f)/(pi@f**3)
            try:
                estimate,_=ordered_root([[*[f@j@f for j in pairs],z]],[.1,8.],4,"mean",0.)
            except ValueError:
                continue
            fits.append(estimate)
        print("JC+G4",n,"sites, bracketed",len(fits),"/30, quartiles",np.round(np.quantile(fits,[.25,.5,.75]),3))
    with tempfile.TemporaryDirectory() as d:
        fpath=Path(d)/"three.fa"
        patterns_idx=np.array(np.unravel_index(np.arange(64),(4,4,4)))
        chars=np.array(list("ACGT"))[np.repeat(patterns_idx,np.rint(law.ravel()*200000).astype(int),axis=1)]
        fpath.write_text("".join(f">leaf{i}\n{''.join(row)}\n" for i,row in enumerate(chars)))
        for model in ("f81","gtr"):
            rec=json.loads(subprocess.check_output([sys.executable,str(Path(__file__).with_name("gamma_tripod.py")),
                                                    str(fpath),"--model",model]))
            assert abs(rec["gamma_shape"]-.8)<.02 and len(rec["normalized_generator"])==4


if __name__=="__main__":
    n,err=common_shape_checks()
    example=balanced_checks()
    mixed_checks()
    cli_and_noise(example)
    gtr_sampling()
    print(f"{n} skew and pair designs plus 4 symmetric cases passed. Largest skew shape error {err:.2g}.")
