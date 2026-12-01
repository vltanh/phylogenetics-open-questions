"""Population, missing-data, and optional empirical checks for the switching estimators."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm, null_space
from scipy.special import gamma

from infer import category_means, neighbor_joining
from infer_covarion import (Clock, base_generator, build_clock, fit, quartet_geometry,
                            quartet_report, readings, joint_fit, tree_metric)
from verify import EDGES, N, path_distances, splits_from_newick

BOUNDS=[(.2,.8),(.3,3.),(.45,1.8)]


def independent(Q, rates, w, times, mode=1.):
    M=Q-np.diag(mode*rates)
    return np.array([w@expm(M*x)@np.ones(len(w)) for x in np.ravel(times)]).reshape(np.shape(times))


def discrete_model(process,shape=None):
    if process=="on-off":
        p,k=.38,1.25
        Q=np.array([[-k*p,k*p],[k*(1-p),-k*(1-p)]])
        w=np.array([1-p,p])
        rates=np.array([0.,1/p])
    else:
        w=np.full(4,.25)
        Q=1.25*(np.broadcast_to(w,(4,4))-np.eye(4))
        rates=category_means(shape,4)
    return Q,rates,w


def population():
    d=path_distances()
    for model,family in (("on-off","constant"),("on-off","discrete-gamma"),
                         ("reset","discrete-gamma")):
        Q,r,w=discrete_model(model,.83)
        site=category_means(.83,4) if model=="on-off" and family=="discrete-gamma" else [1.]
        expected=sum(independent(Q,r*x,w,d) for x in site)/len(site)
        np.fill_diagonal(expected,1.)
        pars=[.38,1.25] if model=="on-off" else [1.25]
        if family!="constant":
            pars.append(.83)
        clock,fitpars,loss=fit(expected,family,4,32,BOUNDS,3,7,model)
        assert np.max(np.abs(fitpars-pars))<3e-6 and loss<1e-17, (model,fitpars,loss)
        assert np.max(np.abs(clock.inverse(expected)-d))<1e-7
        # Independent quartet contraction via the actual killed and unkilled semigroups.
        q=(0,1,4,6)
        L,t=quartet_geometry(d,q)
        actual=0.
        for x in site:
            v=np.array([expm((Q-np.diag(x*r))*s)@np.ones(len(w)) for s in L])
            actual+=(w*v[0]*v[1])@expm(Q*t)@(v[2]*v[3])/len(site)
        assert abs(clock.quartets([L],[t])[0]-actual)<2e-8
        assert clock.quartets([L],[t+.2])[0]<actual
        print(model,family,"population",np.round(fitpars,7),"loss",f"{loss:.2g}")
    Q,r,w=discrete_model("on-off")
    shape=.83
    clock=build_clock([.38,1.25,shape],"gamma",4,64)
    for x in (.2,1.,2.):
        density=lambda z: z**(shape-1)*np.exp(-z)/gamma(shape)
        value=quad(lambda z: independent(Q,r*z/shape,w,x).item()*density(z),
                   0.,np.inf,epsabs=3e-11)[0]
        assert abs(clock.similarity(x)-value)<1e-9


def spectral_inverse():
    # Three reversible hidden phases, with only the last phase active.
    S=np.array([[-.41,.41,0],[.33,-.62,.29],[0,.71,-.71]])
    w=np.array([1.,.41/.33,.41*.29/(.33*.71)])
    w/=w.sum()
    u=np.sqrt(w)
    A=-(u[:,None]*S)/u
    sig=np.linalg.eigvalsh(A)
    tau=np.linalg.eigvalsh(A[:-1,:-1])
    def jacobi(poly,minor):
        # Remove the last row/column by Euclidean polynomial division.
        previous=np.poly1d(poly)
        current=np.poly1d(minor)
        diags=[]; off=[]
        while current.order:
            quotient,rem=np.polydiv(previous,current)
            diags.append(-quotient[0])
            sq=-rem[rem.order]
            off.append(-np.sqrt(sq))
            previous,current=current,np.poly1d(-rem/sq)
        diags.append(-previous[0])
        return np.diag(diags[::-1])+np.diag(off[::-1],1)+np.diag(off[::-1],-1)
    assert np.allclose(jacobi(np.poly(sig),np.poly(tau)),A)
    rates=np.array([.28,1.48]); weights=np.array([.4,.6])
    blocks=[]; masses=[]
    for x,weight in zip(rates,weights):
        H=A.copy();H[-1,-1]+=x/w[-1]
        eig,V=np.linalg.eigh(H)
        assert np.all(eig[:-1]<tau) and np.all(sig<eig)
        decoded=w[-1]*np.polyval(np.poly(sig),eig)/np.polyval(np.poly(tau),eig)
        assert np.allclose(decoded,x)
        blocks.append(eig); masses.append(weight*(u@V)**2)
    e1,e2=np.array(blocks)
    minor=(np.poly(e1)-np.poly(e2))[1:]/(sum(e2)-sum(e1))
    char=np.poly(e1)+np.r_[0,-np.poly(e1)[-1]/minor[-1]*minor]
    assert np.allclose(jacobi(char,minor),A)
    assert np.allclose(np.sum(masses,axis=1),weights)
    # Unrestricted four-category reset profile identified by two normalized modes.
    freq=np.array([.12,.23,.30,.35])
    speeds=np.array([.05,.46,1.16,2.5]); speeds/=freq@speeds
    k=1.7;g=2.4
    def spectral(mode):
        v=np.sqrt(freq)
        eig,U=np.linalg.eigh(k*(np.eye(4)-np.outer(v,v))+mode*np.diag(speeds))
        return eig/mode,(v@U)**2
    l,w1=spectral(1.);l2,w2=spectral(g)
    var=w1@l**2-1
    khat=g*(w1@l**3-w2@l2**3)/((g-1)*var)
    assert np.isclose(k,khat)
    for z in (.1,1.,4.):
        G=(1/(z+l))@w1
        assert np.isclose(G/(1+khat*G),freq@(1/(z+k+speeds)))
    frac=.63
    def moments(g):
        y,s=spectral(g)
        return [frac*(s@y**j)+(1-frac)*(freq@speeds**j) for j in range(2,5)]
    m2,t3,t4=moments(1.)
    _,u3,u4=moments(g)
    U=(t3-u3)/((1-1/g)*var)
    raw3=t3-U*var
    W=(t4-u4-2*U*(1-1/g)*(raw3-m2))/((1-1/g**2)*var)
    assert np.allclose([W/U,U**2/W],[k,frac])
    print("recovered three-phase chain, arbitrary finite reset law, and mixed switching fraction")


def mixed_population():
    ds=path_distances()
    Q,r,w=discrete_model("reset",.83)
    fraction=.61
    moving=independent(Q,r,w,ds)
    stable=np.exp(-ds[...,None]*r)@w
    observed=fraction*moving+(1-fraction)*stable
    np.fill_diagonal(observed,1.)
    cl,pars,loss=fit(observed,"discrete-gamma",4,32,BOUNDS+[(.35,.9)],3,7,"reset")
    assert np.allclose(pars,[1.25,.83,fraction],rtol=5e-5) and loss<1e-18, (pars,loss)
    branch=quartet_geometry(ds,(0,1,4,6))
    v=np.array([expm((Q-np.diag(r))*x)@np.ones(len(w)) for x in branch[0]])
    expected=fraction*((w*v[0]*v[1])@expm(Q*branch[1])@(v[2]*v[3]))
    expected+=(1-fraction)*(w@np.exp(-sum(branch[0])*r))
    assert np.isclose(cl.quartets([branch[0]],[branch[1]])[0],expected)
    print("mixed reset population",np.round(pars,7),"loss",loss)


def triple_and_unique_bridge():
    from scipy.optimize import brentq
    L=np.array([.27,.68,1.2])
    for process in ("on-off","reset"):
        Q,r,w=discrete_model(process,.83)
        cl=build_clock([.38,1.25] if process=="on-off" else [1.25,.83],
                       "constant" if process=="on-off" else "discrete-gamma",4,32,process)
        for pi in (np.full(4,.25),np.array([.13,.17,.31,.39]),np.array([.26,.74])):
            k=len(pi)
            generator=np.kron(Q,np.eye(k))+np.kron(np.diag(r),np.broadcast_to(pi,(k,k))-np.eye(k))
            score=np.arange(k)==0
            f=np.tile(score-pi[0],len(w))
            arms=np.stack([expm(x*generator)@f for x in L])
            actual=np.kron(w,pi)@arms.prod(axis=0)
            skew=pi[0]*(1-pi[0])*(1-2*pi[0])
            assert np.isclose(actual,skew*cl.triples([L])[0])
            assert actual/skew>cl.similarity(L.sum())+1e-7
        limbs=[.27,.68,.48,1.2]
        target=cl.similarity(sum(limbs))
        gap=lambda b:cl.quartets([limbs],[b])[0]-target
        assert gap(0)>0 and gap(120)<0
        root=brentq(gap,0,120)
        print(process,"three-tip gap",round(float(cl.triples([L])[0]-cl.similarity(sum(L))),7),
              "unique quartet bridge",round(root,7))


def generator_test():
    d=path_distances()
    pi=np.array([.21,.16,.36,.27]);u=np.sqrt(pi)
    exchange=np.array([[0,1,.7,2],[1,0,1.4,.3],[.7,1.4,0,.4],[2,.3,.4,0]])
    Q=exchange*pi
    np.fill_diagonal(Q,-Q.sum(axis=1))
    Q/= -pi@np.diag(Q)
    l,U=np.linalg.eigh(-u[:,None]*Q/u)
    basis=null_space(u[None,:])
    clock=Clock(.38,1.25,[1.],[1.]); true_dist=d*l[1]
    matrices=[]; pairs=list(combinations(range(N),2))
    for i,j in pairs:
        eig=[clock.similarity(true_dist[i,j],g/l[1]) for g in l[1:]]
        matrices.append(basis.T@(U[:,1:]*eig)@U[:,1:].T@basis)
    vals=np.linalg.eigvalsh(matrices)
    t=abs(vals[:,-1]-.65).argmin()
    i,j=pairs[t]
    info={"reference":(0.,i,j,matrices[t]),"basis":basis,"pi":pi,"spectra":vals}
    fitted,scale,_,_,diag=base_generator(clock,true_dist,info,np.full((N,N),10**10))
    assert np.allclose(fitted,Q) and np.isclose(scale,1/l[1])
    assert diag["switching_rmse"]<1e-10 and diag["matched_static_rmse"]>1e-6
    print("GTR additional-mode errors",diag)


def simulate(n,seed,process,fraction=1.):
    rng=np.random.default_rng(seed)
    Q,r,w=discrete_model(process,.83)
    nclass=len(w)
    generator=np.kron(Q,np.eye(2))+np.kron(np.diag(r),np.array([[-.5,.5],[.5,-.5]]))
    states={7:rng.choice(2*nclass,n,p=np.repeat(w/2,2))}
    frozen=rng.random(n)>fraction if fraction<1 else None
    for u,v,length in EDGES:
        transition=expm(length*generator)
        draw=rng.random(n)
        rows=transition.cumsum(axis=1)[states[u]]
        if frozen is not None:
            static=expm(length*np.kron(np.diag(r),np.array([[-.5,.5],[.5,-.5]])))
            rows[frozen]=static.cumsum(axis=1)[states[u][frozen]]
        states[v]=(draw[:,None]>rows[:,:-1]).sum(axis=1)
    data=np.stack([states[i]%2 for i in range(N)])
    data[rng.random(data.shape)<.14]=-1
    return data


def simulate_check(reps):
    truth=splits_from_newick(neighbor_joining(path_distances(),list(map(str,range(N))))[0])
    for process,fam,fraction in (("on-off","constant",1.),("reset","discrete-gamma",1.),
                                 ("reset","discrete-gamma",.61)):
        correct=prefer=bound=joint_bound=0; pars_all=[]; joint_pars=[]
        for seed in range(reps):
            data=simulate(50000,23110+seed,process,fraction)
            sim,counts,info,clips=readings(data,"01","sign","1")
            limits=BOUNDS+([(.35,.9)] if fraction<1 else [])
            cl,pars,_=fit(sim,fam,4,32,limits,3,N,process)
            d=cl.inverse(sim)
            newick,_,nodes=neighbor_joining(d,list(map(str,range(N))),True)
            rep=quartet_report(cl,info["signs"],tree_metric(nodes,N),N)
            correct+=splits_from_newick(newick)==truth
            prefer+=rep["switching_rmse"] < rep["matched_static_rmse"]
            search=limits[:2] if process=="on-off" else limits[1:]
            bound+=any(np.isclose(p,b,rtol=1e-4).any() for p,b in zip(pars,search))
            pars_all.append(pars)
            options=argparse.Namespace(anchors=N,active_rates=fam,categories=4,nodes=32,process=process)
            _,jp,_=joint_fit(sim,counts,info["signs"],cl,pars,search,options)
            joint_pars.append(jp)
            joint_bound+=any(np.isclose(p,b,rtol=1e-4).any() for p,b in zip(jp,search))
        print("simulated",process,"switching fraction",fraction,"nrep",reps,"all splits",correct,"smaller dynamic residual",prefer,
              "boundary",bound,"median parameters",np.round(np.median(pars_all,axis=0),4),
              "joint median",np.round(np.median(joint_pars,axis=0),4),"joint boundary",joint_bound,flush=True)


def no_complete_column():
    data=simulate(8192,63103,"on-off")
    for i in range(N):
        data[i,i::N]=-1
    assert not np.any(np.all(data>=0,axis=0))
    sim,counts,info,_=readings(data,"01","sign","1")
    assert np.all(np.isfinite(sim)) and counts.min()>0
    c=Clock(.38,1.25,[1.],[1.])
    report=quartet_report(c,info["signs"],path_distances(),N)
    assert report["quartets"]==35 and report["minimum_joint_sites"]>0


def read_mtprim9(path):
    lines=iter(Path(path).read_text().splitlines())
    n,m=map(int,next(lines).split())
    records=[]
    for _ in range(n):
        label=next(x.strip() for x in lines if x.strip())
        seq=""
        while len(seq)<m:
            line=next(lines)
            seq+="".join(re.findall(r"[A-Za-z?.-]",line)).upper()
        assert len(seq)==m
        if records:
            seq="".join(records[0][1][i] if c=="." else c for i,c in enumerate(seq))
        records.append((label,seq))
    return "".join(f">{name}\n{seq}\n" for name,seq in records)


def empirical(path):
    with tempfile.TemporaryDirectory() as temp:
        f=Path(temp)/"primate.fa"
        f.write_text(read_mtprim9(path))
        for model in ("on-off","reset"):
            for channel in ("sign","gtr","f81","hky85","t92","tn93"):
                cmd=[sys.executable,str(Path(__file__).with_name("infer_covarion.py")),str(f),
                     "--process",model,"--model",channel,"--anchors","9"]
                record=json.loads(subprocess.check_output(cmd))
                print("primate",model,channel,json.dumps(record),flush=True)
                if channel=="sign":
                    joint=json.loads(subprocess.check_output(cmd+["--joint"]))
                    wide=json.loads(subprocess.check_output(cmd+["--on-bounds",".05",".97",
                                    "--switch-bounds",".04","15","--shape-bounds",".2","15"]))
                    print("primate joint",model,joint["parameters_at_bound"],
                          joint.get("on_fraction",joint.get("active_shape")),joint["joint_anchor_rmse"])
                    print("primate wider pair",model,wide["parameters_at_bound"],
                          wide.get("reset_rate",wide.get("off_to_on")),wide["pair_fit_loss"])



if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replicates",type=int,default=0)
    parser.add_argument("--mtprim9",help="optional path to the PAML mtprim9.nuc example")
    args=parser.parse_args()
    population()
    spectral_inverse()
    generator_test()
    mixed_population()
    no_complete_column()
    triple_and_unique_bridge()
    if args.replicates:
        simulate_check(args.replicates)
    if args.mtprim9:
        empirical(args.mtprim9)
    print("Switching checks passed.")
