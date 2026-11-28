"""Infer a stationary DNA GTR tree with a fixed continuous or discretized gamma model."""
import argparse
from itertools import combinations, combinations_with_replacement
from math import comb
import json

import numpy as np
from scipy.linalg import null_space
from scipy.optimize import brentq, minimize_scalar
from scipy.special import gammaincinv

from infer import (category_means, inverse_similarity, neighbor_joining, normalized_generator,
                   pair_modes, read_fasta, similarities)
from nucleotide import NAMED, contrast_basis, named_channels, named_generator


def inverse(values, shape, count, method, invariant):
    rates = None
    if count:
        if method == "mean":
            rates = category_means(shape, count)
        else:
            rates = gammaincinv(shape, (np.arange(count)+.5)/count)
            rates = rates/rates.mean()
            if np.any(np.diff(rates)<=0) or rates[0]<=0:
                raise ValueError("median categories exceed available precision")
    return inverse_similarity(values, shape, invariant, rates)


def ordered_root(rows, bounds, count, method, invariant):
    """Each row contains three shorter similarities and one longer similarity."""
    obs = np.asarray(rows, dtype=float)
    good = (np.isfinite(obs).all(axis=1) & (obs[:,3]>invariant) &
            (obs[:,:3]>=obs[:,3,None]).all(axis=1) &
            (obs[:,:3]>obs[:,3,None]).any(axis=1) & (obs[:,:3]<1).all(axis=1))
    clean = obs[good]
    if not len(clean):
        raise ValueError("no tripod has the ordering and positive moments required for the shape equation")
    def residual(a):
        t = inverse(clean, a, count, method, invariant)
        return float(np.median(t[:,:3].sum(axis=1)/t[:,3]-2.))
    lo, hi = bounds
    if residual(lo)>0 or residual(hi)<0:
        raise ValueError("the empirical monotone equation has no root in the requested shape interval")
    return brentq(residual, lo, hi), int(len(clean))


def spectral_data(data, pi, anchors):
    basis = null_space(np.sqrt(pi)[None,:])
    whiten = np.sqrt(np.outer(pi,pi))
    matrices = np.array([pair_modes(data,i,j,basis,whiten)
                         for i,j in combinations(range(anchors),2)])
    eig, vec = np.linalg.eigh(matrices.mean(axis=0))
    return matrices, eig, (basis@vec)/np.sqrt(pi)[:,None]


def choose_skew(pi, model, eigen, modes, sites):
    if model == "f81":
        candidates = np.eye(4)-pi[None,:]
    elif model in NAMED:
        candidates = contrast_basis(pi,model,"ACGT")/np.sqrt(pi)[:,None]
    else:
        # Rotations inside a repeated eigenspace can reveal skew even when a
        # particular orthonormal basis has zero individual third moments.
        candidates = []
        groups = np.split(np.arange(3),np.flatnonzero(np.diff(eigen)>sites**(-.25))+1)
        for group in groups:
            for size in range(1,len(group)+1):
                for idx in combinations(group,size):
                    candidates.append(modes[:,idx].sum(axis=1))
                    if size==2:
                        candidates.append(modes[:,idx[0]]-modes[:,idx[1]])
        candidates = np.column_stack(candidates)
    candidates = candidates / np.sqrt(pi@(candidates**2))
    skew = pi @ candidates**3
    i = np.argmax(abs(skew))
    if abs(skew[i]) <= sites**(-.25):
        raise ValueError("estimated contrast skew is weak; pair spectra can be fitted with --design pairs")
    return candidates[:,i], float(skew[i])


def single_mode_rows(data, f, skew, anchors):
    x = f[data[:anchors]]
    pairs = x@x.T/x.shape[1]
    return [[pairs[a,b], pairs[a,c], pairs[b,c], np.mean(x[a]*x[b]*x[c])/skew]
            for a,b,c in combinations(range(anchors),3)]


def mixed_observation(data, pi, basis, invariant):
    """Use ordered pair and mixed triplet exposures on a general three-taxon tree."""
    pairs=list(combinations(range(3),2))
    x=basis[data[:3]]
    pair_channels=np.array([np.mean(x[i]*x[j],axis=0) for i,j in pairs])
    short=int(np.argmax(pair_channels.sum(axis=1)))
    a,b=pairs[short]
    outgroup=3-a-b
    def pair_id(i,j):
        return pairs.index(tuple(sorted((i,j))))
    if pair_channels[pair_id(a,outgroup)].sum()>pair_channels[pair_id(b,outgroup)].sum():
        a,b=b,a
    short_modes=pair_channels[short]
    long_a=pair_channels[pair_id(a,outgroup)]
    long_b=pair_channels[pair_id(b,outgroup)]
    options=[]
    tolerance=data.shape[1]**(-.35)
    for idx in combinations_with_replacement(range(3),3):
        h,j,k=idx  # The basis is ordered from fastest to slowest.
        coef=pi @ np.prod(basis[:,idx],axis=1)
        if abs(coef)<=data.shape[1]**(-.25):
            continue
        m1=np.mean(x[outgroup,:,h]*x[a,:,j]*x[b,:,k])/coef
        m2=np.mean(x[outgroup,:,h]*x[a,:,k]*x[b,:,j])/coef
        values=np.array([short_modes[j],short_modes[k],short_modes[h],long_a[h],long_b[h],m1,m2])
        if values.min()<=invariant or values.max()>=1:
            continue
        u,v,w,y1,y2,m1,m2=values
        if max(w-min(u,v),max(y1,y2)-w,m1-y1,m2-y2)>tolerance:
            continue
        # Include limiting equalities within a tolerance vanishing with site count.
        y1,y2=min(y1,w),min(y2,w)
        m1,m2=min(m1,y1),min(m2,y2)
        row=np.array([max(u,w),max(v,w),w,y1,y2,m1,m2])
        if max(row[:2])>w or y1>m1 or y2>m2:
            options.append((abs(coef),row,idx,float(np.max(abs(row-values)))))
    if not options:
        return None
    _,row,idx,adjustment=max(options,key=lambda item:item[0])
    return row, [a,b], list(idx), adjustment


def mixed_root(data, pi, basis, bounds, count, method, invariant):
    rows, details = [], []
    for triple in combinations(range(len(data)),3):
        obs=mixed_observation(data[list(triple)],pi,basis,invariant)
        if obs is None:
            continue
        row,short,idx,adjustment=obs
        rows.append(row)
        details.append({"taxa":list(triple),"closest_pair":[triple[i] for i in short],
                        "mode_indices":idx,"maximum_order_adjustment":adjustment})
    if not rows:
        raise ValueError("no resolved mixed moment satisfies the exposure ordering; try --design pairs")
    def residual(shape):
        u,v,w,y1,y2,m1,m2=inverse(rows,shape,count,method,invariant).T
        return float(np.median((u+v)/w-1-(m1/w)*(1-y1/m1)-(m2/w)*(1-y2/m2)))
    lo,hi=bounds
    if residual(lo)>0 or residual(hi)<0:
        raise ValueError("the empirical mixed-tripod equation has no root in the requested interval")
    return brentq(residual,lo,hi), details


def pairs_shape(matrices, bounds, count, method, invariant, sites):
    eigen = np.linalg.eigvalsh(matrices)
    eps = .5/(sites+1)
    values = np.clip(eigen,invariant+eps*(1-invariant),1-eps*(1-invariant))
    if np.ptp(values[:,-1])<1e-10 or np.max(np.ptp(values,axis=1))<1e-10:
        raise ValueError("the pair design needs unequal distances and distinct decay modes")
    def objective(log_a):
        corrected = np.log(inverse(values,np.exp(log_a),count,method,invariant))
        ratios = corrected[:,:-1]-corrected[:,[-1]]
        return float(np.mean((ratios-ratios.mean(axis=0))**2))
    grid = np.linspace(*np.log(bounds),65)
    scores = [objective(g) for g in grid]
    candidates = [(scores[0],grid[0]),(scores[-1],grid[-1])]
    for j in range(1,len(grid)-1):
        if scores[j]<=min(scores[j-1],scores[j+1]):
            fit = minimize_scalar(objective,bounds=(grid[j-1],grid[j+1]),method="bounded",
                                  options={"xatol":1e-12})
            candidates.append((fit.fun,fit.x))
    loss, loc = min(candidates)
    return float(np.exp(loc)), float(loss), int((values!=eigen).sum())


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fasta")
    parser.add_argument("--categories",type=int,default=4,help="fixed count, or 0 for continuous gamma")
    parser.add_argument("--discretization",choices=["mean","median"],default="mean")
    parser.add_argument("--design",choices=["mixed","skew","pairs"],default="mixed")
    parser.add_argument("--model",choices=["gtr","f81",*NAMED],default="gtr")
    parser.add_argument("--known-invariant",type=float,default=0.)
    parser.add_argument("--shape-bounds",type=float,nargs=2,default=[.1,20])
    parser.add_argument("--anchors",type=int,default=3,help="first taxa for calibration")
    args=parser.parse_args()
    try:
        p, count, method=args.known_invariant,args.categories,args.discretization
        if not 0<=p<1 or count<0 or count==1 or not 0<args.shape_bounds[0]<args.shape_bounds[1]:
            raise ValueError("invalid gamma specification or search interval")
        if count==0 and method!="mean":
            raise ValueError("continuous gamma has no discretization")
        names,data=read_fasta(args.fasta,"ACGT",minimum_taxa=3)
        if not 3<=args.anchors<=len(names):
            raise ValueError("specify between three and the available number of anchor taxa")
        sim,pi,clips=similarities(data,4,args.model)
        matrices,eigen,modes=spectral_data(data,pi,args.anchors)
        info={}
        if args.design=="pairs":
            shape,loss,clipped=pairs_shape(matrices,args.shape_bounds,count,method,p,data.shape[1])
            info.update(pair_log_ratio_loss=loss,clipped_calibration_modes=clipped,
                        shape_at_bound=bool(np.isclose(shape,args.shape_bounds).any()))
        elif args.design=="mixed":
            shape,details=mixed_root(data[:args.anchors],pi,modes,args.shape_bounds,count,method,p)
            info.update(usable_tripods=len(details),examined_tripods=comb(args.anchors,3),
                        maximum_order_adjustment=max(d["maximum_order_adjustment"] for d in details))
            if len(details)==1:
                info.update(closest_pair=[names[i] for i in details[0]["closest_pair"]],
                            mode_indices=details[0]["mode_indices"])
        else:
            f,skew=choose_skew(pi,args.model,eigen,modes,data.shape[1])
            rows=single_mode_rows(data,f,skew,args.anchors)
            info.update(contrast=dict(zip("ACGT",f)),stationary_third_moment=skew)
            shape,used=ordered_root(rows,args.shape_bounds,count,method,p)
            info.update(usable_tripods=used,examined_tripods=len(rows))
        invert=lambda s: inverse(s,shape,count,method,p)
        eps=.5/(data.shape[1]+1)
        safe=np.clip(sim,p+eps*(1-p),1-eps*(1-p))
        np.fill_diagonal(safe,1.)
        dist=invert(safe)
        if args.model in NAMED:
            i,j=min(combinations(range(len(sim)),2),key=lambda ij: abs(safe[ij]-.65))
            b=contrast_basis(pi,args.model,"ACGT")
            reduced=pair_modes(data,i,j,b,np.sqrt(np.outer(pi,pi)))
            vals=np.clip(named_channels(reduced,args.model),p+eps*(1-p),1-eps*(1-p))
            q,scale,params=named_generator(invert(vals)/dist[i,j],pi,args.model,"ACGT")
            info["substitution_parameters"]=params
        else:
            q,scale=normalized_generator(data,pi,safe,shape,dist,args.model,invariant=p,inverse_fn=invert)
        tree,truncated=neighbor_joining(dist*scale,names)
        print(json.dumps(dict(model=args.model,gamma_shape=shape,categories=count,
                              discretization=method if count else None,known_invariant=p,
                              design=args.design,anchors=names[:args.anchors],tree=tree,
                              stationary=pi.tolist(),normalized_generator=q.tolist(),
                              complete_sites=data.shape[1],clipped_pairs=clips,
                              extra_invariant_clips=int(np.count_nonzero(np.triu(sim!=safe,1))),
                              truncated_limbs=truncated,**info),indent=2,allow_nan=False))
    except (ValueError,RuntimeError,FloatingPointError) as exc:
        parser.exit(2,f"tripod calibration failed: {exc}\n")


if __name__=="__main__":
    main()
