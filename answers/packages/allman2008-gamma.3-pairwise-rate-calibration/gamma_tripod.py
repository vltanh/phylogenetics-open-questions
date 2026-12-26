"""Infer a stationary reversible tree with continuous or discretized gamma site rates."""
import argparse
from itertools import combinations, combinations_with_replacement
from math import comb
import json

import numpy as np
from scipy.linalg import null_space
from scipy.optimize import brentq, least_squares, minimize_scalar
from scipy.special import gammaincinv

from infer import (category_means, edge_components, inverse_similarity, neighbor_joining, normalized_generator,
                   pair_modes, read_fasta, similarities)
from nucleotide import NAMED, contrast_basis, frequencies, integrated_named_generator, named_channels, named_generator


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


def choose_skew(pi, model, eigen, modes, sites, alphabet="ACGT"):
    if model == "f81":
        candidates = np.eye(len(pi))-pi[None,:]
    elif model in NAMED:
        candidates = contrast_basis(pi,model,alphabet)/np.sqrt(pi)[:,None]
    else:
        # Rotations inside a repeated eigenspace can reveal skew even when a
        # particular orthonormal basis has zero individual third moments.
        candidates = []
        groups = np.split(np.arange(modes.shape[1]),np.flatnonzero(np.diff(eigen)>sites**(-.25))+1)
        for group in groups:
            for size in range(1,min(3,len(group))+1):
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


def mixed_from_law(law, pi, basis, invariant, tolerance=0., coefficient_floor=0.):
    """Choose a triangle of modes and the universal two mixed moments."""
    pairs=list(combinations(range(3),2))
    joint=[law.sum(axis=i) for i in (2,1,0)]
    pair_channels=np.array([np.diag(basis.T@table@basis) for table in joint])
    short=int(np.argmax(pair_channels.sum(axis=1)))
    B,C=pairs[short]
    A=3-B-C
    def pair_id(i,j):
        return pairs.index(tuple(sorted((i,j))))
    if pair_channels[pair_id(A,B)].sum()>pair_channels[pair_id(A,C)].sum():
        B,C=C,B
    moments=np.einsum("abc,ai,bj,ck->ijk",law.transpose(A,B,C),basis,basis,basis,optimize=True)
    coefficients=np.einsum("s,si,sj,sk->ijk",pi,basis,basis,basis,optimize=True)
    options=[]
    for h,j,k in combinations_with_replacement(range(basis.shape[1]),3):
        coef=coefficients[h,j,k]
        if abs(coef)<=coefficient_floor:
            continue
        z=pair_channels[short,j]
        y1=pair_channels[pair_id(A,C),h]
        y2=pair_channels[pair_id(A,B),k]
        m1=moments[h,k,j]/coef
        m2=moments[k,j,h]/coef
        raw=np.array([z,y1,y2,m1,m2])
        if raw.min()<=invariant or raw.max()>=1:
            continue
        if max(m1-min(z,y1),m2-min(z,y2))>tolerance:
            continue
        m1,m2=min(m1,z,y1),min(m2,z,y2)
        if m1<y1 or m2<y2:
            row=np.array([z,y1,y2,m1,m2])
            options.append((abs(coef),row,(h,j,k),float(np.max(abs(row-raw)))))
    if not options:
        return None
    _,row,idx,adjustment=max(options,key=lambda item:item[0])
    return row,[B,C],list(idx),adjustment


def mixed_observation(data, pi, basis, invariant):
    n=data.shape[1]
    states=len(pi)
    index=(data[0]*states+data[1])*states+data[2]
    law=np.bincount(index,minlength=states**3).reshape((states,)*3)/n
    return mixed_from_law(law,pi,basis,invariant,n**(-.35),n**(-.25))


def mixed_residual(exposures):
    z,y1,y2,m1,m2=np.asarray(exposures).T
    return 1-(m1/z)*(1-y1/m1)-(m2/z)*(1-y2/m2)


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
    return fit_mixed_rows(rows, bounds, count, method, invariant), details


def fit_mixed_rows(rows, bounds, count, method, invariant):
    def residual(shape):
        return float(np.median(mixed_residual(inverse(rows,shape,count,method,invariant))))
    lo,hi=bounds
    if residual(lo)>0 or residual(hi)<0:
        raise ValueError("the empirical mixed-tripod equation has no root in the requested interval")
    return brentq(residual,lo,hi)


def fit_branch_specific(data, names, pi, model, alphabet, anchors, bounds, count, method, p):
    """Use a repeated within-class contrast to fit freely varying TN93-family edges."""
    basis=contrast_basis(pi,model,alphabet)
    modes=basis/np.sqrt(pi)[:,None]
    purine_mass=sum(pi[alphabet.index(x)] for x in "AG")
    minor=1 if purine_mass<=.5 else 2
    f,g=modes[:,minor],modes[:,0]
    coefficient=pi@(f*f*g)
    observations=modes[data].transpose(2,0,1)
    pairs=(observations@observations.transpose(0,2,1))/data.shape[1]
    rows=[]
    max_adjustment=0.
    for triple in combinations(range(anchors),3):
        i,j=max(combinations(triple,2),key=lambda ij:pairs[minor,ij[0],ij[1]])
        l=next(t for t in triple if t not in (i,j))
        z,y1,y2=pairs[0,i,j],pairs[minor,j,l],pairs[minor,i,l]
        m1=float(np.mean(g[data[i]]*f[data[j]]*f[data[l]])/coefficient)
        m2=float(np.mean(f[data[i]]*g[data[j]]*f[data[l]])/coefficient)
        row=np.array([z,y1,y2,m1,m2])
        if row.min()<=p or row.max()>=1:
            continue
        u,v=min(m1,z,y1),min(m2,z,y2)
        adjustment=max(m1-u,m2-v)
        if adjustment>data.shape[1]**(-.35) or (u==y1 and v==y2):
            continue
        max_adjustment=max(max_adjustment,adjustment)
        rows.append([z,y1,y2,u,v])
    if not rows:
        raise ValueError("no branch-specific tripod has usable ordered moments")
    shape=fit_mixed_rows(rows,bounds,count,method,p)
    eps=.5/(1+data.shape[1])
    safe=np.clip(pairs,p+eps*(1-p),1-eps*(1-p))
    clips=int(sum(np.count_nonzero(np.triu(x!=y,1)) for x,y in zip(pairs,safe)))
    for table in safe:
        np.fill_diagonal(table,1.)
    distances=inverse(safe,shape,count,method,p)
    mean_distances=np.einsum("s,sk,kij->ij",pi,basis**2,distances)
    tree,truncated,children=neighbor_joining(mean_distances,names,return_topology=True)
    edges=[]
    for side,decays in edge_components(distances,names,children):
        q,fitted,_=integrated_named_generator(decays,pi,model,alphabet)
        edges.append({"split_side":side,"integrated_generator":q.tolist(),
                      "expected_substitutions":float(-pi@q.diagonal()),
                      "max_decay_fit_error":float(abs(fitted-decays).max())})
    return dict(gamma_shape=shape,tree=tree,edges=edges,truncated_limbs=truncated,
                clipped_pair_modes=clips,usable_tripods=len(rows),examined_tripods=comb(anchors,3),
                maximum_order_adjustment=max_adjustment)


def binary_quartets(signs, pair_sim, bounds, count, method, invariant):
    """The minimum corrected pairing sum is the four-sign exposure."""
    candidates=[]
    support=[]
    for a,b,c,d in combinations(range(len(signs)),4):
        v=float(np.mean(signs[a]*signs[b]*signs[c]*signs[d]))
        if not invariant<v<1:
            continue
        valid=[(pair_sim[x,y],pair_sim[z,w],v) for x,y,z,w in
               ((a,b,c,d),(a,c,b,d),(a,d,b,c)) if v<min(pair_sim[x,y],pair_sim[z,w])]
        if valid:
            support.append(len(candidates))
            candidates.extend(valid)
    if not support:
        raise ValueError("no quartet has usable pair and four-sign moments")
    def residual(shape):
        x,y,t=inverse(candidates,shape,count,method,invariant).T
        return float(np.median(np.minimum.reduceat((x+y)/t,support)-1))
    lo,hi=bounds
    if residual(lo)>0 or residual(hi)<0:
        raise ValueError("the binary quartet equation has no root in the requested shape interval")
    return brentq(residual,lo,hi),len(support)


def quartet_profiles(rows, pair_values, bounds, counts, method, fixed_p):
    """Fit the common mode ratios and tripod identities over specified category models."""
    rows=np.asarray(rows,dtype=float).reshape(-1,5)
    pair_values=np.asarray(pair_values,dtype=float)
    all_values=np.r_[pair_values.ravel(),rows.ravel()]
    minimum=float(all_values.min())
    if not 0<minimum<1 or (fixed_p is not None and not 0<=fixed_p<minimum):
        raise ValueError("no admissible invariant fraction for the observed moments")
    # Each moment must exceed the invariant fraction. Stay off the inverse singularity.
    cap=minimum*(1-1e-7)
    log_bounds=np.log(bounds)
    results=[]
    for count in counts:
        def residual(x):
            p=x[1] if fixed_p is None else fixed_p
            times=inverse(all_values,np.exp(x[0]),count,method,p)
            channels=np.log(times[:pair_values.size].reshape(pair_values.shape))
            ratios=channels[:,:-1]-channels[:,[-1]]
            pair_res=(ratios-ratios.mean(axis=0)).ravel()
            triple_res=mixed_residual(times[pair_values.size:].reshape(-1,5))
            return np.r_[pair_res,triple_res]
        seeds=[[x] for x in np.linspace(*log_bounds,7)]
        lo,hi=[log_bounds[0]],[log_bounds[1]]
        if fixed_p is None:
            seeds=[[x,u*cap] for x, in seeds for u in (0.,.35,.7,.9)]
            lo.append(0.)
            hi.append(cap)
        scores=[]
        for seed in seeds:
            try:
                r=residual(seed)
                if np.isfinite(r).all():
                    scores.append((float(r@r),seed))
            except (FloatingPointError,ValueError):
                continue
        best=None
        for _,seed in sorted(scores)[:5]:
            try:
                fit=least_squares(residual,seed,bounds=(lo,hi),max_nfev=220,
                                  xtol=1e-12,ftol=1e-12,gtol=1e-12)
            except (FloatingPointError,ValueError):
                continue
            if np.isfinite(fit.cost) and (best is None or fit.cost<best.cost):
                best=fit
        if best is None:
            raise ValueError(f"numerical search failed for category count {count}")
        shape=float(np.exp(best.x[0]))
        p=float(best.x[1]) if fixed_p is None else fixed_p
        results.append({"categories":count,"shape":shape,"invariant":p,
                        "rms_residual":float(np.sqrt(np.mean(best.fun**2))),
                        "at_shape_bound":bool(np.isclose(shape,bounds).any()),
                        "at_invariant_bound":bool(fixed_p is None and np.isclose(p,[0.,cap]).any())})
    return sorted(results,key=lambda row:row["rms_residual"])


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
    k_group=parser.add_mutually_exclusive_group()
    k_group.add_argument("--categories",type=int,default=4,help="fixed count, or 0 for continuous gamma")
    parser.add_argument("--discretization",choices=["mean","median"],default="mean")
    parser.add_argument("--design",choices=["mixed","skew","pairs","binary"],default="mixed")
    parser.add_argument("--alphabet",default="ACGT")
    parser.add_argument("--model",choices=["gtr","f81",*NAMED],default="gtr")
    parser.add_argument("--branch-specific",action="store_true",
                        help="estimate an integrated HKY85, T92 or TN93 generator separately on each edge")
    p_group=parser.add_mutually_exclusive_group()
    p_group.add_argument("--known-invariant",type=float,default=None)
    p_group.add_argument("--fit-invariant",action="store_true",help="estimate the invariant fraction on four or more taxa")
    k_group.add_argument("--category-candidates",nargs="+",type=int,help="compare specified counts on four or more taxa (0 means continuous)")
    parser.add_argument("--shape-bounds",type=float,nargs=2,default=[.1,20])
    parser.add_argument("--anchors",type=int,help="first taxa for calibration")
    args=parser.parse_args()
    try:
        p,count,method=args.known_invariant or 0.,args.categories,args.discretization
        profile=args.fit_invariant or args.category_candidates is not None
        counts=list(dict.fromkeys(args.category_candidates or [count]))
        if args.anchors is None:
            args.anchors=4 if profile or args.design=="binary" else 3
        if profile and (args.design!="mixed" or args.anchors<4):
            raise ValueError("joint calibration requires the mixed design and four or more anchors")
        if any(k<0 or k==1 for k in counts):
            raise ValueError("category candidates must be zero or at least two")
        if not 0<=p<1 or count<0 or count==1 or not 0<args.shape_bounds[0]<args.shape_bounds[1]:
            raise ValueError("invalid gamma specification or search interval")
        if 0 in counts and method!="mean" and len(counts)==1:
            raise ValueError("continuous gamma has no discretization")
        alphabet=args.alphabet.upper()
        names,data=read_fasta(args.fasta,alphabet,minimum_taxa=3)
        if not 3<=args.anchors<=len(names):
            raise ValueError("specify between three and the available number of anchor taxa")
        if args.branch_specific:
            if args.model not in NAMED or args.design!="mixed" or profile:
                raise ValueError("branch-specific inference requires a named DNA model, mixed moments, and a fixed site-rate convention and invariant fraction")
            pi=frequencies(np.bincount(data.ravel(),minlength=len(alphabet)),args.model,alphabet)
            result=fit_branch_specific(data,names,pi,args.model,alphabet,args.anchors,args.shape_bounds,count,method,p)
            print(json.dumps(dict(model=args.model,branch_specific=True,alphabet=alphabet,stationary=pi.tolist(),
                                  anchors=names[:args.anchors],complete_sites=data.shape[1],categories=count,
                                  discretization=method if count else None,invariant_fraction=p,**result),indent=2,allow_nan=False))
            return
        if args.design=="binary":
            if len(alphabet)!=2 or args.anchors<4 or args.model not in ("gtr","f81"):
                raise ValueError("binary assumes two symmetric states and four or more anchors")
            signs=2.*data-1.
            raw=signs@signs.T/data.shape[1]
            eps=.5/(data.shape[1]+1)
            sim=np.clip(raw,p+eps*(1-p),1-eps*(1-p))
            np.fill_diagonal(sim,1.)
            pi=np.full(2,.5)
            clips=int(np.count_nonzero(np.triu(raw!=sim,1)))
        else:
            sim,pi,clips=similarities(data,len(alphabet),args.model,alphabet)
            matrices,eigen,modes=spectral_data(data,pi,args.anchors)
        info={}
        if profile:
            rows=[]
            for triple in combinations(range(args.anchors),3):
                obs=mixed_observation(data[list(triple)],pi,modes,p)
                if obs is not None:
                    rows.append(obs[0])
            eps=.5/(data.shape[1]+1)
            raw=np.linalg.eigvalsh(matrices)
            if args.model=="f81":
                raw=np.array([[sim[i,j]] for i,j in combinations(range(args.anchors),2)])
            pair_values=np.clip(raw,p+eps*(1-p),1-eps*(1-p))
            if not rows and (pair_values.shape[1]==1 or np.max(np.ptp(pair_values,axis=1))<1e-10):
                raise ValueError("no usable triplets or distinct pair modes for joint calibration")
            fits=quartet_profiles(rows,pair_values,args.shape_bounds,counts,method,
                                  None if args.fit_invariant else p)
            count,shape,p=fits[0]["categories"],fits[0]["shape"],fits[0]["invariant"]
            info.update(category_fits=fits,usable_tripods=len(rows),examined_tripods=comb(args.anchors,3),
                        clipped_calibration_modes=int((raw!=pair_values).sum()))
        elif args.design=="binary":
            shape,used=binary_quartets(signs[:args.anchors],sim,args.shape_bounds,count,method,p)
            info.update(usable_quartets=used,examined_quartets=comb(args.anchors,4))
        elif args.design=="pairs":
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
            f,skew=choose_skew(pi,args.model,eigen,modes,data.shape[1],alphabet)
            rows=single_mode_rows(data,f,skew,args.anchors)
            info.update(contrast=dict(zip(alphabet,f)),stationary_third_moment=skew)
            shape,used=ordered_root(rows,args.shape_bounds,count,method,p)
            info.update(usable_tripods=used,examined_tripods=len(rows))
        invert=lambda s: inverse(s,shape,count,method,p)
        eps=.5/(data.shape[1]+1)
        safe=np.clip(sim,p+eps*(1-p),1-eps*(1-p))
        np.fill_diagonal(safe,1.)
        dist=invert(safe)
        if args.design=="binary":
            q=np.array([[-1.,1.],[1.,-1.]])
            scale=.5
        elif args.model in NAMED:
            i,j=min(combinations(range(len(sim)),2),key=lambda ij: abs(safe[ij]-.65))
            b=contrast_basis(pi,args.model,alphabet)
            reduced=pair_modes(data,i,j,b,np.sqrt(np.outer(pi,pi)))
            vals=np.clip(named_channels(reduced,args.model),p+eps*(1-p),1-eps*(1-p))
            q,scale,params=named_generator(invert(vals)/dist[i,j],pi,args.model,alphabet)
            info["substitution_parameters"]=params
        else:
            q,scale=normalized_generator(data,pi,safe,shape,dist,args.model,invariant=p,inverse_fn=invert)
        tree,truncated=neighbor_joining(dist*scale,names)
        print(json.dumps(dict(model=args.model,gamma_shape=shape,categories=count,
                              discretization=method if count else None,known_invariant=None if args.fit_invariant else p,
                              invariant_fraction=p,
                              design=args.design,anchors=names[:args.anchors],tree=tree,
                              alphabet=alphabet,stationary=pi.tolist(),normalized_generator=q.tolist(),
                              complete_sites=data.shape[1],clipped_pairs=clips,
                              extra_invariant_clips=int(np.count_nonzero(np.triu(sim!=safe,1))),
                              truncated_limbs=truncated,**info),indent=2,allow_nan=False))
    except (ValueError,RuntimeError,FloatingPointError) as exc:
        parser.exit(2,f"tripod calibration failed: {exc}\n")


if __name__=="__main__":
    main()
