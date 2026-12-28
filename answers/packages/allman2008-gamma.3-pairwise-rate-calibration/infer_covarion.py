"""Estimate a switching site-rate clock from an aligned FASTA. Switch rates use mean contrast-decay units."""
import argparse
from itertools import combinations, product
import json

import numpy as np
import nucleotide
from scipy.optimize import brentq, least_squares
from scipy.special import roots_genlaguerre

from infer import category_means, neighbor_joining, read_fasta


class Clock:
    """Stationary two-state hidden activity with a permanent site multiplier."""

    def __init__(self, on_fraction, total_switch, active_rates, weights):
        self.p = float(on_fraction)
        self.k = float(total_switch)
        self.rates = np.asarray(active_rates, dtype=float)
        self.weights = np.asarray(weights, dtype=float)
        if not 0 < self.p < 1 or not self.k > 0:
            raise ValueError("invalid switching parameters")

    def spectrum(self, mode=1.):
        # The product formula avoids cancellation in the small eigenvalue.
        a = self.k*self.p
        c = mode*self.rates/self.p
        gap = np.hypot(self.k+c-2*a, 2*np.sqrt(a*(self.k-a)))
        high = (self.k+c+gap)/2
        low = a*c/high
        fast_mass = np.clip((mode*self.rates-low)/gap, 0., 1.)
        return (np.r_[low,high], np.r_[self.weights*(1-fast_mass),self.weights*fast_mass])

    def similarity(self, times, mode=1.):
        rates, weights = self.spectrum(mode)
        return np.exp(-np.asarray(times)[...,None]*rates) @ weights

    def mode_floor(self, t):
        return (1-self.p)*np.exp(-self.k*self.p*t)

    def inverse(self, values):
        s = np.asarray(values, dtype=float)
        if np.any((s<=0)|(s>1)) or not np.isfinite(s).all():
            raise ValueError("invalid similarities")
        rates, weights = self.spectrum()
        def eval_at(t):
            terms = np.exp(-t[...,None]*rates)*weights
            return terms.sum(axis=-1), (terms*rates).sum(axis=-1)
        lo = np.zeros_like(s)
        hi = np.maximum(1.,-np.log(s))
        for _ in range(120):
            need = eval_at(hi)[0] > s
            if not np.any(need):
                break
            hi = np.where(need, 2*hi, hi)
        else:
            raise ValueError("unrepresentable corrected distance")
        x = np.minimum(-np.log(s),hi)
        for _ in range(80):
            value, slope = eval_at(x)
            if np.all(np.abs(value-s) < 2e-14*s):
                break
            lo = np.where(value>s, x, lo)
            hi = np.where(value<s, x, hi)
            trial = x+(value-s)/np.maximum(slope,1e-300)
            x = np.where((trial>=lo)&(trial<=hi),trial,(lo+hi)/2)
        if np.any(np.abs(eval_at(x)[0]-s)>1e-10*s):
            raise ValueError("Laplace inversion did not converge")
        return np.where(s==1,0.,x)

    def survival(self, limbs, mode=1.):
        """Expected attenuation given initial switch state and permanent site speed."""
        rates, _ = self.spectrum(mode)
        low, high = np.split(rates,2)
        c = mode*self.rates/self.p
        lengths = np.asarray(limbs)[...,None]
        e0, e1 = np.exp(-lengths*low), np.exp(-lengths*high)
        diff = (e0-e1)/(high-low)
        off = e0+low*diff
        return off, off-c*diff

    def stationary_arms(self, limbs, mode):
        off, on = self.survival(limbs, mode)
        return (np.concatenate((off, on), axis=-1),
                np.r_[(1-self.p)*self.weights, self.p*self.weights])

    def triples(self, limbs):
        off,on=self.survival(limbs)
        return ((1-self.p)*off.prod(axis=1)+self.p*on.prod(axis=1))@self.weights

    def quartets(self, limbs, bridges):
        """Per-quartet sign moment on split 01|23, conditional on a shared site rate."""
        off,on=self.survival(limbs)
        left0, right0 = off[:,0]*off[:,1], off[:,2]*off[:,3]
        left1, right1 = on[:,0]*on[:,1], on[:,2]*on[:,3]
        p = self.p
        base = ((1-p)*left0+p*left1)*((1-p)*right0+p*right1)
        bridge_coef = p*(1-p)*(left0-left1)*(right0-right1)
        return (base+bridge_coef*np.exp(-self.k*np.asarray(bridges)[:,None])) @ self.weights


class ResetClock(Clock):
    """Redraw the site's speed from its stationary distribution at each Poisson reset."""
    def __init__(self, total_switch, rates, weights, fraction=1.):
        self.k = total_switch
        self.fraction = fraction
        self.rates = np.asarray(rates)
        self.weights = np.asarray(weights)
        self.root = np.sqrt(self.weights)

    def eigen(self, mode):
        H = np.diag(self.k+mode*self.rates)-self.k*np.outer(self.root,self.root)
        eigen, basis = np.linalg.eigh(H)
        return np.maximum(eigen,0.),basis

    def spectrum(self, mode=1.):
        eigen, basis = self.eigen(mode)
        sw = (self.root @ basis)**2
        if self.fraction==1:
            return eigen,sw
        return (np.r_[eigen, mode*self.rates],
                np.r_[self.fraction*sw,(1-self.fraction)*self.weights])

    def mode_floor(self, t):
        mass = self.weights[self.rates==0].sum()
        return mass*((1-self.fraction)+self.fraction*np.exp(-self.k*(1-mass)*t))

    def survival(self, limbs, mode=1.):
        eigen,basis = self.eigen(mode)
        return (np.exp(-np.asarray(limbs)[...,None]*eigen)*(self.root@basis))@basis.T/self.root

    def stationary_arms(self, limbs, mode):
        moving = self.survival(limbs, mode)
        if self.fraction == 1:
            return moving, self.weights
        frozen = np.exp(-mode*np.asarray(limbs)[..., None]*self.rates)
        return (np.concatenate((moving, frozen), axis=-1),
                np.r_[self.fraction*self.weights, (1-self.fraction)*self.weights])

    def triples(self, limbs):
        moving = self.survival(limbs).prod(axis=1)@self.weights
        stable = np.exp(-np.asarray(limbs).sum(axis=1)[:,None]*self.rates)@self.weights
        return self.fraction*moving+(1-self.fraction)*stable

    def quartets(self, limbs, bridges):
        surv = self.survival(limbs)
        left, right = surv[:,0]*surv[:,1],surv[:,2]*surv[:,3]
        base = (left@self.weights)*(right@self.weights)
        cov = (left*right)@self.weights-base
        moving = base+np.exp(-self.k*np.asarray(bridges))*cov
        stable = np.exp(-np.asarray(limbs).sum(axis=1)[:,None]*self.rates)@self.weights
        return self.fraction*moving+(1-self.fraction)*stable


def build_clock(x, family, count, nodes, process="on-off"):
    shape = x[1] if process=="reset" else x[-1]
    if family == "constant":
        rates, weights = [1.], [1.]
    elif family == "discrete-gamma":
        rates = category_means(shape,count)
        weights = np.ones(count)/count
    else:
        z, weights = roots_genlaguerre(nodes,shape-1)
        rates, weights = z/shape,weights/weights.sum()
    if not np.isfinite(rates).all() or not np.isfinite(weights).all() or min(weights)<=0:
        raise ValueError("rate parameters or quadrature exceed floating-point range")
    if process == "reset":
        return ResetClock(x[0],rates,weights,x[2] if len(x)>2 else 1.)
    return Clock(x[0],x[1],rates,weights)


def four_point_residual(dist, q):
    a,b,c,d = q.T
    sums = np.sort(np.asarray([dist[a,b]+dist[c,d],dist[a,c]+dist[b,d],
                               dist[a,d]+dist[b,c]]),axis=0)
    return (sums[2]-sums[1])/max(dist.max(),1e-12)


def fit(sim, family, count, nodes, bounds, grid, anchors, process="on-off"):
    """Score an explicit parameter grid, then refine the best anchor-quartet fits."""
    if process == "reset" and family == "constant":
        raise ValueError("a reset clock needs at least two different speeds")
    need = 6 if family == "constant" or (process=="reset" and len(bounds)==3) else 7
    n = min(len(sim),anchors)
    if n < need or grid < 2:
        raise ValueError(f"at least {need} calibration taxa and two grid points per parameter required")
    if (family == "discrete-gamma" and count<2) or nodes<2:
        raise ValueError("use at least two rate classes or quadrature nodes")
    bounds = np.array(bounds[1:] if process=="reset" else bounds[:2 if family=="constant" else 3],dtype=float)
    if not np.isfinite(bounds).all() or min(bounds[:,0])<=0 or np.any(bounds[:,1]<=bounds[:,0]) or (process=="on-off" and bounds[0,1]>=1):
        raise ValueError("finite positive ordered bounds and on-fraction below one required")
    if process=="reset" and len(bounds)==3 and bounds[2,1]>1:
        raise ValueError("switching fraction cannot exceed one")
    lo,hi=np.log(bounds).T
    quartets = np.array(list(combinations(range(n),4)))
    i,j=np.triu_indices(n,1)
    values = sim[i,j]
    def residual(y):
        clock = build_clock(np.exp(y),family,count,nodes,process)
        distances = np.zeros((n,n))
        distances[i,j] = distances[j,i] = clock.inverse(values)
        return four_point_residual(distances,quartets)
    grid_points = product(*(np.linspace(l,h,grid) for l,h in zip(lo,hi)))
    candidates = sorted((np.linalg.norm(residual(y)),tuple(y)) for y in grid_points)
    best, point = candidates[0]
    # Include interior and boundary starts. A refining grid gives the theoretical estimator.
    for _,seed in candidates[:min(8,len(candidates))]:
        opt = least_squares(residual,seed,bounds=(lo,hi),ftol=1e-13,xtol=1e-12,
                            gtol=1e-13,max_nfev=240)
        score = np.linalg.norm(opt.fun)
        if score < best:
            best,point = score,opt.x
    pars = np.exp(point)
    return build_clock(pars,family,count,nodes,process),pars,float(best**2/len(quartets))


def sign_data(data, alphabet, positive):
    plus = set(positive)
    if not plus or not plus < set(alphabet):
        raise ValueError("positive states must be a nonempty proper subset of the alphabet")
    labels = np.array([1. if c in plus else -1. for c in alphabet])
    return np.where(data>=0,labels[data],0.)


def readings(data, alphabet, model, positive, skew_channel=False):
    valid = data>=0
    counts = valid.astype(np.int64) @ valid.T.astype(np.int64)
    i,j = np.triu_indices(len(data),1)
    if counts[i,j].min() == 0:
        raise ValueError("at least one pair of taxa has no jointly observed sites")
    info = {}
    if model == "sign":
        signs = sign_data(data,alphabet,positive)
        raw = (signs @ signs.T)[i,j]/counts[i,j]
        info["signs"] = signs
    elif model == "f81":
        pi=np.bincount(data[valid],minlength=len(alphabet))/valid.sum()
        if pi.min()<=0:
            raise ValueError("every state in the F81 alphabet must occur")
        raw=[]
        for a,b in zip(i,j):
            use=valid[a]&valid[b]
            mismatch=np.mean(data[a,use]!=data[b,use])
            raw.append(1-mismatch/(1-pi@pi))
        info["pi"]=pi
    else:
        k = len(alphabet)
        pi = nucleotide.frequencies(np.bincount(data[valid], minlength=k), model, alphabet)
        basis = nucleotide.contrast_basis(pi, model, alphabet)
        if skew_channel:
            contrasts = basis / np.sqrt(pi)[:,None]
            skews = pi @ (contrasts**3)
            index = int(np.argmax(abs(skews)))
            if abs(skews[index]) <= 32*np.finfo(float).eps*np.max(abs(contrasts[:,index]))**3:
                raise ValueError("all three named contrasts have zero numerical skew; use the default nucleotide score")
            info["channel_index"] = index
            info["contrast"] = np.sign(skews[index])*contrasts[:,index]
        whiten = np.sqrt(np.outer(pi,pi))
        raw = []
        reference = None
        spectra = []
        for a,b in zip(i,j):
            use = valid[a]&valid[b]
            J = np.bincount(k*data[a,use]+data[b,use],minlength=k*k).reshape(k,k)/use.sum()
            M = basis.T@((J+J.T)/(2*whiten))@basis
            eigen = (np.sort(nucleotide.named_channels(M, model)) if model in nucleotide.NAMED
                     else np.linalg.eigvalsh(M))
            spectra.append(eigen)
            s = M[index,index] if skew_channel else eigen[-1]
            raw.append(s)
            if reference is None or abs(s-.65)<reference[0]:
                reference = (abs(s-.65),a,b,M)
        info.update(pi=pi,basis=basis,reference=reference,spectra=np.array(spectra))
    eps = .5/(counts[i,j]+1)
    clipped = np.clip(raw,eps,1-eps)
    sim = np.eye(len(data))
    sim[i,j] = sim[j,i] = clipped
    return sim,counts,info,int(np.count_nonzero(raw!=clipped))


def quartet_geometry(dist, q):
    """Recover the induced quartet limbs and bridge on a fitted tree metric."""
    a,b,c,d=q
    pairings = [(a,b,c,d),(a,c,b,d),(a,d,b,c)]
    a,b,c,d = min(pairings,key=lambda ijkl: dist[ijkl[0],ijkl[1]]+dist[ijkl[2],ijkl[3]])
    A,B = dist[a,b],dist[c,d]
    t = (dist[a,c]+dist[b,d]-A-B)/2
    u = (A+dist[a,c]-dist[b,c])/2
    v = (B+dist[a,c]-dist[a,d])/2
    return [u,A-u,v,B-v],t


def tree_metric(children,n):
    size = n+len(children)
    d = np.full((size,size),np.inf)
    np.fill_diagonal(d,0.)
    for u, edges in children.items():
        for v,ell in edges:
            d[u,v]=d[v,u]=ell
    for u in children:
        d = np.minimum(d,d[:,u,None]+d[None,u,:])
    return d[:n,:n]


def triple_report(clock,data,pi,dist,alphabet,anchors,contrast=None):
    if contrast is None:
        skew=pi*(1-pi)*(1-2*pi)
        state=int(np.argmax(abs(skew)))
        contrast=(np.arange(len(pi))==state).astype(float)-pi[state]
        label={"indicator_state":alphabet[state],"centered_indicator_third_moment":float(skew[state])}
    else:
        label={"contrast":dict(zip(alphabet,contrast)), "stationary_third_moment":float(pi@contrast**3)}
    third=float(pi@contrast**3)
    triples=[]; observed=[]; counts=[]
    for a,b,c in combinations(range(min(len(data),anchors)),3):
        sub=data[[a,b,c]]
        keep=np.all(sub>=0,axis=0)
        if not keep.any():
            continue
        obs=contrast[sub[:,keep]]
        observed.append(obs.prod(axis=0).mean())
        counts.append(int(keep.sum()))
        ab,ac,bc=dist[a,b],dist[a,c],dist[b,c]
        triples.append([(ab+ac-bc)/2,(ab+bc-ac)/2,(ac+bc-ab)/2])
    if not triples:
        return {"triples":0}
    arms=np.maximum(triples,0.)
    dyn=third*clock.triples(arms)
    static=third*clock.similarity(arms.sum(axis=1))
    return {"triples":len(triples),**label,"minimum_joint_sites":min(counts),
            "switching_rmse":float(np.sqrt(np.mean((observed-dyn)**2))),
            "matched_static_rmse":float(np.sqrt(np.mean((observed-static)**2)))}


def pattern_score(x, y, z, pi):
    return (2. - (x==y)/pi[x] - (x==z)/pi[x] - (y==z)/pi[y]
            + ((x==y)&(y==z))/pi[x]**2)


def nucleotide_predictions(clock, pi, q, limbs):
    """Expected cubic score on tripods in units of the slowest base decay."""
    limbs = np.asarray(limbs)
    root = np.sqrt(pi)
    eigen, vectors = np.linalg.eigh(-root[:, None]*q/root[None, :])
    if eigen[1] <= 0:
        raise ValueError("the base generator needs one stationary class")
    ratios = eigen[1:] / eigen[1]
    f = vectors[:, 1:] / root[:, None]
    coeff = np.einsum("s,si,sj,sk->ijk", pi, f, f, f)
    arms = []
    for mode in ratios:
        surv, weights = clock.stationary_arms(limbs, mode)
        arms.append(surv)
    arms = np.stack(arms)
    dynamic = np.einsum("ijk,inr,jnr,knr,r->n", coeff**2, arms[:,:,0,:],
                        arms[:,:,1,:], arms[:,:,2,:], weights, optimize=True)
    rates, masses = clock.spectrum()
    static = np.zeros(len(limbs))
    for i, j, k in np.ndindex(coeff.shape):
        time = limbs @ ratios[[i,j,k]]
        static += coeff[i,j,k]**2 * (np.exp(-time[:,None]*rates) @ masses)
    return dynamic, static


def nucleotide_report(clock, data, pi, q, dist, anchors):
    arms, empirical, counts = [], [], []
    for a,b,c in combinations(range(min(len(data),anchors)),3):
        sub = data[[a,b,c]]
        complete = np.all(sub>=0,axis=0)
        if not complete.any():
            continue
        x,y,z = sub[:,complete]
        empirical.append(pattern_score(x,y,z,pi).mean())
        counts.append(int(complete.sum()))
        ab, ac, bc = dist[a,b], dist[a,c], dist[b,c]
        arms.append([(ab+ac-bc)/2,(ab+bc-ac)/2,(ac+bc-ab)/2])
    if not counts:
        return {"triples": 0}
    dynamic, static = nucleotide_predictions(clock, pi, q, np.maximum(arms,0.))
    obs = np.array(empirical)
    return {"triples":len(counts), "minimum_joint_sites":min(counts),
            "switching_rmse":float(np.sqrt(np.mean((dynamic-obs)**2))),
            "same_generator_static_rmse":float(np.sqrt(np.mean((static-obs)**2))),
            "mean_predicted_gap":float(np.mean(dynamic-static))}


def quartet_report(clock, signs, dist, anchors):
    empirical,limbs,bridge,sizes = [],[],[],[]
    for q in combinations(range(min(len(signs),anchors)),4):
        a,b,c,d=q
        vals = signs[a]*signs[b]*signs[c]*signs[d]
        keep = vals!=0
        if not keep.any():
            continue
        empirical.append(vals[keep].mean())
        L,t = quartet_geometry(dist,q)
        limbs.append(L)
        bridge.append(t)
        sizes.append(int(keep.sum()))
    if not sizes:
        return {"quartets":0}
    L=np.maximum(limbs,0.)
    dyn=clock.quartets(L,np.maximum(bridge,0.))
    static=clock.similarity(L.sum(axis=1))
    def rmse(pred):
        return float(np.sqrt(np.mean((empirical-pred)**2)))
    return {"quartets":len(sizes),"minimum_joint_sites":min(sizes),
            "switching_rmse":rmse(dyn),"matched_static_rmse":rmse(static),
            "rms_model_separation":float(np.sqrt(np.mean((dyn-static)**2)))}


def invert_modes(clock, t, values, count):
    # The active occupation time can vanish, so the mode map has a positive floor.
    floor=clock.mode_floor(t)
    eps=.5/(count+1)
    safe=np.clip(values,floor+eps*(1-floor),1-eps*(1-floor))
    def solve(s):
        hi=1.
        while clock.similarity(t,hi)>s and hi < 2.**52:
            hi*=2
        if clock.similarity(t,hi)>s:
            raise ValueError("substitution-mode inversion exceeds numerical range")
        return brentq(lambda g: clock.similarity(t,g)-s,0.,hi)
    return np.array([solve(s) for s in safe]), int(np.count_nonzero(values!=safe))


def base_generator(clock, dist, info, counts):
    _,i,j,M=info["reference"]
    values,vectors=np.linalg.eigh(M)
    t=dist[i,j]
    ratios, clipped = invert_modes(clock, t, values, counts[i,j])
    eps=.5/(counts[i,j]+1)
    modes=info["basis"]@vectors
    pi=info["pi"]
    flux=-(modes*ratios)@modes.T*np.sqrt(np.outer(pi,pi))
    np.fill_diagonal(flux,0.)
    negatives=np.count_nonzero(np.triu(flux<0,1))
    q=np.maximum(flux,0.)/pi[:,None]
    np.fill_diagonal(q,-q.sum(axis=1))
    factor=float(-pi@np.diag(q))
    if factor<=0:
        raise ValueError("degenerate generator estimate")
    root = np.sqrt(pi)
    decays = np.linalg.eigvalsh(-root[:,None]*q/root[None,:])[1:]
    if decays[0] <= 0:
        raise ValueError("projected GTR estimate is disconnected")
    # Flux clipping can change the slowest decay. Retain the calibrated
    # reference unit when converting to expected substitutions per site.
    relative = decays/decays[0]
    check = {}
    if len(values)>1:
        pair_times=dist[np.triu_indices(len(dist),1)]
        mask=np.ones(len(pair_times),dtype=bool)
        pair_ids=list(combinations(range(len(dist)),2))
        mask[pair_ids.index((i,j))]=False
        other_times=pair_times[mask]
        observed=info["spectra"][mask,:-1]
        dynamic=np.column_stack([clock.similarity(other_times,g) for g in relative[:0:-1]])
        static_ratios=clock.inverse(np.clip(values[:-1],eps,1-eps))/t
        static=np.column_stack([clock.similarity(other_times*g) for g in static_ratios])
        check={"other_pairs":int(mask.sum()),"switching_rmse":float(np.sqrt(np.mean((dynamic-observed)**2))),
               "matched_static_rmse":float(np.sqrt(np.mean((static-observed)**2)))}
    return q/factor,float(factor/decays[0]),int(negatives),clipped,check


def joint_fit(sim,counts,signs,clock,pars,bounds,args):
    n=min(len(sim),args.anchors)
    i,j=np.triu_indices(n,1)
    _,_,children=neighbor_joining(clock.inverse(sim[:n,:n]),list(map(str,range(n))),True)
    leaves={i:{i} for i in range(n)}
    sides=[]; edge_lengths=[]
    for node,branches in children.items():
        leaves[node]=set()
        for child,length in branches:
            sides.append(leaves[child])
            edge_lengths.append(length)
            leaves[node]|=leaves[child]
    side=np.array([[leaf in s for s in sides] for leaf in range(n)])
    incidence=side[:,None,:]!=side[None,:,:]
    pair_path=incidence[i,j].astype(float)
    topological_distance=incidence.sum(axis=2)
    observed=[]; support=[]; arm_path=[]; bridge_path=[]
    for a,b,c,d in combinations(range(n),4):
        prod=signs[a]*signs[b]*signs[c]*signs[d]
        valid=prod!=0
        if not valid.any():
            continue
        observed.append(prod[valid].mean())
        support.append(valid.sum())
        a,b,c,d=min([(a,b,c,d),(a,c,b,d),(a,d,b,c)],
                    key=lambda p:topological_distance[p[0],p[1]]+topological_distance[p[2],p[3]])
        # A quartet pendant split separates exactly one of the four tips.
        rows=side[[a,b,c,d]]
        arms=np.array([np.all(np.delete(rows,l,axis=0)!=rows[l],axis=0) for l in range(4)])
        arm_path.append(arms)
        bridge_path.append((rows[0]==rows[1])&(rows[2]==rows[3])&(rows[0]!=rows[2]))
    if not observed:
        raise ValueError("joint refinement needs a quartet with shared columns")
    arms,bridges=np.array(arm_path,dtype=float),np.array(bridge_path,dtype=float)
    target=np.r_[sim[i,j],observed]
    weight=np.sqrt(np.r_[counts[i,j],support]/signs.shape[1])
    dim=len(pars)
    def residual(y):
        cl=build_clock(np.exp(y[:dim]),args.active_rates,args.categories,args.nodes,args.process)
        edge=y[dim:]
        pred=np.r_[cl.similarity(pair_path@edge),cl.quartets(arms@edge,bridges@edge)]
        return weight*(pred-target)
    low,high=np.log(bounds).T
    box=(np.r_[low,np.zeros(len(sides))],np.r_[high,np.full(len(sides),np.inf)])
    seeds=[np.log(pars),(low+high)/2]
    fits=[least_squares(residual,np.r_[seed,edge_lengths],bounds=box,
                        max_nfev=350,ftol=1e-12,gtol=1e-12,xtol=1e-11) for seed in seeds]
    best=min(fits,key=lambda f:f.cost)
    pars=np.exp(best.x[:dim])
    return (build_clock(pars,args.active_rates,args.categories,args.nodes,args.process),pars,
            float(np.sqrt(np.mean(best.fun**2))))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fasta")
    parser.add_argument("--alphabet",default="ACGT")
    parser.add_argument("--model",choices=["sign","f81","gtr",*nucleotide.NAMED],default="sign")
    parser.add_argument("--skew-channel", action="store_true",
                        help="calibrate a nonzero-skew named DNA contrast for a refitted static GTR comparison")
    parser.add_argument("--positive-states",default=None,help="default AG for DNA sign mode")
    parser.add_argument("--process",choices=["on-off","reset"],default="on-off")
    parser.add_argument("--active-rates",choices=["constant","discrete-gamma","gamma"],default=None)
    parser.add_argument("--categories",type=int,default=4)
    parser.add_argument("--nodes",type=int,default=48,help="continuous gamma quadrature nodes")
    parser.add_argument("--fraction-bounds",type=float,nargs=2,help="fit a permanently switching site fraction in the reset model")
    parser.add_argument("--joint",action="store_true",help="refine sign-mode parameters using pair and four-leaf moments on the anchor tree")
    parser.add_argument("--anchors",type=int,default=7)
    parser.add_argument("--grid",type=int,default=4)
    parser.add_argument("--on-bounds",type=float,nargs=2,default=(.15,.85))
    parser.add_argument("--switch-bounds",type=float,nargs=2,default=(.15,4.))
    parser.add_argument("--shape-bounds",type=float,nargs=2,default=(.35,5.))
    args=parser.parse_args()
    try:
        args.active_rates=args.active_rates or ("discrete-gamma" if args.process=="reset" else "constant")
        if args.skew_channel and args.model not in nucleotide.NAMED:
            raise ValueError("--skew-channel requires hky85, t92 or tn93")
        if args.fraction_bounds and args.process!="reset":
            raise ValueError("--fraction-bounds requires --process reset")
        if args.joint and args.model!="sign":
            raise ValueError("--joint requires --model sign")
        alpha=args.alphabet.upper()
        if args.model!="sign" and args.positive_states:
            raise ValueError("--positive-states applies to the sign model")
        plus=(args.positive_states or "AG").upper()
        names,data=read_fasta(args.fasta,alpha,complete=False)
        sim,counts,info,clips=readings(data,alpha,args.model,plus,args.skew_channel)
        bounds=[args.on_bounds,args.switch_bounds,args.shape_bounds]
        if args.fraction_bounds:
            bounds.append(args.fraction_bounds)
        clock,pars,loss=fit(sim,args.active_rates,args.categories,args.nodes,bounds,args.grid,args.anchors,args.process)
        if args.joint:
            limits = bounds[1:] if args.process=="reset" else bounds[:len(pars)]
            clock,pars,joint_score = joint_fit(sim,counts,info["signs"],clock,pars,limits,args)
        dist=clock.inverse(sim)
        np.fill_diagonal(dist,0.)
        out={"model":args.model,"process":args.process,"rate_law":args.active_rates,
             "switch_rate_unit":"per unit mean contrast decay", "pair_fit_loss":loss,
             "sites":data.shape[1],"minimum_pair_sites":int(counts[np.triu_indices(len(data),1)].min()),
             "clipped_pairs":clips}
        if args.joint:
            out["initial_pair_fit_loss"]=out.pop("pair_fit_loss")
            out["joint_anchor_rmse"]=joint_score
        if args.process=="on-off":
            out.update(on_fraction=clock.p,off_to_on=clock.k*clock.p,on_to_off=clock.k*(1-clock.p))
            keys=["on_fraction","total_switch","active_shape"]
        else:
            out["reset_rate"]=clock.k
            out["switching_fraction"]=clock.fraction
            keys=["reset_rate","active_shape","switching_fraction"]
            bounds=bounds[1:]
        out["parameters_at_bound"]=[keys[j] for j,x in enumerate(pars) if np.isclose(x,bounds[j],rtol=1e-4).any()]
        if args.active_rates!="constant":
            out["active_shape"]=float(pars[1] if args.process=="reset" else pars[-1])
        if args.active_rates=="discrete-gamma":
            out["categories"]=args.categories
        if args.model=="gtr":
            Q,scale,neg,clipped,check=base_generator(clock,dist,info,counts)
            out.update(additional_mode_check=check,base_generator=Q.tolist(),stationary=info["pi"].tolist(),
                       clipped_modes=clipped,clipped_fluxes=neg,
                       length_unit="expected substitutions per site",
                       expected_substitutions_per_contrast_unit=scale)
        elif args.model in nucleotide.NAMED:
            _, i, j, reduced = info["reference"]
            values = nucleotide.named_channels(reduced, args.model)
            ratios, clips = invert_modes(clock, dist[i,j], values, counts[i,j])
            Q, scale, params = nucleotide.named_generator(ratios, info["pi"], args.model, alpha,
                                                     info.get("channel_index"))
            out.update(base_generator=Q.tolist(), stationary=info["pi"].tolist(),
                       substitution_parameters=params, clipped_modes=clips,
                       length_unit="expected substitutions per site",
                       expected_substitutions_per_contrast_unit=scale)
        elif args.model=="f81":
            pi=info["pi"]
            scale=float(1-pi@pi)
            base=(np.broadcast_to(pi,(len(pi),len(pi)))-np.eye(len(pi)))/scale
            out.update(base_generator=base.tolist(),stationary=pi.tolist(),
                       length_unit="expected substitutions per site",
                       expected_substitutions_per_contrast_unit=scale)
        else:
            scale=1.
            out.update(positive_states=plus,length_unit="mean contrast decay")
        tree,trunc,children=neighbor_joining(scale*dist,names,return_topology=True)
        if args.model=="sign":
            out["four_sign_check"]=quartet_report(clock,info["signs"],tree_metric(children,len(names)),args.anchors)
        if args.model=="f81":
            metric=tree_metric(children,len(names))/scale
            out["three_tip_check"]=triple_report(clock,data,pi,metric,alpha,args.anchors)
        if args.model in (*nucleotide.NAMED, "gtr") and len(alpha)==4:
            metric = tree_metric(children,len(names))/scale
            if args.skew_channel:
                out["reference_contrast"] = ["purine_pyrimidine", "within_purines", "within_pyrimidines"][info["channel_index"]]
                out["three_tip_check"] = triple_report(clock,data,info["pi"],metric,alpha,args.anchors,info["contrast"])
            else:
                out["nucleotide_tripod_check"] = nucleotide_report(clock,data,info["pi"],Q,metric,args.anchors)
            out["alphabet"] = alpha
        out.update(tree=tree,truncated_limbs=trunc)
        print(json.dumps(out,indent=2,allow_nan=False))
    except (ValueError,RuntimeError,FloatingPointError) as exc:
        parser.exit(2,f"calibration failed: {exc}\n")


if __name__=="__main__":
    main()
