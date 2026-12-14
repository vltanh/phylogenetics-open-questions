"""Exact probability coordinates and membership certificates, standard library only."""
from fractions import Fraction as F
from itertools import permutations
from math import log

PAIR_NAMES=[('ab','de'),('ab','ce'),('ab','cd'),('ac','de'),('ac','be'),
 ('ac','bd'),('ad','ce'),('ad','be'),('ad','bc'),('ae','cd'),
 ('ae','bd'),('ae','bc'),('bc','de'),('bd','ce'),('be','cd')]
TOPOLOGIES=tuple(tuple(sorted(sum(1<<('abcde'.index(c)) for c in s) for s in pair)) for pair in PAIR_NAMES)
INDEX={s:i for i,s in enumerate(TOPOLOGIES)}
SHAPES={'balanced':(((0,1),2),(3,4)),
 'caterpillar':((((0,1),2),3),4),'pseudo':(((0,1),(3,4)),2)}

def encode(shape,d):
    x=d['x'];m=d['m']
    if shape=='balanced':
        r,n=d['r'],d['n']
        a=1-2*x/3-2*r/3+m/3+n/15;b=r/3-m/6-n/10
        c=x/3-m/3+n/15;e=m/6-n/10;f=n/15
        return (a,b,b,c,e,e,f,f,e,f,f,e,c,f,f)
    y,p=d['y'],d['p']
    if shape=='caterpillar':
        n=d['n'];a=1-2*x/3-2*y/3+m/3+n/18+p/90
        b=y/3-m/6-n/9+p/90;c=y/3-m/6-n/18-2*p/45
        e=x/3-m/3+n/18+p/90;f=m/6-n/9+p/90
        g=m/6-n/18-2*p/45;h=n/18+p/90
        return (a,b,c,e,f,g,h,h,g,h,h,f,e,h,h)
    if shape=='pseudo':
        a=1-2*x/3-2*y/3+4*m/9-2*p/45
        b=y/3-5*m/18+p/90;c=x/3-5*m/18+p/90
        e=m/18+p/90;f=m/9-2*p/45
        return (a,b,b,c,e,e,e,f,e,e,f,e,c,e,e)
    raise ValueError('unknown shape')

def decode(shape,u):
    if shape=='balanced':
        return dict(x=3*u[3]+6*u[4]+6*u[6],r=3*u[1]+3*u[4]+9*u[6],
          m=6*u[4]+9*u[6],n=15*u[6])
    if shape=='caterpillar':
        return dict(x=3*u[3]+3*u[4]+3*u[5]+6*u[6],y=3*u[1]+3*u[5]+9*u[6],
          m=3*u[4]+3*u[5]+9*u[6],n=3*u[5]-3*u[4]+15*u[6],p=15*u[4]-15*u[5]+15*u[6])
    if shape=='pseudo':
        return dict(x=3*u[3]+9*u[4]+3*u[7],y=3*u[1]+9*u[4]+3*u[7],
          m=12*u[4]+3*u[7],p=30*u[4]-15*u[7])
    raise ValueError('unknown shape')

def coordinates(shape,x,y,z):
    # Here z is exp(-z_length) in all three cases.
    x,y,z=map(F,(x,y,z))
    if shape=='balanced':return dict(x=x,r=y*z,m=x*y*z,n=x*y**3*z)
    if shape=='caterpillar':return dict(x=x,y=y,m=x*y,n=x*y**3,p=x*y**3*z**6)
    if shape=='pseudo':return dict(x=x,y=y,m=x*y,p=x*y*z**6)
    raise ValueError('unknown shape')

def forward(shape,x,y,z):return encode(shape,coordinates(shape,x,y,z))

def root_interval(value,degree,bits=96):
    """Enclose the nonnegative degree-th root of a rational in [0,1]."""
    if not 0<=value<=1:raise ValueError('root argument outside [0,1]')
    if value in (0,1):return [value,value]
    lo,hi=F(0),F(1)
    for _ in range(bits):
        mid=(lo+hi)/2
        if mid**degree<=value:lo=mid
        else:hi=mid
    assert lo**degree<=value<=hi**degree
    return [lo,hi]

def classify(shape,u,domain='closed',bits=96):
    if len(u)!=15:raise ValueError('exactly fifteen probabilities are required')
    if domain not in ('closed','finite','positive'):raise ValueError('unknown domain')
    u=tuple(map(F,u));d=decode(shape,u);out=[]
    def equal(name,a,b):
        if a!=b:out.append(dict(condition=name,relation='=',left=str(a),right=str(b)))
    def lower(name,a,b,strict=False):
        if not (a<b if strict else a<=b):
            out.append(dict(condition=name,relation='<' if strict else '<=',left=str(a),right=str(b)))
    for i,(a,b) in enumerate(zip(u,encode(shape,d)),1):equal('affine_hull_u'+str(i),a,b)
    names=('x','r') if shape=='balanced' else ('x','y')
    for name in names:
        lower(name+'_lower',F(0),d[name],domain!='closed')
        lower(name+'_upper',d[name],F(1),domain=='positive')
    if shape=='balanced':
        equal('nonlinear_m_equals_xr',d['m'],d['x']*d['r'])
        lower('physical_lower',d['x']*d['r']**3,d['n'],domain=='positive')
        lower('physical_upper',d['n'],d['x']*d['r'],domain=='positive')
    else:
        equal('nonlinear_m_equals_xy',d['m'],d['x']*d['y'])
        if shape=='caterpillar':equal('nonlinear_n_equals_my2',d['n'],d['m']*d['y']**2)
        lower('p_lower',F(0),d['p'],domain!='closed')
        lower('p_upper',d['p'],d['n'] if shape=='caterpillar' else d['m'],domain=='positive')
    result=dict(shape=shape,domain=domain,status='outside_exact_model' if out else 'in_model',
      coordinates={k:str(v) for k,v in d.items()},violations=out)
    if out:return result
    assert sum(u)==1 and min(u)>=0
    if shape=='balanced':
        if d['m']==0:
            result['fibre']=dict(x=str(d['x']),yz=str(d['r']),description='all y,z in [0,1] with y*z=yz')
            return result
        squares=dict(y=d['n']/d['m'],z=d['r']**2*d['m']/d['n'])
        intervals=dict(x=[d['x'],d['x']],**{k:root_interval(v,2,bits) for k,v in squares.items()})
        result['exact_powers']={k+'_squared':str(v) for k,v in squares.items()}
    else:
        denominator=d['n'] if shape=='caterpillar' else d['m']
        if denominator==0:
            result['fibre']=dict(x=str(d['x']),y=str(d['y']),z='[0,1]')
            return result
        power=d['p']/denominator
        result['exact_powers']={'z_sixth':str(power)}
        intervals=dict(x=[d['x'],d['x']],y=[d['y'],d['y']],z=root_interval(power,6,bits))
    result['survival_intervals']={k:list(map(str,v)) for k,v in intervals.items()}
    def length(q):
        return 'infinity' if not q else log(q.denominator)-log(q.numerator)
    result['approximate_lengths']={k:length((v[0]+v[1])/2) for k,v in intervals.items()}
    result['length_note']='Floating-point logarithms are approximate. The survival intervals are certified.'
    return result

def canonical(t):
    return t if isinstance(t,int) else tuple(sorted((canonical(t[0]),canonical(t[1])),key=repr))

def relabel_tree(t,perm):
    return perm[t] if isinstance(t,int) else (relabel_tree(t[0],perm),relabel_tree(t[1],perm))

def relabel_mask(mask,perm):return sum(1<<perm[i] for i in range(5) if mask>>i&1)

def candidate_models(u,domain='closed',bits=96):
    seen=set();fits=[]
    for shape,tree in SHAPES.items():
      for perm in permutations(range(5)):
        key=canonical(relabel_tree(tree,perm))
        if key in seen:continue
        seen.add(key)
        v=tuple(u[INDEX[tuple(sorted(relabel_mask(m,perm) for m in pair))]] for pair in TOPOLOGIES)
        result=classify(shape,v,domain,bits)
        if result['status']=='in_model':
            result['canonical_to_observed']=list(perm)
            result['rooted_tree']=repr(key)
            fits.append(result)
    assert len(seen)==105
    return fits
