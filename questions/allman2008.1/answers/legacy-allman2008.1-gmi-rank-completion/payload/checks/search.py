from itertools import combinations, product
import random, time, json
random.seed(1931)
points=list(product(range(3),repeat=3))
allowed=[i for i,t in enumerate(points) if t not in [(0,0,0),(2,2,2)]]
flat_indices=[[[points.index(tuple(r if j==mode else (c//3 if j==([k for k in range(3) if k!=mode][0]) else c%3) for j in range(3))) for c in range(9)] for r in range(3)] for mode in range(3)]
core=[1,2,3,4,5,6,7]
pairs=list(combinations(core,2))
def det(x,y,z):
 return x[0]*(y[1]*z[2]-y[2]*z[1])-x[1]*(y[0]*z[2]-y[2]*z[0])+x[2]*(y[0]*z[1]-y[1]*z[0])
def valid(cols):
 for i,j in pairs:
  a,b=cols[i],cols[j]
  cross=(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
  if any(cross):
   return all(sum(x*y for x,y in zip(cross,cols[k]))==0 for k in core)
 return True
def conflict(constraints):
 return any(a*d!=b*c for a,b in constraints for c,d in constraints)
start=time.time();good=0
for trial in range(200000):
 v=[0]*27
 for i in random.sample(allowed,random.randint(4,12)):v[i]=random.choice([1,1,-1,2])
 mats=[]
 for inds in flat_indices:
  cols=[tuple(v[inds[r][c]] for r in range(3)) for c in range(9)]
  if not valid(cols):break
  mats.append(cols)
 else:
  good+=1
  cx=[];cy=[]
  for cols in mats:
   for i,j in pairs:
    a,b=cols[i],cols[j]
    bx=det(cols[0],a,b);ax=det((1,0,0),a,b)
    by=det(cols[8],a,b);ay=det((0,0,1),a,b)
    if ax or bx:cx.append((ax,bx))
    if ay or by:cy.append((ay,by))
  if conflict(cx) or conflict(cy):
   print(json.dumps({'trial':trial,'values':[(points[i],x)for i,x in enumerate(v)if x],'cx':cx,'cy':cy}));break
else:print(json.dumps({'no_conflicting_nondegenerate_completions_found':True,'trials':trial+1,'selected_minor_solutions':good,'seconds':round(time.time()-start,2)}))
