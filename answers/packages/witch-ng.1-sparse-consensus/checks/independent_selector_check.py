from itertools import product

def check(flat,n,m):
 w=[flat[i*m:(i+1)*m] for i in range(n)]
 F=[[0]*(m+1) for _ in range(n+1)]
 B=[[1]*(m+1) for _ in range(n+1)]
 E=[]
 for i in range(1,n+1):
  for j in range(1,m+1):
   vals=[F[i-1][j-1]+w[i-1][j-1] if w[i-1][j-1]>0 else -1,F[i-1][j],F[i][j-1]]
   F[i][j]=max(vals);B[i][j]=vals.index(F[i][j])
   if w[i-1][j-1]>0:E.append((i,j,vals[0]))
 for I in range(n+1):
  for J in range(m+1):
   elig=[e for e in E if e[0]<=I and e[1]<=J]
   if not elig: pred=None
   else:
    general=max(elig,key=lambda e:(e[2],-e[0],e[1]))
    boundary=[e for e in elig if e[1]==J and e[2]==general[2]]
    pred=max(boundary,key=lambda e:e[0])[:2] if boundary else general[:2]
   i,j=I,J
   while i and j and B[i][j]!=0:
    if B[i][j]==1:i-=1
    else:j-=1
   actual=(i,j) if i and j else None
   if pred!=actual:raise AssertionError((w,I,J,pred,actual))
 return (n+1)*(m+1)
count=boxes=0
for n,m in [(1,4),(2,3),(3,3)]:
 for flat in product(range(3),repeat=n*m):boxes+=check(flat,n,m);count+=1
print({'matrices':count,'prefix_boxes':boxes,'result':'all exact dense traceback selectors agree'})
