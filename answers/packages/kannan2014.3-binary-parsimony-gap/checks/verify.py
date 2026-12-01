from itertools import product

def d(a,b): return int(a!=b)
def scores(z,p,q,u1,u2,v1,v2,h1,h2):
    c=sum(d(a,b) for a,b in [(z,p),(z,q),(p,0),(q,1),(p,u1),(q,v1),(u1,u2),(v1,v2),(u2,0),(v2,1),(h1,0),(h2,0)])
    pairs=[(d(u1,h1),d(v1,h1)),(d(u2,h2),d(v2,h2))]
    return c+sum(a+b for a,b in pairs),c+sum(min(a,b) for a,b in pairs)
def ladder(r, bits):
    z=bits[0]; p=bits[1:r+2]; q=bits[r+2:2*r+3]
    u=bits[2*r+3:3*r+3]; v=bits[3*r+3:4*r+3]; h=bits[4*r+3:5*r+3]
    c=d(0,p[0])+d(p[0],z)+d(z,q[0])+d(q[0],1)+d(p[-1],0)+d(q[-1],1)
    for i in range(r):
        c+=d(0,p[i+1])+d(p[i+1],u[i])+d(v[i],q[i+1])+d(q[i+1],1)+d(p[i],u[i])+d(q[i],v[i])+d(h[i],0)
    pairs=[(d(u[i],h[i]),d(v[i],h[i])) for i in range(r)]
    return c+sum(a+b for a,b in pairs),c+sum(min(a,b) for a,b in pairs)
if __name__=='__main__':
    vals=[scores(*b) for b in product((0,1),repeat=9)]
    assert min(h for h,s in vals)==2
    assert min(s for h,s in vals)==1
    assert all(h==3 for h,s in vals if s==1)
    assert {s for h,s in vals if h==2}=={2}
    print('512 assignments: H=2, S=1, A=2')
    for r in range(3):
        vals=[ladder(r,b) for b in product((0,1),repeat=5*r+3)]
        assert min(h for h,s in vals)==r+1
        assert min(s for h,s in vals)==1
        assert all(s<=h<=s+r for h,s in vals)
        print('r=',r,'assignments=',len(vals),'H=',r+1,'S=1')
