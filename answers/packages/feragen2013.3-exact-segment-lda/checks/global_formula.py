#!/usr/bin/env python3
"""Compile global polyhedral CAT(0) PCA/LDA to first-order real arithmetic.

This is a formula compiler, not a bundled quantifier-elimination engine.
The input complex must satisfy the geometric hypotheses in the paper.
No bounding box or finite endpoint library is introduced.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q
import argparse
import json
from pathlib import Path


@dataclass(frozen=True)
class Term:
    op: str
    args: tuple = ()

    def __add__(self, other): return add(self, term(other))
    def __radd__(self, other): return add(term(other), self)
    def __neg__(self): return mul(term(-1), self)
    def __sub__(self, other): return self + -term(other)
    def __rsub__(self, other): return term(other) + -self
    def __mul__(self, other): return mul(self, term(other))
    def __rmul__(self, other): return mul(term(other), self)
    def sq(self): return mul(self, self)

    def variables(self):
        if self.op == 'var': return {self.args[0]}
        if self.op == 'const': return set()
        return set().union(*(a.variables() for a in self.args))

    def degree(self):
        if self.op == 'var': return 1
        if self.op == 'const': return 0
        ds = [a.degree() for a in self.args]
        return max(ds, default=0) if self.op == 'add' else sum(ds)

    def evaluate(self, env):
        if self.op == 'var': return Q(env[self.args[0]])
        if self.op == 'const': return self.args[0]
        a, b = [x.evaluate(env) for x in self.args]
        return a+b if self.op == 'add' else a*b

    def render(self):
        if self.op == 'var': return self.args[0]
        if self.op == 'const':
            v = self.args[0]
            return str(v.numerator) if v.denominator == 1 else f'({v.numerator}/{v.denominator})'
        return '(' + ('+' if self.op == 'add' else '*').join(a.render() for a in self.args) + ')'


def term(x):
    if isinstance(x, Term): return x
    if isinstance(x, float): raise TypeError('Use integers or rational strings, not floats')
    return Term('const', (Q(x),))


def variable(name): return Term('var', (name,))


def sum_terms(xs):
    """Balance arithmetic trees so sample size does not create linear recursion depth."""
    xs=list(xs)
    if not xs: return term(0)
    while len(xs)>1:
        xs=[xs[i]+xs[i+1] if i+1<len(xs) else xs[i] for i in range(0,len(xs),2)]
    return xs[0]


def add(a, b):
    if a == term(0): return b
    if b == term(0): return a
    if a.op == b.op == 'const': return term(a.args[0]+b.args[0])
    return Term('add', (a,b))


def mul(a, b):
    if a == term(0) or b == term(0): return term(0)
    if a == term(1): return b
    if b == term(1): return a
    if a.op == b.op == 'const': return term(a.args[0]*b.args[0])
    return Term('mul', (a,b))


@dataclass(frozen=True)
class Formula:
    op: str
    args: tuple = ()

    def variables(self):
        if self.op in ('true','false'): return set()
        if self.op in ('eq','le','lt'):
            return self.args[0].variables() | self.args[1].variables()
        if self.op in ('ex','all'):
            return self.args[1].variables() - set(self.args[0])
        return set().union(*(a.variables() for a in self.args))

    def bound_names(self):
        if self.op in ('true','false','eq','le','lt'): return []
        if self.op in ('ex','all'):
            return list(self.args[0]) + self.args[1].bound_names()
        return [x for a in self.args for x in a.bound_names()]

    def atoms(self):
        if self.op in ('eq','le','lt'): return [self]
        if self.op in ('true','false'): return []
        if self.op in ('ex','all'): return self.args[1].atoms()
        return [x for a in self.args for x in a.atoms()]

    def evaluate(self, env, domain=None):
        """Exact matrix evaluation; finite-domain quantifiers are for logic regressions only."""
        if self.op == 'true': return True
        if self.op == 'false': return False
        if self.op in ('eq','le','lt'):
            a,b = (x.evaluate(env) for x in self.args)
            return a == b if self.op == 'eq' else a <= b if self.op == 'le' else a < b
        if self.op == 'not': return not self.args[0].evaluate(env,domain)
        if self.op == 'and': return all(a.evaluate(env,domain) for a in self.args)
        if self.op == 'or': return any(a.evaluate(env,domain) for a in self.args)
        if domain is None: raise ValueError('A QE backend is required for real quantifiers')
        from itertools import product
        vals = (self.args[1].evaluate(dict(env,**dict(zip(self.args[0],xs))),domain)
                for xs in product(domain,repeat=len(self.args[0])))
        return any(vals) if self.op == 'ex' else all(vals)

    def render(self, language='redlog'):
        if self.op in ('true','false'):
            return self.op.capitalize() if language == 'wolfram' else self.op
        if self.op in ('eq','le','lt'):
            op = {'eq':'==' if language == 'wolfram' else '=', 'le':'<=','lt':'<'}[self.op]
            return '('+self.args[0].render()+op+self.args[1].render()+')'
        if self.op in ('ex','all'):
            vs,body = self.args
            if language == 'wolfram':
                return ('Exists' if self.op == 'ex' else 'ForAll')+'[{'+','.join(vs)+'},'+body.render(language)+']'
            return self.op+'({'+','.join(vs)+'},'+body.render(language)+')'
        if self.op == 'not':
            return ('Not['+self.args[0].render(language)+']') if language == 'wolfram' else '(not '+self.args[0].render(language)+')'
        op = (' && ' if self.op == 'and' else ' || ') if language == 'wolfram' else (' and ' if self.op == 'and' else ' or ')
        return '('+op.join(a.render(language) for a in self.args)+')'


def atom(op,a,b): return Formula(op,(term(a),term(b)))
def eq(a,b): return atom('eq',a,b)
def le(a,b): return atom('le',a,b)
def lt(a,b): return atom('lt',a,b)
def Not(f): return Formula('not',(f,))
def And(*fs): return Formula('and',tuple(fs)) if fs else Formula('true')
def Or(*fs): return Formula('or',tuple(fs)) if fs else Formula('false')
def Implies(a,b): return Or(Not(a),b)
def Ex(vs,f): return Formula('ex',(tuple(v.args[0] if isinstance(v,Term) else v for v in vs),f)) if vs else f
def All(vs,f): return Formula('all',(tuple(v.args[0] if isinstance(v,Term) else v for v in vs),f)) if vs else f


def prenex(f):
    """Move independent prefixes out, merging by quantifier kind.

    Bound variables must be globally fresh. Interleaving preserves each child's
    prefix order; fresh variables are absent from every other child's matrix.
    This avoids adding one alternation per observation.
    """
    if f.op in ('true','false','eq','le','lt'): return [],f
    if f.op in ('ex','all'):
        ps,m = prenex(f.args[1])
        return merge_adjacent([(f.op,list(f.args[0]))]+ps),m
    if f.op == 'not':
        ps,m = prenex(f.args[0])
        return [('all' if q == 'ex' else 'ex',vs) for q,vs in ps],Not(m)
    children = [prenex(a) for a in f.args]
    slots = []
    for ps,_ in children:
        pos = 0
        for q,vs in ps:
            while pos < len(slots) and slots[pos][0] != q: pos += 1
            if pos == len(slots): slots.append((q,[]))
            slots[pos][1].extend(vs)
            pos += 1
    return merge_adjacent(slots),Formula(f.op,tuple(m for _,m in children))


def merge_adjacent(prefix):
    out=[]
    for q,vs in prefix:
        if not vs: continue
        if out and out[-1][0] == q: out[-1][1].extend(vs)
        else: out.append((q,list(vs)))
    return out


def assemble(prefix,matrix):
    for q,vs in reversed(prefix): matrix = Formula(q,(tuple(vs),matrix))
    return matrix


class Compiler:
    def __init__(self, instance):
        self.d = instance['dimension']
        self.cells = instance['cells']
        if not isinstance(self.d,int) or self.d < 1 or not self.cells:
            raise ValueError('Require positive dimension and at least one cell')
        for cell in self.cells:
            if set(cell)-{'eq','ge'}: raise ValueError('Cell keys are eq and ge')
            for rows in cell.values():
                for row in rows:
                    if len(row) != self.d+1: raise ValueError('Each row is [a1,...,ad,b], meaning a.x-b')
                    for c in row: term(c)
        self.K = 2*len(self.cells)
        self.serial = 0

    def fresh(self):
        self.serial += 1
        return variable('v'+str(self.serial))

    def vector(self): return [self.fresh() for _ in range(self.d)]

    def affine(self,row,x): return sum_terms(term(c)*v for c,v in zip(row[:-1],x))-term(row[-1])

    def path_payload(self,p,q,length):
        vertices = [p]+[self.vector() for _ in range(self.K-1)]+[q]
        lengths = [self.fresh() for _ in range(self.K)]
        selectors = [[self.fresh() for _ in self.cells] for _ in range(self.K)]
        conditions = [eq(sum_terms(lengths),length)]
        for k in range(self.K):
            conditions += [le(0,lengths[k]),eq(lengths[k].sq(),
                sum_terms((a-b).sq() for a,b in zip(vertices[k],vertices[k+1]))),
                eq(sum_terms(selectors[k]),1)]
            for j,cell in enumerate(self.cells):
                s=selectors[k][j]
                conditions.append(eq(s*(s-1),0))
                for point in (vertices[k],vertices[k+1]):
                    conditions += [eq(s*self.affine(row,point),0) for row in cell.get('eq',[])]
                    conditions += [le(0,s*self.affine(row,point)) for row in cell.get('ge',[])]
        variables = [v for row in vertices[1:-1] for v in row]+lengths+[v for row in selectors for v in row]
        return variables,And(*conditions),{'vertices':vertices,'lengths':lengths,'selectors':selectors}

    def path(self,p,q,length):
        vs,m,_ = self.path_payload(p,q,length)
        return Ex(vs,m)

    def distance(self,p,q,length):
        alternative=self.fresh()
        return And(self.path(p,q,length),All([alternative],
            Implies(self.path(p,q,alternative),le(length,alternative))))

    def projection_coordinate(self,a,b,x,t):
        z=self.vector()
        total,u,r=[self.fresh() for _ in range(3)]
        good=And(self.distance(a,b,total),self.distance(a,z,t),
            self.distance(z,b,u),self.distance(x,z,r),eq(t+u,total))
        w=self.vector()
        e,f,h=[self.fresh() for _ in range(3)]
        better=Ex(w+[e,f,h],And(self.distance(a,w,e),self.distance(w,b,f),
            self.distance(x,w,h),eq(e+f,total),lt(h,r)))
        return Ex(z+[total,u,r],And(good,Not(better)))

    def samples(self,rows):
        if not rows or any(len(row)!=self.d for row in rows):
            raise ValueError('Each class must be nonempty and dimensionally consistent')
        points=[[term(x) for x in row] for row in rows]
        for x in points:
            if not any(all(self.affine(row,x).evaluate({})==0 for row in cell.get('eq',[]))
                       and all(self.affine(row,x).evaluate({})>=0 for row in cell.get('ge',[]))
                       for cell in self.cells):
                raise ValueError('An input observation is outside the listed complex')
        return points

    def lda(self,A,B,free_endpoints=False):
        A,B=self.samples(A),self.samples(B)
        a,b=self.vector(),self.vector()
        ta=[self.fresh() for _ in A]; tb=[self.fresh() for _ in B]
        ma=sum_terms(ta)*Q(1,len(A)); mb=sum_terms(tb)*Q(1,len(B))
        D=sum_terms((t-ma).sq() for t in ta)+sum_terms((t-mb).sq() for t in tb)
        N=(ma-mb).sq(); score=variable('sc')
        body=And(*(self.projection_coordinate(a,b,x,t) for x,t in zip(A+B,ta+tb)),
                 lt(0,D),eq(score*D,N))
        return Ex(ta+tb if free_endpoints else a+b+ta+tb,body),a+b

    def pca(self,X,free_endpoints=False):
        X=self.samples(X); a,b=self.vector(),self.vector(); points=[]; distances=[]; formulas=[]
        for x in X:
            z=self.vector(); total,t,u,r=[self.fresh() for _ in range(4)]
            points+=z+[total,t,u,r]; distances.append(r)
            formulas += [self.distance(a,b,total),self.distance(a,z,t),
                self.distance(z,b,u),self.distance(x,z,r),eq(t+u,total)]
        # Feasibility below a threshold does not require asserting projections:
        # replacing these points by their projections only decreases the loss.
        formulas.append(le(sum_terms(r.sq() for r in distances),variable('sc')))
        return Ex(points if free_endpoints else a+b+points,And(*formulas)),a+b


def stats(f):
    bound=f.bound_names()
    if len(bound)!=len(set(bound)): raise AssertionError('Bound variables are not globally fresh')
    ps,m=prenex(f)
    return {'free_variables':sorted(f.variables()),'quantifier_prefix':[q for q,_ in ps],
        'block_sizes':[len(vs) for _,vs in ps], 'bound_variables':len(bound),
        'atoms':len(m.atoms()),'maximum_degree':max((max(t.degree() for t in a.args) for a in m.atoms()),default=0)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('--objective',choices=['lda','pca'],default='lda')
    parser.add_argument('--format',choices=['redlog','wolfram','stats'],default='stats')
    parser.add_argument('--free-endpoints',action='store_true')
    parser.add_argument('--output',type=Path)
    args=parser.parse_args(); data=json.loads(args.input.read_text()); c=Compiler(data)
    f,endpoints=c.lda(data['A'],data['B'],args.free_endpoints) if args.objective=='lda' else c.pca(data['X'],args.free_endpoints)
    metadata=stats(f); ps,m=prenex(f); f=assemble(ps,m)
    if args.format=='stats': output=json.dumps(metadata,indent=2)+'\n'
    elif args.format=='redlog':
        output='% Generated exact formula; external QE execution is required.\nload_package redlog;\nrlset ofsf;\non rlqefb;\n'
        output+='scoregraph := '+f.render()+';\nscoreset := rlqe scoregraph;\n'
        if not args.free_endpoints and args.objective=='lda':
            output+='domainstatus := rlqe ex(sc,scoreset);\n'
            output+='unboundedstatus := rlqe all(bound,ex(sc,scoreset and sc>bound));\n'
            output+='supgraph := rlqe (all(sc,scoreset impl sc<=sup) and all(tol,tol>0 impl ex(sc,scoreset and sup-tol<sc)));\n'
            output+='attainstatus := rlqe ex(sup,supgraph and sub(sc=sup,scoreset));\n'
        elif not args.free_endpoints:
            output+='infgraph := rlqe (all(sc,scoreset impl inf<=sc) and all(tol,tol>0 impl ex(sc,scoreset and sc<inf+tol)));\n'
    else:
        output='(* Generated exact formula; external QE execution is required. *)\n'
        output+='scoregraph = '+f.render('wolfram')+';\nscoreset = Reduce[scoregraph, {'+','.join(sorted(f.variables()))+'}, Reals];\n'
        if args.free_endpoints:
            output+='(* Substitute a certified optimal sc before requesting an endpoint sample. *)\n'
            output+='endpointVariables = {'+','.join(v.args[0] for v in endpoints)+'};\n'
        elif args.objective=='lda':
            output+='domainstatus = Resolve[Exists[sc,scoreset],Reals];\n'
            output+='unboundedstatus = Resolve[ForAll[bound,Exists[sc,scoreset && sc>bound]],Reals];\n'
            output+='supgraph = Reduce[ForAll[sc,Implies[scoreset,sc<=sup]] && ForAll[tol,Implies[tol>0,Exists[sc,scoreset && sup-tol<sc]]],sup,Reals];\n'
            output+='attainstatus = Resolve[Exists[sup,supgraph && (scoreset /. sc->sup)],Reals];\n'
        elif not args.free_endpoints:
            output+='infgraph = Reduce[ForAll[sc,Implies[scoreset,inf<=sc]] && ForAll[tol,Implies[tol>0,Exists[sc,scoreset && sc<inf+tol]]],inf,Reals];\n'
    if args.output: args.output.write_text(output)
    else: print(output,end='')


if __name__=='__main__': main()
