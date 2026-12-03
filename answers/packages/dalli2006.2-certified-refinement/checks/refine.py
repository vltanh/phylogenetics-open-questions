"""Strict projected-score refinement with certified affine lookback bounds."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product

from radicals import RealScore, ZERO, sqrt_rational


@dataclass(frozen=True)
class Row:
    letters: str
    probabilities: tuple

    @staticmethod
    def from_pairs(letters, pairs=()):
        n = len(letters)
        downstream,upstream = [Fraction(0)]*n,[Fraction(0)]*n
        seen = set()
        for i,j,p in pairs:
            value = Fraction(p)
            if not (0<=i<j<n and 0<value<=1) or (i,j) in seen:
                raise ValueError("use unique positive base pairs with ordered zero-based positions")
            seen.add((i,j))
            downstream[i] += value
            upstream[j] += value
        if any(a+b>1 for a,b in zip(downstream,upstream)):
            raise ValueError("pairing probability mass exceeds one")
        return Row(letters,tuple((a,b,1-a-b) for a,b in zip(downstream,upstream)))


@dataclass(frozen=True)
class Scoring:
    alpha: Fraction = Fraction(7)
    open: Fraction = Fraction(8)
    extend: Fraction = Fraction(1,2)
    free_ends: bool = True
    use_unpaired: bool = False
    substitution: dict | None = None

    def __post_init__(self):
        if min(self.alpha,self.open,self.extend)<0:
            raise ValueError("parameters must be nonnegative")

    def residues(self, a,p,b,q):
        x,y,u = a.probabilities[p]
        z,w,v = b.probabilities[q]
        r,s = a.letters[p],b.letters[q]
        identity = 4 if r==s else int({r,s} in ({"A","G"},{"C","U"}))
        if self.substitution is not None:
            identity = self.substitution.get(tuple(sorted((r,s))),0)
        structure = (sqrt_rational(x*z)+sqrt_rational(y*w)).scale(self.alpha)
        sequence = sqrt_rational(u*v) if self.use_unpaired else RealScore.rational(1)
        return structure+sequence.scale(identity)


def project(alignment, selected):
    return tuple(cols for col in alignment if (cols:=tuple(x for x in col if x[0] in selected)))


def prepare_alignment(rows, aligned):
    if len(rows)!=len(aligned) or len(set(map(len,aligned)))!=1:
        raise ValueError("provide one aligned string per row, with a common width")
    counts=[0]*len(rows)
    alignment=[]
    for letters in zip(*aligned):
        column=[]
        for i,c in enumerate(letters):
            if c=="-":
                continue
            if counts[i]>=len(rows[i].letters) or rows[i].letters[counts[i]]!=c:
                raise ValueError("aligned strings must recover each input row")
            column.append((i,counts[i]))
            counts[i]+=1
        if not column:
            raise ValueError("remove all-gap columns before refinement")
        alignment.append(tuple(column))
    if counts!=[len(row.letters) for row in rows]:
        raise ValueError("aligned strings must recover each input row")
    return tuple(alignment)


def projected_score(rows, alignment, scoring, pairs=None):
    """Literal affine objective after independently projecting each scored pair."""
    total=ZERO
    if pairs is None:
        pairs=combinations(range(len(rows)),2)
    for a,b in pairs:
        ca=cb=0
        last=0
        gaps=Fraction(0)
        for column in project(alignment,{a,b}):
            if len(column)==2:
                total=total+scoring.residues(rows[a],ca,rows[b],cb)
                ca+=1
                cb+=1
                last=0
            elif column[0][0]==a:
                if not(scoring.free_ends and cb in (0,len(rows[b].letters))):
                    gaps+=scoring.extend+(scoring.open if last!=1 else 0)
                ca+=1
                last=1
            else:
                if not(scoring.free_ends and ca in (0,len(rows[a].letters))):
                    gaps+=scoring.extend+(scoring.open if last!=2 else 0)
                cb+=1
                last=2
        total=total-RealScore.rational(gaps)
    return total


def prefix_tables(columns, members):
    consumed=[dict.fromkeys(members,0)]
    last_seen=[dict.fromkeys(members,0)]
    for i,column in enumerate(columns,1):
        old_consumed,old_seen=consumed[-1].copy(),last_seen[-1].copy()
        for row in column:
            old_consumed[row]+=1
            old_seen[row]=i
        consumed.append(old_consumed)
        last_seen.append(old_seen)
    return consumed,last_seen


class Problem:
    def __init__(self, rows, alignment, scoring, selected):
        self.rows=tuple(rows)
        self.scoring=scoring
        self.left=frozenset(selected)
        self.right=frozenset(range(len(rows)))-self.left
        if not self.left or not self.right or len(self.left)+len(self.right)!=len(rows):
            raise ValueError("split must be a proper nonempty subset of row ids")
        self.pairs=tuple(sorted((a,b)) for a,b in product(self.left,self.right))
        self.first=tuple(map(dict,project(alignment,self.left)))
        self.second=tuple(map(dict,project(alignment,self.right)))
        self.a,self.b=len(self.first),len(self.second)
        self.count_l,self.last_l=prefix_tables(self.first,self.left)
        self.count_r,self.last_r=prefix_tables(self.second,self.right)
        self.events={}

    def cell(self,i,j,move):
        return (self.first[i] if move!=2 else {},self.second[j] if move!=1 else {})

    def is_charged(self,row,count):
        return not(self.scoring.free_ends and count in (0,len(self.rows[row].letters)))

    def event(self,i,j,move):
        key=(i,j,move)
        if key not in self.events:
            x,y=self.cell(i,j,move)
            same=ZERO
            for (a,p),(b,q) in product(x.items(),y.items()):
                same=same+self.scoring.residues(self.rows[a],p,self.rows[b],q)
            gaps_left=[(a,b,1) for a,b in product(x,self.right-y.keys())
                       if self.is_charged(b,self.count_r[j][b])]
            gaps_right=[(a,b,2) for a,b in product(self.left-x.keys(),y)
                        if self.is_charged(a,self.count_l[i][a])]
            charged=tuple(gaps_left+gaps_right)
            base=same-RealScore.rational(len(charged)*self.scoring.extend)
            self.events[key]=base,charged
        return self.events[key]

    def recent(self,i,j,history):
        ages={}
        for age,move in enumerate(reversed(history)):
            i-=move!=2
            j-=move!=1
            for column in self.cell(i,j,move):
                for row in column:
                    ages.setdefault(row,age)
        return ages

    def interval(self,i,j,move,history):
        baseline,charged=self.event(i,j,move)
        if not self.scoring.open or not charged:
            return baseline,baseline
        ages=self.recent(i,j,history)
        forced=uncertain=0
        for a,b,side in charged:
            if a in ages or b in ages:
                aa,bb=ages.get(a,len(history)),ages.get(b,len(history))
                last=0 if aa==bb else (1 if aa<bb else 2)
            else:
                had_a,had_b=bool(self.count_l[i][a]),bool(self.count_r[j][b])
                if had_a and had_b:
                    uncertain+=1
                    continue
                last=1 if had_a else (2 if had_b else 0)
            forced+=last!=side
        high=baseline-RealScore.rational(self.scoring.open*forced)
        low=high-RealScore.rational(self.scoring.open*uncertain)
        return low,high

    def exact_depth(self):
        """Minimum depth that resolves every positive affine opening event."""
        if not self.scoring.open:
            return 0

        def moving(columns,last):
            return max((i-last[i][r] for i,col in enumerate(columns)
                        for r in col if last[i][r]),default=None)

        def stationary(count,last):
            return max((i-latest for i,row_latest in enumerate(last)
                        for r,latest in row_latest.items()
                        if latest and self.is_charged(r,count[i][r])),default=None)

        left_moves=moving(self.first,self.last_l)
        right_moves=moving(self.second,self.last_r)
        left_waits=stationary(self.count_l,self.last_l)
        right_waits=stationary(self.count_r,self.last_r)
        return max((m+w+1 for m,w in ((left_moves,right_waits),(right_moves,left_waits))
                    if m is not None and w is not None),default=0)

    def optimize(self,depth,upper=True):
        if depth<0:
            raise ValueError("lookback depth must be nonnegative")
        table={(0,0):{():ZERO}}
        traceback={}
        for i,j in product(range(self.a+1),range(self.b+1)):
            for history,value in table[i,j].items():
                for move,di,dj in ((0,1,1),(1,1,0),(2,0,1)):
                    if i+di>self.a or j+dj>self.b:
                        continue
                    next_pos=(i+di,j+dj)
                    next_history=(*history,move)[-depth:] if depth else ()
                    total=value+self.interval(i,j,move,history)[int(upper)]
                    candidates=table.setdefault(next_pos,{})
                    if next_history not in candidates or candidates[next_history]<total:
                        candidates[next_history]=total
                        traceback[next_pos,next_history]=(move,(i,j),history)
        pos=(self.a,self.b)
        recent,value=max(table[pos].items(),key=lambda item:item[1])
        path=[]
        while pos!=(0,0):
            move,pos,recent=traceback[pos,recent]
            path.append(move)
        return value,tuple(reversed(path))

    def recover(self,path):
        i=j=0
        columns=[]
        for move in path:
            x,y=self.cell(i,j,move)
            columns.append(tuple(sorted((*x.items(),*y.items()))))
            i+=move!=2
            j+=move!=1
        return tuple(columns)


@dataclass(frozen=True)
class SplitReport:
    rows: tuple
    depth: int
    exact_depth: int
    upper_gain: RealScore


def refine(rows, alignment, scoring, splits=None, depths=(0,1,2,4)):
    """Strictly ascend the fixed score. A final sweep certifies remaining gains."""
    if splits is None:
        splits=[{i} for i in range(len(rows))] if len(rows)>1 else []
    splits=tuple(frozenset(side) for side in splits)
    if not depths or any(depth<0 for depth in depths):
        raise ValueError("provide nonnegative lookback depths")
    changes=[]
    while True:
        certificates=[]
        for split in splits:
            problem=Problem(rows,alignment,scoring,split)
            baseline=projected_score(rows,alignment,scoring,problem.pairs)
            cutoff=problem.exact_depth()
            for depth in sorted({min(k,cutoff) for k in depths}):
                upper,path=problem.optimize(depth)
                candidate=problem.recover(path)
                actual=projected_score(rows,candidate,scoring,problem.pairs)
                if baseline<actual:
                    changes.append((tuple(sorted(split)),actual-baseline))
                    alignment=candidate
                    break
                if not baseline<upper:
                    break
            if baseline<actual:
                break
            certificates.append(SplitReport(tuple(sorted(split)),depth,cutoff,upper-baseline))
        else:
            return alignment,tuple(changes),tuple(certificates)
