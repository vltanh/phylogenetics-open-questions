#!/usr/bin/env python3
"""Construct a finite positive-length UMDC inconsistency witness for any n>=6 shape.

Input: a rooted binary Newick topology with unique labels. Existing branch lengths
are ignored: this is a constructive existence certificate, not a test for bias at
the supplied lengths. Uses only the Python standard library.
"""
import argparse
from fractions import Fraction
import json
from math import exp, log
import re


def leaf(t): return not isinstance(t, tuple)
def node(a, b): return tuple(sorted((a, b), key=repr))
def tips(t): return 1 if leaf(t) else tips(t[0]) + tips(t[1])
def height(t): return 0 if leaf(t) else 1 + max(height(t[0]), height(t[1]))
def labels(t): return (t,) if leaf(t) else labels(t[0]) + labels(t[1])
def core_c(a,b,c,d,e): return node(node(node(node(a,b),c),d),e)
def core_p(a,b,c,d,e): return node(node(node(a,b),node(d,e)),c)
def core_b(a,b,c,d,e): return node(node(node(a,b),c),node(d,e))


def extract(t):
    """Return kind and a partition into five literal pendant subtrees."""
    if tips(t) < 6:
        raise ValueError('The universal construction requires at least six taxa.')
    if height(t) >= 4:
        def path(s, depth):
            if depth == 0: return [s]
            a,b=s
            if height(a) < height(b): a,b=b,a
            return path(a, depth-1)+[b]
        blocks=path(t,4)
        assert core_c(*blocks)==t
        return 'caterpillar',blocks
    a,b=t
    if tips(a) < 3: a,b=b,a
    assert tips(a)>=3 and tips(b)>=2
    ab,c=a
    if leaf(ab): ab,c=c,ab
    aa,bb=ab;dd,ee=b
    blocks=[aa,bb,c,dd,ee]
    assert core_b(*blocks)==t
    return 'balanced',blocks


def parse_newick(text):
    tokens=re.findall(r"'(?:[^']|'')*'|[^\s(),:;]+|[(),:;]",text)
    at=0
    def subtree():
        nonlocal at
        if at>=len(tokens): raise ValueError('Incomplete Newick tree.')
        if tokens[at]=='(':
            at+=1;a=subtree()
            if at>=len(tokens) or tokens[at]!=',': raise ValueError('Expected a binary split.')
            at+=1;b=subtree()
            if at>=len(tokens) or tokens[at]!=')': raise ValueError('Expected a closing parenthesis; polytomies are unsupported.')
            at+=1;t=node(a,b)
            if at<len(tokens) and tokens[at] not in ',):;': at+=1
        else:
            token=tokens[at];at+=1
            if token in ',):;': raise ValueError('Expected a leaf label.')
            if token.startswith("'"):
                if not re.fullmatch(r"'(?:[^']|'')*'",token):
                    raise ValueError('Unterminated or invalid quoted leaf label.')
                t=token[1:-1].replace("''", "'")
            else:
                t=token
            if not t: raise ValueError('Leaf labels must be nonempty.')
        if at<len(tokens) and tokens[at]==':':
            at+=1
            if at>=len(tokens): raise ValueError('Missing branch length.')
            float(tokens[at]);at+=1
        return t
    tree=subtree()
    if at<len(tokens) and tokens[at]==';':at+=1
    if at!=len(tokens):raise ValueError('Unexpected text after Newick tree.')
    names=labels(tree)
    if len(set(names))!=len(names):raise ValueError('Leaf labels must be unique.')
    return tree


def newick(t, edge_lengths=None, root=True):
    if leaf(t):
        s=str(t)
        if re.search(r"[\s(),:;'\[\]]",s):s="'"+s.replace("'","''")+"'"
    else:s='('+','.join(newick(x,edge_lengths,False) for x in t)+')'
    if edge_lengths is not None and not root:s+=':'+format(edge_lengths[frozenset(labels(t))],'.14g')
    return s+(';' if root else '')


def unrooted_splits(t):
    whole=frozenset(labels(t));result=set()
    def visit(x):
        if leaf(x):return frozenset([x])
        c=visit(x[0])|visit(x[1]);other=whole-c
        if len(c)>1 and len(other)>1:result.add(frozenset([c,other]))
        return c
    visit(t);return result


def construct(t):
    kind,blocks=extract(t);n=tips(t)
    delta=Fraction(107,5120) if kind=='caterpillar' else Fraction(103,480)
    budget=(2 if kind=='caterpillar' else 1)*(n-2)
    r=sum(not leaf(b) for b in blocks)
    threshold=log(6*r*(float(delta)+budget)/float(delta))
    stem=threshold+1
    block_roots={b for b in blocks if not leaf(b)}
    lengths={};parents={}
    def assign(x,depth,inside=False):
        if leaf(x):return
        child_inside=inside or x in block_roots
        for y in x:
            c=frozenset(labels(y))
            if leaf(y):parents[c]=depth
            else:
                length=stem if y in block_roots else (1.0 if child_inside else log(2))
                lengths[c]=length;assign(y,depth+length,child_inside)
    assign(t,0)
    total_height=max(parents.values())+1
    for c,d in parents.items():lengths[c]=total_height-d
    wrong=core_p(*blocks)
    assert unrooted_splits(t)==unrooted_splits(wrong)
    assert all(x>0 for x in lengths.values())
    failure=3*r*exp(-stem)
    margin=float(delta)-(float(delta)+budget)*failure
    assert margin>=float(delta)/2
    return {
        'taxa':n,'core':kind,'block_taxa':[sorted(labels(b),key=str) for b in blocks],
        'block_sizes':[tips(b) for b in blocks],
        'true_topology':newick(t),'wrong_root_topology':newick(wrong),
        'same_unrooted_topology':True,
        'core_internal_lengths':'log(2)',
        'quintet_expected_advantage':str(delta),
        'uniform_score_difference_bound':budget,
        'nontrivial_blocks':r,'minimum_sufficient_isolation_length_approximation':threshold,
        'chosen_isolation_length_approximation':stem,'bad_event_probability_upper_bound_approximation':failure,
        'expected_advantage_lower_bound_approximation':margin,
        'certified_expected_advantage_lower_bound':str(delta/2),
        'exact_isolation_length_recipe':'log(6*r*(delta+B)/delta)+1',
        'exact_margin_lower_bound_recipe':'delta*(1-exp(-1)/2)',
        'gene_sample_truth_probability_bound':'min(1, 4*B^2/(m*delta^2))',
        'ultrametric_species_tree_approximation':newick(t,lengths),
        'root_to_tip_length_approximation':total_height,
        'numeric_status':'Decimal lengths and bounds approximate the exact recipes; the rational certified bound is delta/2.',
        'scope':'Constructed finite positive branch lengths; no claim about the input branch lengths.'
    }


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--newick',required=True)
    parser.add_argument('--output',help='Optional JSON certificate path; otherwise stdout.')
    args=parser.parse_args()
    result=construct(parse_newick(args.newick))
    output=json.dumps(result,indent=2)+'\n'
    if args.output:
        with open(args.output,'w') as f:f.write(output)
    else:print(output,end='')


if __name__=='__main__':main()
