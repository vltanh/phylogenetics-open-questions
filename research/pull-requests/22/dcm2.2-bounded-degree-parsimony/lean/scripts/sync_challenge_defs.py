#!/usr/bin/env python3
"""Copy only the statement definitions into the independent Palomar Challenge."""
from pathlib import Path
import argparse

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / 'palomar/OPR/Challenge.lean'
BEGIN = '-- BEGIN SHARED DEFINITIONS\n'
END = '-- END SHARED DEFINITIONS\n'


def block(module, declaration):
    source = (ROOT / 'OPR' / (module + '.lean')).read_text()
    start = source.index('\n' + declaration) + 1
    stop = source.find('\n\n', start)
    return source[start:] if stop == -1 else source[start:stop]


def definitions():
    source = (ROOT / 'OPR/Defs.lean').read_text()
    inside = source.split('namespace OPR\n', 1)[1].rsplit('end OPR', 1)[0].strip()
    chunks = ['namespace OPR', inside]
    chunks += [block('Semantic', 'def change'), block('Semantic', 'inductive Extension')]
    chunks += ['namespace Extension', block('Semantic', 'def root'),
               block('Semantic', 'def cost'), 'end Extension']
    chunks += ['namespace BTree', block('Structural', 'def bind'),
               block('Structural', 'inductive Same'), 'end BTree']
    chunks += [block('Structural', 'inductive Port'), block('Structural', 'def graft'),
               block('Structural', 'def ValidShape'), block('Structural', 'inductive Skeleton')]
    chunks += ['namespace Skeleton', block('Structural', 'inductive Refines'),
               block('Bounds', 'def leaves'), block('Bounds', 'def degrees'), 'end Skeleton']
    chunks += [block('Structural', name) for name in
               ['def skeletonCherry', 'def skeletonComb', 'def skeleton (']]
    chunks += [block('Bounds', name) for name in
               ['def unrootedDegrees', 'def clauseSize', 'def outputMatrix']]
    chunks += [block('Reduction', name) for name in
               ['def booleanModes', 'def complete', 'def clauseTrue',
                'def profileScore', 'def profileBase', 'def unsatisfied']]
    chunks += [block('Budget', 'def booleanUnsatisfied')]
    chunks += [block('Main', 'def treeScore'), block('Main', 'inductive ProfileExtension')]
    chunks += ['namespace ProfileExtension', block('Main', 'def cost'), 'end ProfileExtension',
               block('Main', 'def OPRFeasible')]
    chunks += [block('Sparsity', name) for name in
               ['def background', 'def difference', 'def characterDistance']]
    chunks += [block('Radius', name) for name in
               ['abbrev BinaryCharacter', 'def active (', 'def activeVars', 'def siteDistance',
                'def siteScore', 'def binaryProfileScore', 'structure CharacterRow',
                'def modeTable', 'def compileCharacter', 'def rowValue', 'def compileProfile',
                'def rowScore', 'def constantCost', 'def bucketCost', 'def bestMode',
                'def optimizeRows', 'def optimizeProfile', 'inductive BinaryProfileExtension']]
    chunks += ['namespace BinaryProfileExtension', block('Radius', 'def cost'),
               'end BinaryProfileExtension', block('Radius', 'def BinaryOPRFeasible')]
    chunks += ['end OPR']
    return '\n\n'.join(chunks) + '\n'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    text = TARGET.read_text()
    prefix, rest = text.split(BEGIN, 1)
    _, suffix = rest.split(END, 1)
    updated = prefix + BEGIN + definitions() + END + suffix
    if args.check:
        if updated != text:
            raise SystemExit('Challenge definitions differ from the library')
        print('Challenge definitions exactly match the library')
    else:
        TARGET.write_text(updated)


if __name__ == '__main__':
    main()
