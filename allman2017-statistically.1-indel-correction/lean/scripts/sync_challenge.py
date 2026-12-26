#!/usr/bin/env python3
"""Regenerate an independent definition-only challenge and exact source signatures.

This is a static source transformation, not a Lean parser or kernel check.
All mathematical definitions are copied byte for byte from their source commands;
proof commands are excluded. Every challenge target is intentionally unsolved.
"""
import json
from pathlib import Path
import re
import sys

LEAN = Path(__file__).resolve().parents[1]
PAL = LEAN / 'palomar/IndelMoments'
TREE_MODULES = ['TreeLaw', 'TreeChannel', 'TreeUniform', 'TreeMarginal',
                'TreeFork', 'TreeRecovery', 'TreeTopology', 'TreeObservedRecovery',
                'TreeTopologyObserved', 'TreeIndelQuotient', 'TreeLexTopologyObserved',
                'TreeNormalizedMetric']
COMMAND = re.compile(r'^(?P<kind>import|namespace|noncomputable section|section|end|open|variable|noncomputable def|def|abbrev|structure|inductive|theorem|lemma)\b', re.M)
DEFINITION_KINDS = {'def', 'noncomputable def', 'abbrev', 'structure', 'inductive'}
CONTEXT_KINDS = {'namespace', 'noncomputable section', 'section', 'end', 'open', 'variable'}


def mask_comments(text):
    """Keep offsets/newlines while masking nested block and line comments."""
    chars = list(text)
    i, depth = 0, 0
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                chars[i:i+2] = [' ', ' ']; depth += 1; i += 2
            elif text.startswith('-/', i):
                chars[i:i+2] = [' ', ' ']; depth -= 1; i += 2
            else:
                if text[i] != '\n': chars[i] = ' '
                i += 1
        elif text.startswith('/-', i):
            chars[i:i+2] = [' ', ' ']; depth = 1; i += 2
        elif text.startswith('--', i):
            while i < len(text) and text[i] != '\n':
                chars[i] = ' '; i += 1
        else:
            i += 1
    assert depth == 0, 'unclosed Lean block comment'
    return ''.join(chars)


def commands(module):
    text = (LEAN / f'IndelMoments/{module}.lean').read_text()
    masked = mask_comments(text)
    starts = list(COMMAND.finditer(masked))
    stack, variables, opens = [], [], []
    result = []
    for index, match in enumerate(starts):
        end = starts[index+1].start() if index+1 < len(starts) else len(text)
        # Exclude trailing comments belonging to the following declaration.
        end = match.start() + len(masked[match.start():end].rstrip())
        block = text[match.start():end]
        kind = match.group('kind')
        if kind == 'namespace':
            stack.append(('namespace', block.split()[1]))
        elif kind in {'noncomputable section', 'section'}:
            stack.append(('section', ''))
        namespace = '.'.join(value for tag, value in stack if tag == 'namespace')
        if kind == 'variable': variables.append(block)
        if kind == 'open': opens.append(block)
        result.append({'kind': kind, 'text': block, 'namespace': namespace,
                       'variables': variables[:], 'opens': opens[:]})
        if kind == 'end':
            assert stack, (module, block)
            words = block.split()
            if len(words) == 1:
                stack.pop()
            else:
                wanted = words[1]
                while stack and stack[-1][0] == 'section':
                    stack.pop()
                assert stack and (stack[-1][1] == wanted or
                                  stack[-1][1].endswith('.'+wanted)), (module, block, stack)
                stack.pop()
    assert not stack, (module, stack)
    return result


def theorem_info(module, name):
    for command in commands(module):
        if command['kind'] == 'theorem' and re.match(r'theorem '+re.escape(name)+r'\b', command['text']):
            source = command['text']
            at = source.index(':=')
            signature = source[:at].rstrip()
            return {**command, 'signature': signature, 'qualified': command['namespace']+'.'+name}
    raise AssertionError((module, name))


def explicit_arguments(signature, name):
    text, index, answer = signature[len('theorem '+name):], 0, []
    close = {'(': ')', '{': '}', '[': ']'}
    while index < len(text):
        if text[index].isspace(): index += 1; continue
        if text[index] == ':': return answer
        opener = text[index]
        assert opener in close, (name, text[index:index+50])
        begin, stack = index+1, [close[opener]]
        index += 1
        while stack:
            character = text[index]
            if character in close: stack.append(close[character])
            elif character == stack[-1]: stack.pop()
            index += 1
        if opener == '(':
            answer += text[begin:index-1].split(':', 1)[0].split()
    raise AssertionError(name)


def definition_blocks():
    legacy = (LEAN / 'IndelMoments/Defs.lean').read_text().split('import Mathlib\n', 1)[1].strip()
    result = [('Defs', legacy)]
    for module in TREE_MODULES:
        assert (LEAN / f'IndelMoments/{module}.lean').exists(), module
        selected = [c['text'] for c in commands(module)
                    if c['kind'] in DEFINITION_KINDS | CONTEXT_KINDS]
        result.append((module, '\n\n'.join(selected)))
    return result


def render():
    targets = json.loads((LEAN / 'scripts/targets.json').read_text())
    challenge = 'import Mathlib\n\n'
    for module, block in definition_blocks():
        challenge += f'-- BEGIN SHARED DEFINITIONS {module}\n{block}\n-- END SHARED DEFINITIONS {module}\n\n'
    head = ('namespace IndelMomentsChallenge\n\nnoncomputable section\n\n'
            'open IndelMoments\nopen scoped BigOperators\n\n')
    challenge += head
    solution = 'import IndelMoments.Main\n\n'+head
    for target in targets:
        info = theorem_info(target['module'], target['name'])
        context = 'section\n\n'
        if info['namespace'] != 'IndelMoments':
            pieces = info['namespace'].split('.')
            context += 'open '+' '.join('.'.join(pieces[:i]) for i in range(2,len(pieces)+1))+'\n\n'
        if info['opens']: context += '\n'.join(info['opens'])+'\n\n'
        if info['variables']: context += '\n'.join(info['variables'])+'\n\n'
        prefix = context+'/-- '+target['paper']+'. -/\n'+info['signature']+' := by\n'
        challenge += prefix+'  sorry\n\nend\n\n'
        args = ' '.join(explicit_arguments(info['signature'], target['name']))
        solution += prefix+'  exact '+info['qualified']+(' '+args if args else '')+'\n\nend\n\n'
    challenge += 'end\n\nend IndelMomentsChallenge\n'
    solution += 'end\n\nend IndelMomentsChallenge\n'
    names = ['IndelMomentsChallenge.'+t['name'] for t in targets]
    assert len(names) == len(set(names)), 'duplicate wrapper names'
    comparator = {'challenge_module':'IndelMoments.Challenge', 'solution_module':'IndelMoments.Solution',
                  'theorem_names':names, 'definition_names':[],
                  'permitted_axioms':['propext','Quot.sound','Classical.choice'], 'enable_nanoda':True}
    audit = 'import IndelMoments.Solution\n\n'+'\n'.join('#print axioms '+name for name in names)+'\n'
    return {'Challenge.lean':challenge, 'Solution.lean':solution,
            'comparator.json':json.dumps(comparator, indent=2)+'\n'}, audit


def main():
    outputs, audit = render()
    for name, text in outputs.items():
        path = PAL / name
        if '--check' in sys.argv: assert path.read_text() == text, path
        else: path.write_text(text)
    audit_path = LEAN / 'scripts/Audit.lean'
    if '--check' in sys.argv: assert audit_path.read_text() == audit, audit_path
    else: audit_path.write_text(audit)
    print('Challenge/Solution source synchronization: PASS')


if __name__ == '__main__':
    main()
