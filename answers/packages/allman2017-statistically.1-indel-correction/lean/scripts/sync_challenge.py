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
            at = source.index(':= by') if ':= by' in source else source.index(':=')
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
    # Shared source elaborates in exactly the same order/context as standalone Challenge.
    # Original per-module interfaces import this definition-only module.
    shared=(LEAN/'IndelMoments/Defs.lean').read_text().split('import Mathlib\n',1)[1].strip()
    return [('Defs',shared)]


def render_complete_audit(targets):
    modules=sorted("IndelMoments."+p.stem for p in (LEAN/"IndelMoments").glob("*.lean"))+["IndelMoments.Solution"]
    header="module\npublic meta import Lean.Elab.Command\npublic meta import Lean.DocString\n"+"".join("import all "+m+"\n" for m in modules)+"\n"
    body='open Lean Elab Command\n\nnamespace Audit\n\n/-- The results from prior work, with a short label: the theorems proved in `External/` or, when\ngeneral, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.\nThe traversal stops at them. -/\nmeta def externalResults : List (String × Name) :=\n  []\n\n/-- The numbered results of the paper, in the order of the paper. -/\nmeta def paperResults : List (String × Name) :=\n  [PAPER_RESULTS]\n\n/-- The theorems that Palomar\'s comparator checks (`theorem_names` of\n`palomar/IndelMoments/comparator.json`), as the Solution restates them. -/\nmeta def solutionResults : List Name :=\n  [SOLUTION_RESULTS]\n\n/-- Lean\'s standard axioms. -/\nmeta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n\n/-- Whether `m` is a module of the libraries: under the root `IndelMoments` (`Basic/`, `External/`,\nthe paper\'s library and the Solution), but not the Challenge. With several papers, under the root\n`ProjectName` or a paper\'s Solution:\n`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/\nmeta def isLibraryModule (m : Name) : Bool :=\n  (`IndelMoments).isPrefixOf m && m != `IndelMoments.Challenge\n\n/-- The constants declared in the library. -/\nmeta def libraryConstants (env : Environment) : NameSet := Id.run do\n  let mut s : NameSet := {}\n  for m in env.header.moduleNames, d in env.header.moduleData do\n    if isLibraryModule m then\n      for c in d.constNames do\n        s := s.insert c\n  return s\n\n/-- The constants used by the type and the value of `c`. -/\nmeta def usedConstants (env : Environment) (c : Name) : Array Name :=\n  match env.find? c with\n  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants\n  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants\n  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants\n  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray\n  | some ci => ci.type.getUsedConstants\n  | none => #[]\n\n/-- The external results reached from `root` through constants of the library, without looking\ninside the proofs of the external results themselves. `deps` caches the constants of the library\nthat each constant uses, across calls. -/\nmeta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))\n    (root : Name) :\n    List Name × NameMap (Array Name) := Id.run do\n  let externals := externalResults.map (·.2)\n  let mut deps := deps\n  let mut visited : NameSet := {}\n  let mut stack : List Name := [root]\n  let mut found : NameSet := {}\n  while true do\n    match stack with\n    | [] => break\n    | c :: rest =>\n      stack := rest\n      if visited.contains c then continue\n      visited := visited.insert c\n      if c != root && externals.contains c then\n        found := found.insert c\n        continue\n      let ds := match deps.find? c with\n        | some ds => ds\n        | none => (usedConstants env c).filter library.contains\n      deps := deps.insert c ds\n      for d in ds do\n        if !visited.contains d then stack := d :: stack\n  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)\n\n/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/\nmeta def routeFile : System.FilePath := ".lake/route_deps.tsv"\n\n/-- The numbered results that the proof of `root` uses: those reached from it through constants\nof the library, without looking inside the proofs of numbered results themselves. -/\nmeta def resultUses (env : Environment) (library results : NameSet) (root : Name) :\n    Array Name := Id.run do\n  let mut visited : NameSet := {}\n  let mut stack : List Name := (usedConstants env root).toList\n  let mut found : Array Name := #[]\n  while true do\n    match stack with\n    | [] => break\n    | c :: rest =>\n      stack := rest\n      if visited.contains c || c == root then continue\n      visited := visited.insert c\n      if results.contains c then\n        found := found.push c\n        continue\n      if !library.contains c then continue\n      for d in usedConstants env c do\n        if !visited.contains d then stack := d :: stack\n  return found\n\n/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its\nTeX label. -/\nmeta def docLabels (env : Environment) (c : Name) : IO (Array String) := do\n  let some doc ← findDocString? env c | return #[]\n  let mut out : Array String := #[]\n  let mut inside := false\n  for part in doc.splitOn "`" do\n    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == \',\') then\n      out := out.push part\n    inside := !inside\n  return out\n\nelab "#audit" : command => do\n  let env ← getEnv\n  let mut bad : Array Name := #[]\n  let library := libraryConstants env\n  let mut deps : NameMap (Array Name) := {}\n  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",\n    "| --- | --- | --- | --- |"]\n  for (label, n) in paperResults do\n    let axs ← liftCoreM <| collectAxioms n\n    if axs.any (!standardAxioms.contains ·) then bad := bad.push n\n    let (uses, deps\') := externalUses env library deps n\n    deps := deps\'\n    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")\n    let axStr := ", ".intercalate (axs.toList.map toString)\n    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"\n  for n in solutionResults ++ externalResults.map (·.2) do\n    let axs ← liftCoreM <| collectAxioms n\n    if axs.any (!standardAxioms.contains ·) then bad := bad.push n\n  -- Every declaration of the library, including private and auxiliary ones.\n  for c in library do\n    let axs ← liftCoreM <| collectAxioms c\n    if axs.any (!standardAxioms.contains ·) then bad := bad.push c\n  -- The routes: for each numbered result, its docstring\'s labels and the results it uses.\n  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}\n  let mut routes : Array String := #[]\n  for (label, n) in paperResults do\n    let labels ← docLabels env n\n    let uses := resultUses env library results n\n    routes := routes.push (s!"{label}\\t{n}\\t{",".intercalate labels.toList}\\t" ++\n      ",".intercalate (uses.map toString).toList)\n  IO.FS.createDirAll ".lake"\n  IO.FS.writeFile routeFile ("\\n".intercalate routes.toList ++ "\\n")\n  logInfo ("\\n".intercalate rows.toList ++\n    s!"\\n\\nChecked {library.size} declarations of the library: " ++\n    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))\n  unless bad.isEmpty do\n    throwError m!"non-standard axioms used by: {bad}"\n\nend Audit\n\n#audit\n'
    body=body.replace("PAPER_RESULTS",",\n   ".join("(\""+t["label"]+"\", ``"+t["qualified"]+")" for t in json.loads((LEAN/"scripts/paper-results.json").read_text())))
    body=body.replace("SOLUTION_RESULTS",",\n   ".join("``IndelMomentsChallenge."+t["name"] for t in targets))
    return header+body


def render():
    targets = json.loads((LEAN / 'scripts/targets.json').read_text())
    challenge = 'module\npublic import Mathlib\n\n'
    for module, block in definition_blocks():
        challenge += f'-- BEGIN SHARED DEFINITIONS {module}\n{block}\n-- END SHARED DEFINITIONS {module}\n\n'
    head = ('namespace IndelMomentsChallenge\n\nnoncomputable section\n\n'
            'open IndelMoments\nopen scoped BigOperators\n\nattribute [local instance] Classical.propDecidable\n\n')
    challenge += head
    solution = 'module\npublic import IndelMoments.Main\n\n@[expose] public section\n\n'+head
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
    audit = render_complete_audit(targets)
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
