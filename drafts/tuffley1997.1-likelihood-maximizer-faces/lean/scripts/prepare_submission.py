#!/usr/bin/env python3
"""Generate a standalone Challenge and exactly matching Solution wrappers."""
from pathlib import Path
import argparse
import json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true", help="Check generated files without modifying them")
args_cli = parser.parse_args()
root = Path(__file__).resolve().parents[1]
base = (root/'LikelihoodFaces/Basic.lean').read_text()
weights = (root/'LikelihoodFaces/Weights.lean').read_text()
main = (root/'LikelihoodFaces/Main.lean').read_text()
faces = (root/'LikelihoodFaces/Faces.lean').read_text()

def block(text, start, end):
    return text[text.index(start):text.index(end)].strip()

# The definition of the minimum uses existence of a compatible all-cut graph.
# Those elementary existence proofs are supplied, not treated as axioms.
basic_variables = block(base, 'variable {V', '/-- A finite graph')
basic_defs = block(base, '/-- A finite graph', 'lemma relation_antitone')
minimum_defs = block(base, 'lemma compatible_univ', 'lemma minBlocks_le')
weight_defs = block(weights, '/-- Edge cut probabilities', 'lemma weight_nonneg')
model_defs = block(main, '/-- Conditional probability', 'lemma inv_card_bounds')
face_def = block(faces, '/-- Closed coordinate face', 'lemma in_own_face')
imports = '\n'.join(dict.fromkeys(line for txt in [base,weights,main,faces] for line in txt.splitlines()
                              if line.startswith(('import Mathlib.', 'public import Mathlib.'))))
shared = '\n\n'.join([basic_defs,minimum_defs,weight_defs,model_defs,face_def])
headers=[]
for text,name in [(main,'global_maximizer_iff'),(main,'optimum_attained'),
                  (faces,'maximizer_faces_iff'),(main,'deficit_identity'),
                  (main,'deficit_ge_cut'),(faces,'symmetric_transition')]:
    start=text.index('theorem '+name)
    end=text.index(':= by',start)
    headers.append((name,text[start:end].strip()))
ns='LikelihoodFacesChallenge'
variables='variable {V : Type uV} {E : Type uE} {X : Type uX}\n  [Fintype E] [DecidableEq E] [Fintype X]'
challenge = f'''module

{imports}

@[expose] public section

universe uV uE uX uS

open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace LikelihoodFaces
{basic_variables}

{shared}

end LikelihoodFaces
-- END SHARED DEFINITIONS

namespace {ns}
open LikelihoodFaces
{variables}

'''
solution=f'''module

public import LikelihoodFaces.Faces

@[expose] public section

universe uV uE uX uS

open scoped BigOperators

namespace {ns}
open LikelihoodFaces
{variables}

'''
args={
 'global_maximizer_iff':'hr G χ hq',
 'optimum_attained':'hr G χ',
 'maximizer_faces_iff':'hr G χ hq',
 'deficit_identity':'G χ q',
 'deficit_ge_cut':'hr G χ hq D',
 'symmetric_transition':'hr p a b',
}
for name,header in headers:
    challenge+=header+' := by\n  sorry\n\n'
    solution+=header+f' := by\n  exact LikelihoodFaces.{name} {args[name]}\n\n'
challenge+=f'end {ns}\n'
solution+=f'end {ns}\n'
out=root/'palomar/LikelihoodFaces'
outputs = {
    out/'Challenge.lean': challenge,
    out/'Solution.lean': solution,
    out/'comparator.json': json.dumps({
        'challenge_module':'LikelihoodFaces.Challenge',
        'solution_module':'LikelihoodFaces.Solution',
        'theorem_names':[ns+'.'+name for name,_ in headers],
        'definition_names':[],
        'permitted_axioms':['propext','Quot.sound','Classical.choice'],
        'enable_nanoda':True,
    }, indent=2)+'\n',
    root/'scripts/Audit.lean': 'import LikelihoodFaces.Solution\n\n'+
        '\n'.join('#print axioms '+ns+'.'+name for name,_ in headers)+'\n',
}
if args_cli.check:
    stale = [str(path.relative_to(root)) for path, expected in outputs.items()
             if not path.is_file() or path.read_text() != expected]
    if stale:
        raise SystemExit('Generated submission files differ: ' + ', '.join(stale))
    print('Standalone Challenge, Solution, comparator, and audit match their source; no files changed.')
else:
    for path, content in outputs.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
    print('Generated standalone Challenge, matching Solution, comparator and axiom audit.')
