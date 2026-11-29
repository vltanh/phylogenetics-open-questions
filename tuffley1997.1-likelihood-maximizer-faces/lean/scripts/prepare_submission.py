#!/usr/bin/env python3
"""Generate a standalone Challenge and exactly matching Solution wrappers."""
from pathlib import Path
import json
root = Path(__file__).resolve().parents[1]
base = (root/'LikelihoodFaces/Basic.lean').read_text()
weights = (root/'LikelihoodFaces/Weights.lean').read_text()
main = (root/'LikelihoodFaces/Main.lean').read_text()
faces = (root/'LikelihoodFaces/Faces.lean').read_text()

def block(text, start, end):
    return text[text.index(start):text.index(end)].strip()

# The definition of the minimum uses existence of a compatible all-cut graph.
# Those elementary existence proofs are supplied, not treated as axioms.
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
variables='variable {V E X : Type*} [Fintype E] [DecidableEq E] [Fintype X]'
challenge = f'''module

{imports}

@[expose] public section

open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace LikelihoodFaces
{variables}
variable {{S : Type*}}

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
out.mkdir(parents=True,exist_ok=True)
(out/'Challenge.lean').write_text(challenge)
(out/'Solution.lean').write_text(solution)
(out/'comparator.json').write_text(json.dumps({
 'challenge_module':'LikelihoodFaces.Challenge',
 'solution_module':'LikelihoodFaces.Solution',
 'theorem_names':[ns+'.'+name for name,_ in headers],
 'definition_names':[],
 'permitted_axioms':['propext','Quot.sound','Classical.choice'],
 'enable_nanoda':True,
},indent=2)+'\n')
(root/'scripts/Audit.lean').write_text('import LikelihoodFaces.Solution\n\n'+
 '\n'.join('#print axioms '+ns+'.'+name for name,_ in headers)+'\n')
print('Generated standalone Challenge, matching Solution, comparator and axiom audit.')
