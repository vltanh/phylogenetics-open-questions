"""Generate small kernel-checkable row lemmas without changing the certificate predicate."""
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
output=ROOT/'lean/RadiusNonuniqueness/Finite'
for kind in ['Mixture','Bme']:
    table='Mixture' if kind=='Mixture' else 'Base'
    for block in range(7):
        previous=('RadiusNonuniqueness.Finite.Relabeling' if kind=='Mixture' else
                  'RadiusNonuniqueness.Finite.MixtureCone') if block==0 else f'RadiusNonuniqueness.Finite.{kind}Rows{block-1}'
        chunks=[f'''import {previous}
import RadiusNonuniqueness.Finite.FastTables

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace RadiusNonuniqueness
''']
        for t in range(15*block,15*(block+1)):
            chunks.append(f'''theorem {kind.lower()}_row_{t} (u : TreeId) (hne : ({t} : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fast{table}Table) {t} u := by
  have checked : ∀ v : TreeId, ({t} : TreeId) ≠ v →
      PairCertificate (tableCoefficients fast{table}Table) {t} v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne
''')
        chunks.append('end RadiusNonuniqueness\n')
        (output/f'{kind}Rows{block}.lean').write_text('\n'.join(chunks))
    original='mixture' if kind=='Mixture' else 'base'
    proof=f'''import RadiusNonuniqueness.Finite.{kind}Rows6

set_option autoImplicit false

namespace RadiusNonuniqueness

/-- The complete original certificate, assembled from bounded-size kernel checks. -/
theorem {original if kind=='Mixture' else 'bme'}_certificate : Certified {original} := by
  rw [← {original}_table_correct, ← fast{table}Table_correct]
  intro t u hne
  fin_cases t
'''
    proof+=''.join(f'  · exact {kind.lower()}_row_{t} u hne\n' for t in range(105))
    proof+='\nend RadiusNonuniqueness\n'
    (output/f'{kind}Cone.lean').write_text(proof)
print('Generated 210 exact row lemmas and the original two certificate statements.')
