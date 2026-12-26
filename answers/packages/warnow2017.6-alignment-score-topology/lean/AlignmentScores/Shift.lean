module
public import AlignmentScores.Block

@[expose] public noncomputable section
open AlignmentScores Finset
namespace AlignmentScoresProof
attribute [local instance] Classical.propDecidable

structure Shift (n : ℕ) where
  lag : ℕ
  offset : Fin n → ℕ
  small : ∀ i, offset i ≤ lag
  first : ∃ i, offset i = 0
  last : ∃ i, offset i = lag

namespace Shift
variable {n d : ℕ} (p : Shift n)

abbrev block (h : p.lag ≤ d) (data : Fin n → Fin d → Fin 4) : Block n where
  size := d
  data := data
  align := {
    width := d + p.lag
    place := fun i j => ⟨p.offset i + j,by have := p.small i; omega⟩
    ordered := fun _ _ _ x => Nat.add_lt_add_left x _
    nonempty_columns := by
      intro w
      by_cases inside : w.val < d
      · obtain ⟨i,hi⟩ := p.first
        exact ⟨i,⟨w.val,inside⟩,Fin.ext (by simp [hi])⟩
      · obtain ⟨i,hi⟩ := p.last
        exact ⟨i,⟨w.val-p.lag,by omega⟩,Fin.ext (by simp [hi];omega)⟩
  }

lemma entry (h : p.lag ≤ d) (data : Fin n → Fin d → Fin 4)
    (w : Fin (d+p.lag)) (i : Fin n) (x : Fin 4) :
    (p.block h data).cell w i = some x ↔ ∃ j, p.offset i + j.val = w.val ∧ data i j = x := by
  rw [Block.cell_some]
  simp [block,Fin.ext_iff]

lemma block_counts (h : p.lag ≤ d) (data : Fin n → Fin d → Fin 4) :
    (p.block h data).full = (if p.lag = 0 then (d : ℝ) else 0) ∧
    (p.block h data).pairs = (d : ℝ) *
      ((PairIndex n).filter (fun q => p.offset q.1 = p.offset q.2)).card := by
  have iff : (∀ i k, p.offset i = p.offset k) ↔ p.lag = 0 := by
    obtain ⟨i,a⟩ := p.first
    obtain ⟨k,b⟩ := p.last
    constructor
    · intro g; rw [← b,← g i k,a]
    · intro zero i k
      have := p.small i
      have := p.small k
      omega
  constructor
  · by_cases h0 : p.lag = 0 <;> simp [Block.full,block,Fin.ext_iff,iff,h0]
  · simp [Block.pairs,recovered,block,Fin.ext_iff]
end Shift

end AlignmentScoresProof
