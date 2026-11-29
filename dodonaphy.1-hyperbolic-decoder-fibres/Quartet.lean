module
public import Trace

@[expose] public section
namespace DecoderFibres.Quartet

/-- The columns are the split ab|cd and its two alternatives. -/
def pairSums (s p δ : ℝ) := (s+s, (p+δ)+(p+δ), (p-δ)+(p-δ))

theorem split_iff (s p δ : ℝ) :
    ((pairSums s p δ).1 ≤ (pairSums s p δ).2.1 ∧
     (pairSums s p δ).1 ≤ (pairSums s p δ).2.2) ↔ |δ| ≤ p-s := by
  rw [abs_le]
  unfold pairSums
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

def table (s p δ : ℝ) (i j : ℕ) : ℝ :=
  if i=j then 0 else if (i,j) ∈ ([(0,1),(1,0),(2,3),(3,2)] : List (ℕ × ℕ)) then s
  else if (i,j) ∈ ([(0,2),(2,0),(1,3),(3,1)] : List (ℕ × ℕ)) then p+δ else p-δ

set_option maxRecDepth 2500 in
/-- For the actual NJ trace ab, all five branch lengths stay fixed throughout
the entire one-parameter family. The final three active clusters are (ab),c,d. -/
theorem fixed_lengths (s p δ : ℝ) :
    NJ.lengths [(0,1)] [0,1,2,3] 4 (table s p δ) = [s/2,s/2,p-s,s/2,s/2] := by
  norm_num [NJ.lengths,NJ.next,NJ.limb,NJ.total,NJ.lastLimb,NJ.reduce,table,Rat.smul_def]
  ring_nf
  simp

set_option maxRecDepth 2500 in
theorem trace_iff (s p δ : ℝ) :
    NJ.follows true [(0,1)] [0,1,2,3] 4 (table s p δ) ↔ |δ| ≤ p-s := by
  rw [abs_le]
  norm_num [NJ.follows,NJ.pairs,NJ.strictGuard,NJ.score,NJ.total,table,Rat.smul_def]
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- Same five positive decoded lengths can occur on a tie wall or strictly
inside the ab|cd chamber. An arbitrarily close parameter crosses the wall. -/
theorem wall_crossing {s p : ℝ} (sep : s < p) (h : ℝ) (pos : 0 < h) :
    NJ.follows true [(0,1)] [0,1,2,3] 4 (table s p 0) ∧
    NJ.follows true [(0,1)] [0,1,2,3] 4 (table s p (p-s)) ∧
    ¬NJ.follows true [(0,1)] [0,1,2,3] 4 (table s p (p-s+h)) := by
  simp only [trace_iff]
  rw [abs_zero,abs_of_nonneg (sub_nonneg.mpr sep.le),abs_of_pos (by linarith : 0 < p-s+h)]
  exact ⟨by linarith,le_rfl,by linarith⟩

end DecoderFibres.Quartet
