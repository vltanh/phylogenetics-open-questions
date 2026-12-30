module

public import LocusQuartets.KingmanOrdinary

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open Root

private theorem vote_affine (f : ℝ → ℝ) {a b : ℕ} (h : a + b ≤ 1) :
    f ((a:ℝ) - b) = a * (f 1 - f 0) + b * (f (-1) - f 0) + f 0 := by
  rcases (show (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num

theorem rootTest_single_vote {p : Pattern} {m : ℕ} {agg : Bool} {i j : Split}
    (h : ∀ t ∈ histories (size m - 1) m, score p agg i t.2 0 1 + score p agg j t.2 0 1 ≤ 1)
    (f : ℝ → ℝ) :
    rootTest p m agg i j f = ((votes p agg i m : ℝ) * (f 1 - f 0) +
      votes p agg j m * (f (-1) - f 0) + count m * f 0) / count m := by
  unfold rootTest votes count
  congr 1
  generalize histories (size m - 1) m = l at *
  induction l with
  | nil => simp
  | cons t l ih =>
    have hs := h t List.mem_cons_self
    have hi := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, hi, vote_affine f hs]
    ring

/-- One focal species per lineage, with no hidden conflicts. -/
def unmerged : Pattern := ⟨1,2,4,8,fun _ _ => false⟩

/-- At least one of the two displayed pairs has coalesced below the root. -/
def merged (both : Bool) : Pattern := ⟨1,1,2,if both then 2 else 4,fun _ _ => false⟩

def mergedMask (both : Bool) : ℕ := if both then 3 else 7

theorem unmerged_support : Supports unmerged 15 :=
  ⟨by decide,by decide,by decide,by decide,fun _ _ => rfl⟩

theorem merged_support (both : Bool) : Supports (merged both) (mergedMask both) := by
  cases both <;> exact ⟨by decide,by decide,by decide,by decide,fun _ _ => rfl⟩

theorem unmerged_fair {m : ℕ} (h : m &&& 15 = 15)
    (agg : Bool) (i j : Split) (hne : i ≠ j) (f : ℝ → ℝ) :
    rootTest unmerged m agg i j f = fair f := by
  have votes₁ (s : Split) : votes unmerged agg s 15 = 6 := by
    cases s <;> cases agg <;> decide
  have hb : ∀ t ∈ histories (size 15 - 1) 15,
      score unmerged agg i t.2 0 1 + score unmerged agg j t.2 0 1 ≤ 1 := by
    cases i <;> cases j <;> try contradiction
    all_goals cases agg <;> decide
  rw [rootTest_projection unmerged_support _ _ _ _ (by rw [h]; decide), h,
    rootTest_single_vote hb, votes₁, votes₁, show count 15 = 18 by decide, fair]
  push_cast
  ring

theorem merged_fixed {m : ℕ} {both : Bool} (h : m &&& mergedMask both = mergedMask both)
    (agg : Bool) (i j : Split) (hne : i ≠ j) (f : ℝ → ℝ) :
    rootTest (merged both) m agg i j f =
      f ((if i = .xy then (1:ℝ) else 0) - (if j = .xy then 1 else 0)) := by
  have votes₁ (s : Split) : votes (merged both) agg s (mergedMask both) =
      if s = .xy then count (mergedMask both) else 0 := by
    cases s <;> cases agg <;> cases both <;> decide
  have hb : ∀ t ∈ histories (size (mergedMask both) - 1) (mergedMask both),
      score (merged both) agg i t.2 0 1 + score (merged both) agg j t.2 0 1 ≤ 1 := by
    cases i <;> cases j <;> try contradiction
    all_goals cases agg <;> cases both <;> decide
  have hc : count (mergedMask both) = if both then 1 else 3 := by cases both <;> decide
  have hp : 0 < m &&& mergedMask both := by rw [h]; cases both <;> decide
  rw [rootTest_projection (merged_support both) _ _ _ _ hp, h,
    rootTest_single_vote hb, votes₁, votes₁, hc]
  cases i <;> cases j <;> try contradiction
  all_goals cases both <;> norm_num
  all_goals ring

end LocusQuartets.Kingman
