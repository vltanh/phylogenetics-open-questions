module

public import SparsePPS.Mass

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

namespace Certificate

def code (x : ℚ) (v : ℕ) (s : Bool) :=
  if v ≥ 7 then (if s = sharp.state v then 1 else 0 : ℚ)
  else if v = 3 ∨ v = 6 then 1 else if s then x else 1-x

lemma lp : NativeFeasible sharp false (code (1/2)) := by
  unfold NativeFeasible
  decide +kernel

lemma ip : NativeFeasible sharp true (code 0) := by
  unfold NativeFeasible
  decide +kernel

lemma cost_lp : NativeCost sharp (code (1/2)) = 2 := by decide +kernel
lemma cost_ip : NativeCost sharp (code 0) = 3 := by decide +kernel

variable {v u : ℕ} {b : Bool} {a : ℕ → Bool → ℚ}

lemma paid (a : ℕ → Bool → ℚ) (v : ℕ) : 0 ≤ charge sharp a v :=
  add_nonneg (fee_nonneg _ _ _ _) (fee_nonneg _ _ _ _)

lemma hit (a : ℕ → Bool → ℚ) (s : Bool) (v : ℕ) :
    a v s - ∑ u ∈ parents sharp v, a u s ≤ charge sharp a v := by
  have h : a v s - ∑ u ∈ parents sharp v, a u s ≤ fee sharp a s v := le_max_right _ _
  cases s
  · exact h.trans (le_add_of_nonneg_right (fee_nonneg _ _ _ _))
  exact h.trans (le_add_of_nonneg_left (fee_nonneg _ _ _ _))

lemma one (a : ℕ → Bool → ℚ) (s : Bool) (hv : parents sharp v = {u}) :
    a v s - a u s ≤ charge sharp a v := by
  simpa only [hv, sum_singleton] using hit a s v

lemma pass (ha : NativeFeasible sharp b a) (hv : v ∈ sharp.vertices) (hn : v ≠ sharp.root)
    (he : parents sharp v = {u}) : mass a v ≤ mass a u := by
  have h := ha.2.2.2 _ hv hn
  rw [he, sum_singleton] at h
  exact h

lemma two (ha : NativeFeasible sharp b a) :
    2 ≤ charge sharp a 7 + charge sharp a 8 + charge sharp a 9 + charge sharp a 10 := by
  have hz : mass a 0 ≤ 1 := ha.2.2.1
  have h₁ := pass (v := 1) (u := 0) ha (by decide) (by decide) (by decide +kernel)
  have h₂ := pass (v := 2) (u := 0) ha (by decide) (by decide) (by decide +kernel)
  have h₄ := pass (v := 4) (u := 1) ha (by decide) (by decide) (by decide +kernel)
  have h₅ := pass (v := 5) (u := 2) ha (by decide) (by decide) (by decide +kernel)
  have h₇ : a 7 false = 1 := ha.2.1 7 (by decide +kernel) false
  have h₈ : a 8 true = 1 := ha.2.1 8 (by decide +kernel) true
  have h₉ : a 9 false = 1 := ha.2.1 9 (by decide +kernel) false
  have h₁₀ : a 10 true = 1 := ha.2.1 10 (by decide +kernel) true
  unfold mass at *
  linarith [one (v := 7) (u := 4) a false (by decide +kernel),
    one (v := 8) (u := 4) a true (by decide +kernel),
    one (v := 9) (u := 5) a false (by decide +kernel),
    one (v := 10) (u := 5) a true (by decide +kernel)]

def extra (a : ℕ → Bool → ℚ) :=
  charge sharp a 1 + charge sharp a 2 + charge sharp a 3 + charge sharp a 6 +
    charge sharp a 11 + charge sharp a 12

lemma positive_extra (a : ℕ → Bool → ℚ) : 0 ≤ extra a := by
  unfold extra
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (paid a 1)
    (paid a 2)) (paid a 3)) (paid a 6)) (paid a 11)) (paid a 12)

lemma forcing (ha : NativeFeasible sharp true a) : 1 ≤ extra a := by
  have h₁ := pass (v := 1) (u := 0) ha (by decide) (by decide) (by decide +kernel)
  have h₂ := pass (v := 2) (u := 0) ha (by decide) (by decide) (by decide +kernel)
  have hz : mass a 0 ≤ 1 := ha.2.2.1
  unfold mass at h₁ h₂ hz
  have hedge (s : Bool) : a 3 s - (a 1 s + a 2 s) ≤ charge sharp a 3 := by
    have hh : parents sharp 3 = {1,2} := by decide +kernel
    simpa [hh] using hit a s 3
  have hcover (s : Bool) :
      1 - (a 1 s + a 2 s) ≤
        charge sharp a 3 + charge sharp a 6 + charge sharp a 11 + charge sharp a 12 := by
    have h6 := one (v := 6) (u := 3) a s (by decide +kernel)
    have h3 := hedge s
    cases s
    · have h₁₁ : a 11 false = 1 := ha.2.1 11 (by decide +kernel) false
      linarith only [h₁₁, h3, h6, one (v := 11) (u := 6) a false (by decide +kernel),
        paid a 12]
    have h₁₂ : a 12 true = 1 := ha.2.1 12 (by decide +kernel) true
    linarith only [h₁₂, h3, h6, one (v := 12) (u := 6) a true (by decide +kernel),
      paid a 11]
  have hclaim : 1 ≤ charge sharp a 1 + charge sharp a 2 ∨
      1 ≤ charge sharp a 3 + charge sharp a 6 + charge sharp a 11 + charge sharp a 12 := by
    by_cases he : a 1 true = 0
    · by_cases ht : a 2 true = 0
      · right; simpa [ht, he] using hcover true
      have ht' := ((ha.1 2 (by decide) true).2.2 rfl).resolve_left ht
      by_cases hf : a 1 false = 0
      · right; linarith [hcover false]
      have hf' := ((ha.1 1 (by decide) false).2.2 rfl).resolve_left hf
      left
      linarith [one (v := 1) (u := 0) a false (by decide +kernel),
        one (v := 2) (u := 0) a true (by decide +kernel)]
    have he' := ((ha.1 1 (by decide) true).2.2 rfl).resolve_left he
    by_cases hf : a 2 false = 0
    · right; linarith [hcover false]
    have hf' := ((ha.1 2 (by decide) false).2.2 rfl).resolve_left hf
    left
    linarith [one (v := 1) (u := 0) a true (by decide +kernel),
      one (v := 2) (u := 0) a false (by decide +kernel)]
  unfold extra
  rcases hclaim with h|h
  · linarith only [h, paid a 3, paid a 6, paid a 11, paid a 12]
  linarith only [h, paid a 1, paid a 2]

lemma base_lower (ha : NativeFeasible sharp b a) : 2 + extra a ≤ NativeCost sharp a := by
  have h : sharp.vertices.erase sharp.root = {1,2,3,4,5,6,7,8,9,10,11,12} := by decide +kernel
  change _ ≤ ∑ v ∈ sharp.vertices.erase sharp.root, charge sharp a v
  rw [h]
  simp [sum_insert]
  unfold extra
  linarith only [two ha, paid a 4, paid a 5]

end Certificate

open Certificate in
theorem one_hybrid_sharp : NativeMinimum sharp false 2 ∧ NativeMinimum sharp true 3 := by
  refine ⟨⟨⟨_, lp, cost_lp⟩, ?_⟩, ⟨⟨_, ip, cost_ip⟩, ?_⟩⟩
  · intro a ha
    linarith only [base_lower ha, positive_extra a]
  intro a ha
  linarith only [base_lower ha, forcing ha]

end SparsePPS
