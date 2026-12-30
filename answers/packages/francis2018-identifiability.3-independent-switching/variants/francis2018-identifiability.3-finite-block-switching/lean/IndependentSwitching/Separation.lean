module

public import IndependentSwitching.Histories

@[expose] public section
namespace IndependentSwitching

section

open Finset

universe u
variable {X : Type u} [DecidableEq X]

theorem pair_polynomial (w : List (Peel X)) (x y : X) :
    ∃ f : Polynomial ℝ, ∀ z : ℝ, pairSignal z w x y = f.eval z := by
  induction w generalizing x y with
  | nil => exact ⟨Polynomial.X ^ 4, fun _ => by simp [pairSignal]⟩
  | cons t w ih =>
    obtain ⟨f,hf⟩ := ih x y
    obtain ⟨g,hg⟩ := ih t.a y
    obtain ⟨j,hj⟩ := ih x t.a
    let Z := (Polynomial.X : Polynomial ℝ)
    let h := Polynomial.C ((2 : ℝ)⁻¹)
    by_cases hm : x = t.a ∧ y = t.b ∨ x = t.b ∧ y = t.a
    · cases ht : t.hybrid
      · exact ⟨Z ^ 2, fun _ => by simp [pairSignal, hm, ht, Z]⟩
      · exact ⟨(Z ^ 3 + Z ^ 2 * f) * h,
          fun _ => by simp [pairSignal, hm, ht, Z, h, hf, div_eq_mul_inv]⟩
    by_cases hx : x = t.b
    · cases ht : t.hybrid
      · exact ⟨Z * g, fun _ => by rw [pairSignal, ite_eq_right hm, ite_eq_left hx]; simp [ht, hg, Z]⟩
      · exact ⟨(Z ^ 2 * g + Z * f) * h, fun _ => by
          rw [pairSignal, ite_eq_right hm, ite_eq_left hx]
          simp [ht, hg, Z, h, hf, div_eq_mul_inv]⟩
    by_cases hy : y = t.b
    · cases ht : t.hybrid
      · exact ⟨Z * j, fun _ => by
          rw [pairSignal, ite_eq_right hm, ite_eq_right hx, ite_eq_left hy]
          simp [ht, hj, Z]⟩
      · exact ⟨(Z ^ 2 * j + Z * f) * h, fun _ => by
          rw [pairSignal, ite_eq_right hm, ite_eq_right hx, ite_eq_left hy]
          simp [ht, hj, Z, h, hf, div_eq_mul_inv]⟩
    by_cases ha : x = t.a ∨ y = t.a
    · exact ⟨Z * f, fun _ => by simp [pairSignal, hx, hy, ha, Z, hf]⟩
    exact ⟨f, fun _ => by simp [pairSignal, hx, hy, ha, hf]⟩

private theorem collision_finite {w v : List (Peel X)} {S : Set X}
    {pick : Set (X × X) → X × X}
    (hw : orderedHistory pick S w) (hv : orderedHistory pick S v) (hne : w ≠ v) :
    {z | sameSignals S z w v}.Finite := by
  have hex : ∃ z, ¬sameSignals S z w v := by
    by_contra! hall
    exact hne (ordered_history_unique pick S w v hw hv (hall _) (hall _))
  obtain ⟨z, hz⟩ := hex
  unfold sameSignals at hz
  push Not at hz
  obtain ⟨x,hx,y,hy,hxy,hd⟩ := hz
  obtain ⟨f,hf⟩ := pair_polynomial w x y
  obtain ⟨g,hg⟩ := pair_polynomial v x y
  have hfg : f - g ≠ 0 := sub_ne_zero.mpr (fun h => hd (by rw [hf, hg, h]))
  apply (f - g).roots.finite_toSet.subset
  intro u hu
  apply (Polynomial.mem_roots hfg).mpr
  rw [Polynomial.IsRoot, Polynomial.eval_sub, ← hf, ← hg]
  exact sub_eq_zero.mpr (hu x hx y hy hxy)

private theorem bounded_lists (A : Type u) [Finite A] (n : ℕ) :
    {w : List A | w.length ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List A)).subset
    intro w hw
    simpa using hw
  | succ n ih =>
    apply ((Set.finite_singleton ([] : List A)).union
      (Set.finite_iUnion fun a : A => ih.image (List.cons a))).subset
    intro w hw
    cases w with
    | nil => exact .inl rfl
    | cons a w =>
      apply Or.inr
      exact Set.mem_iUnion_of_mem a ⟨w, Nat.le_of_succ_le_succ hw, rfl⟩

theorem generic_history_recovery [Finite X] (pick : Set (X × X) → X × X)
    (S : Set X) (n : ℕ) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ z ∉ E, ∀ w v : List (Peel X),
      w.length ≤ n → v.length ≤ n → orderedHistory pick S w → orderedHistory pick S v →
      sameSignals S z w v → w = v := by
  let _ : Finite (Peel X) := Finite.of_injective (fun t => (t.a, t.b, t.hybrid)) (by
    rintro ⟨a,b,h⟩ ⟨x,y,k⟩
    simp)
  let H := {w : List (Peel X) | w.length ≤ n ∧ orderedHistory pick S w}
  have hH : H.Finite := (bounded_lists (Peel X) n).subset fun _ hw => hw.1
  let E := ⋃ w ∈ H, ⋃ v ∈ H \ {w}, {z | sameSignals S z w v}
  refine ⟨E, hH.biUnion fun w hw => hH.sdiff.biUnion fun v hv => ?_, ?_⟩
  · exact collision_finite hw.2 hv.1.2 (Ne.symm hv.2)
  intro z hz w v wn vn hw hv hh
  by_contra h
  exact hz (Set.mem_biUnion (show w ∈ H from ⟨wn,hw⟩)
    (Set.mem_biUnion (show v ∈ H \ {w} from ⟨⟨vn,hv⟩,Ne.symm h⟩) hh))

end

end IndependentSwitching
