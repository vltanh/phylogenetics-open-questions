module

public import DistanceSplit.Main
public import DistanceSplit.Null

@[expose] public section

namespace DistanceSplit

open Finset

/-- `lem:weights` The product law has total mass one. -/
theorem weight_sum {H : Type*} [Fintype H] [DecidableEq H] (g : H → ℝ) :
    ∑ s, switchingWeight g s = 1 := by
  have h := Fintype.prod_sum (fun (i : H) (b : Bool) => if b then g i else 1 - g i)
  simpa [switchingWeight,Fintype.sum_bool] using h.symm

/-- `lem:fixed` Substituting fixed lengths commutes with inheritance evaluation. -/
theorem eval_specialize {H E : Type*} (l : E → ℝ)
    (p : MvPolynomial (H ⊕ E) ℝ) (g : H → ℝ) :
    MvPolynomial.eval g (specialize l p) = MvPolynomial.eval (Sum.elim g l) p := by
  unfold specialize
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  have hi : (MvPolynomial.eval g).comp MvPolynomial.C = RingHom.id ℝ := by
    ext
    simp
  rw [hi, MvPolynomial.eval₂_id]
  congr 2
  funext i
  cases i <;> simp

/-- `lem:fixed` Every admissible length assignment preserves nonvanishing as a polynomial in inheritance. -/
theorem fixed_nonzero {Q H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ q s, 0 < pathLength (t q) l s)
    (hm : ∀ q, Mixed (top q)) :
    specialize l (exceptionPoly p t top) ≠ 0 := by
  simp only [exceptionPoly,map_prod]
  refine prod_ne_zero_iff.mpr fun q _ => prod_ne_zero_iff.mpr fun k _ => ?_
  let i := pairLeft k
  let j := pairRight k
  have hij : i ≠ j := pair_indices_distinct k
  obtain ⟨u,v,huv⟩ := hm q
  obtain ⟨s,hs⟩ : ∃ s, top q s = i ∨ top q s = j := by
    rcases two_topologies_hit_pair _ _ _ _ hij huv with h | h | h | h
    · exact ⟨u,.inl h⟩
    · exact ⟨u,.inr h⟩
    · exact ⟨v,.inl h⟩
    · exact ⟨v,.inr h⟩
  intro hz
  have he := congrArg (MvPolynomial.eval (boundary s)) hz
  rw [eval_specialize,difference_at_boundary,map_zero] at he
  rcases hs with hs | hs
  · simp [statePair,hs,i,pair_indices_distinct] at he
    linarith [ht q s]
  simp [statePair,hs,j,(pair_indices_distinct k).symm] at he
  linarith [ht q s]

/-- `thm:generic` Both the joint and every fixed-length exception have null zero sets and dense complements. -/
theorem regular_exception {Q H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : Q → (H → Bool) → E → ℝ) (top : Q → (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ q s, 0 < pathLength (t q) l s)
    (hm : ∀ q, Mixed (top q)) :
    Regular (exceptionPoly p t top) ∧ Regular (specialize l (exceptionPoly p t top)) :=
  ⟨regular_poly _ (exception_polynomial_nonzero p t top l ht hm),
   regular_poly _ (fixed_nonzero p t top l ht hm)⟩

/-- `lem:pattern` A common topology passes its four-point test. -/
theorem resolved_if_common {T : Type*} [Fintype T] [Nonempty T]
    (w p t : T → ℝ) (q : T → Fin 3) (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (i : Fin 3) (hc : ∀ s, q s = i) :
    Resolved (meanPair w p t q) i := by
  obtain ⟨j,k,hij,hik,hjk⟩ :=
    (show ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k by decide) i
  obtain ⟨h,h'⟩ := one_topology_four_point w p t q i j k hw ht hc hij hik
  exact ⟨j,k,hij,hik,hjk,h.le,h'⟩

/-- `lem:pattern` An absent topology forces every passing orientation to be common. -/
theorem common_if_missing {T : Type*} [Fintype T]
    (w p t : T → ℝ) (q : T → Fin 3) (hw : ∀ s, 0 < w s) (ht : ∀ s, 0 < t s)
    (hm : ∃ m, ∀ s, q s ≠ m)
    (i : Fin 3) (hr : Resolved (meanPair w p t q) i) : ∀ s, q s = i := by
  obtain ⟨m,h⟩ := hm
  obtain ⟨j,k,hij,hik,hjk,hle,he⟩ := hr
  intro s
  have hs : ∃ u, q u = q s := ⟨s,rfl⟩
  have ha := (two_topology_unique_max w p t q _ _ m hw ht hs hs h).1
  have hall : ∀ x, x = i ∨ x = j ∨ x = k :=
    (show ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ x, x = i ∨ x = j ∨ x = k by decide)
    _ _ _ hij hik hjk
  have hb : meanPair w p t q m ≤ meanPair w p t q j := by
    rcases hall m with rfl | rfl | rfl
    · exact hle
    · exact le_rfl
    exact he.ge
  rcases hall (q s) with he' | he' | he'
  · exact he'
  · rw [he'] at ha
    exact False.elim (ha.not_ge hb)
  rw [he', ← he] at ha
  exact False.elim (ha.not_ge hb)

/-- `thm:agreement` An absent topology gives exact agreement between four-point tests and common orientations. -/
theorem pointwise_agreement {H E : Type*}
    [Fintype H] [DecidableEq H] [Fintype E]
    (p t : (H → Bool) → E → ℝ) (q : (H → Bool) → Fin 3)
    (l : E → ℝ) (ht : ∀ s, 0 < pathLength t l s)
    (g : H → ℝ) (h₀ : ∀ i, 0 < g i) (h₁ : ∀ i, g i < 1)
    (hm : ∃ m, ∀ s, q s ≠ m) : Agreement g l p t q := by
  have hw := switching_weight_positive g h₀ h₁
  exact fun i => ⟨common_if_missing _ _ _ _ hw ht hm i, resolved_if_common _ _ _ _ hw ht i⟩

/-- `thm:agreement` Agreement holds for every quartet off the mixed-quartet exception. -/
theorem generic_agreement {Q R H E : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype E]
    (p t : R → (H → Bool) → E → ℝ) (top : R → (H → Bool) → Fin 3)
    (f : Q → R) (hm : ∀ r, Mixed (top r) → ∃ q, f q = r)
    (g : H → ℝ) (h₀ : ∀ i, 0 < g i) (h₁ : ∀ i, g i < 1)
    (l : E → ℝ) (ht : ∀ r s, 0 < pathLength (t r) l s)
    (he : MvPolynomial.eval g (specialize l (exceptionPoly (p ∘ f) (t ∘ f) (top ∘ f))) ≠ 0)
    (r : R) : Agreement g l (p r) (t r) (top r) := by
  by_cases hh : Mixed (top r)
  · obtain ⟨q,rfl⟩ := hm r hh
    rw [eval_specialize] at he
    intro i
    refine ⟨?_, resolved_if_common _ _ _ _ (switching_weight_positive g h₀ h₁) (ht _) i⟩
    rintro ⟨j,k,_,_,hjk,h⟩
    exact False.elim (distinct_pair_sums_reject_four_point _
      (off_exception_pairwise _ _ _ g l he q) i j k hjk h)
  apply pointwise_agreement _ _ _ l (ht _) g h₀ h₁
  let u := fun _ : H => false
  obtain ⟨m,h⟩ := (show ∀ i : Fin 3, ∃ m, i ≠ m by decide) (top r u)
  exact ⟨m,fun s he' => hh ⟨u,s,by rwa [he']⟩⟩

end DistanceSplit
