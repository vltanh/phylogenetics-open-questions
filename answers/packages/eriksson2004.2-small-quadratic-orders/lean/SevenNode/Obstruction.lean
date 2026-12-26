module

public import SevenNode.Fiber

@[expose] public section

open Finset MvPolynomial
open scoped BigOperators

namespace SevenNode

private def gradeOfExponent : (Fin 4 →₀ ℕ) →+ Grade where
  toFun m := m
  map_zero' := by ext i; simp
  map_add' := by intro a b; ext i; simp

private noncomputable def gradeLift :
    MvPolynomial (Fin 4) ℂ →+* AddMonoidAlgebra ℂ Grade :=
  AddMonoidAlgebra.mapDomainRingHom ℂ gradeOfExponent

private noncomputable def tagged : LargerPoly →+* AddMonoidAlgebra ℂ Grade :=
  gradeLift.comp largerMap

private noncomputable def observe : LargerPoly →+* ℂ := by
  classical
  exact MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun s => if largerColumn s = B then 1 else 0)

private noncomputable def readGrades : AddMonoidAlgebra ℂ Grade →+ ℂ where
  toFun p := p.coeff 0 + p.coeff B + p.coeff (B + B)
  map_zero' := by simp
  map_add' := by intro f g; simp; ring

private theorem gradeLift_monomial (e : Fin 4 →₀ ℕ) (r : ℂ) :
    gradeLift (MvPolynomial.monomial e r) = AddMonoidAlgebra.single (e : Grade) r := by
  exact AddMonoidAlgebra.mapDomain_single

private theorem tagged_C (r : ℂ) : tagged (MvPolynomial.C r) = AddMonoidAlgebra.single 0 r := by
  rw [tagged, RingHom.comp_apply, largerMap, eval₂Hom_C, ← monomial_zero']
  exact gradeLift_monomial 0 r

private theorem tagged_X (s : LargerState) :
    tagged (MvPolynomial.X s) = AddMonoidAlgebra.single (largerColumn s) 1 := by
  let e := Finsupp.equivFunOnFinite.symm (largerColumn s)
  have h : (∏ i : Fin 4, (MvPolynomial.X (R := ℂ) i) ^ largerColumn s i) =
      MvPolynomial.monomial e 1 := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  simp only [tagged, RingHom.comp_apply, largerMap, eval₂Hom_X', h]
  exact gradeLift_monomial e 1

private theorem sum_largerColumn (s : LargerState) :
    (∑ i : Fin 4, largerColumn s i) = 18 := by
  let f (e : Fin 18) : Fin 4 :=
    ⟨2 * (s (largerParents e)).val + (s e.succ).val, by
      have h₁ := (s (largerParents e)).isLt
      have h₂ := (s e.succ).isLt
      omega⟩
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin 18)))
    (t := (univ : Finset (Fin 4))) (f := f) (fun _ _ => mem_univ _)
  have hf (i : Fin 4) : largerColumn s i = (univ.filter (fun e : Fin 18 => f e = i)).card := by
    unfold largerColumn
    congr 1
  simpa only [hf, card_univ, Fintype.card_fin] using h.symm

private theorem small_exponents (e : LargerState →₀ ℕ) (h : e.sum (fun _ n => n) ≤ 2) :
    e = 0 ∨ (∃ s, e = Finsupp.single s 1) ∨
      ∃ s t, e = Finsupp.single s 1 + Finsupp.single t 1 := by
  classical
  have he : (Finsupp.toMultiset e).card ≤ 2 := by rw [Finsupp.card_toMultiset]; exact h
  have hback : (Finsupp.toMultiset e).toFinsupp = e := Finsupp.toMultiset_toFinsupp e
  interval_cases hc : (Finsupp.toMultiset e).card
  · left
    rw [Multiset.card_eq_zero.mp hc, Multiset.toFinsupp_zero] at hback
    exact hback.symm
  · right; left
    obtain ⟨s, hs⟩ := Multiset.card_eq_one.mp hc
    rw [hs, Multiset.toFinsupp_singleton] at hback
    exact ⟨s, hback.symm⟩
  · right; right
    obtain ⟨s, t, ht⟩ := Multiset.card_eq_two.mp hc
    have hadd : ({s, t} : Multiset LargerState) = {s} + {t} :=
      (Multiset.singleton_add _ _).symm
    rw [ht, hadd, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
      Multiset.toFinsupp_singleton] at hback
    exact ⟨s, t, hback.symm⟩

private theorem read_single (g : Grade) (r : ℂ) :
    readGrades (AddMonoidAlgebra.single g r) =
      (if g = 0 then r else 0) + (if g = B then r else 0) + (if g = B + B then r else 0) := by
  classical
  simp [readGrades, Finsupp.single_apply]

private theorem observe_C (r : ℂ) : observe (MvPolynomial.C r) = r := by
  simp [observe]

private theorem observe_X (s : LargerState) :
    observe (MvPolynomial.X s) = if largerColumn s = B then 1 else 0 := by
  classical
  simp [observe, eval₂Hom_X']

private theorem read_low_monomial (e : LargerState →₀ ℕ) (r : ℂ)
    (h : e.sum (fun _ n => n) ≤ 2) :
    observe (MvPolynomial.monomial e r) = readGrades (tagged (MvPolynomial.monomial e r)) := by
  classical
  have hb₀ : (B : Grade) ≠ 0 := by decide
  have hb₁ : B + B ≠ (0 : Grade) := by decide
  have hsB : (∑ i : Fin 4, B i) = 18 := by decide
  rcases small_exponents e h with rfl | ⟨s, rfl⟩ | ⟨s, t, rfl⟩
  · simp [monomial_zero', observe_C, tagged_C, read_single, Ne.symm hb₀, Ne.symm hb₁]
  · have hz : largerColumn s ≠ 0 := by
      intro hh
      have hs := sum_largerColumn s
      simp [hh] at hs
    have hd : largerColumn s ≠ B + B := by
      intro hh
      have hs := sum_largerColumn s
      rw [hh] at hs
      norm_num [Pi.add_apply, sum_add_distrib, hsB] at hs
    simp only [← C_mul_X_pow_eq_monomial, pow_one, map_mul, observe_C, observe_X, tagged_C, tagged_X,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one, read_single, hz, hd, ite_false, zero_add, add_zero]
    split_ifs <;> simp
  · have hz : largerColumn s + largerColumn t ≠ 0 := by
      intro he
      have hs : (∑ i : Fin 4, (largerColumn s + largerColumn t) i) = 36 := by
        simp [Pi.add_apply, sum_add_distrib, sum_largerColumn]
      rw [he] at hs
      simp at hs
    have hnot : largerColumn s + largerColumn t ≠ B := by
      intro he
      have hs : (∑ i : Fin 4, (largerColumn s + largerColumn t) i) = 36 := by
        simp [Pi.add_apply, sum_add_distrib, sum_largerColumn]
      rw [he, hsB] at hs
      omega
    have hm : MvPolynomial.monomial (Finsupp.single s 1 + Finsupp.single t 1) r =
        MvPolynomial.C r * MvPolynomial.X s * MvPolynomial.X t := by
      rw [monomial_add_single, ← C_mul_X_pow_eq_monomial]
      simp
    simp only [hm, map_mul, observe_C, observe_X, tagged_C, tagged_X,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one, read_single, hz, hnot, ite_false, zero_add]
    by_cases hs : largerColumn s + largerColumn t = B + B
    · obtain ⟨h₁, h₂⟩ := pair_degree_B hs
      simp [h₁, h₂]
    · have hf : ¬(largerColumn s = B ∧ largerColumn t = B) := by
        rintro ⟨hl, hr⟩
        exact hs (by rw [hl, hr])
      by_cases h₁ : largerColumn s = B
      · have h₂ : largerColumn t ≠ B := fun h₂ => hf ⟨h₁, h₂⟩
        simp only [ite_eq_left h₁, ite_eq_right h₂, ite_eq_right hs, mul_zero]
      · simp only [ite_eq_right h₁, ite_eq_right hs, mul_zero, zero_mul]

private theorem low_in_observe_kernel : degreeAtMostTwo ⊆ RingHom.ker observe := by
  intro p hp
  have he : observe p = readGrades (tagged p) := by
    rw [p.as_sum]
    simp only [map_sum]
    exact sum_congr rfl (fun e he => read_low_monomial e _ (hp.2 e he))
  have hz : largerMap p = 0 := RingHom.mem_ker.mp hp.1
  exact RingHom.mem_ker.mpr (by simp [he, tagged, hz])

theorem larger_no_quadratic_basis :
    ¬ ∃ G : Set LargerPoly, G ⊆ degreeAtMostTwo ∧ Ideal.span G = largerIdeal := by
  rintro ⟨G, hG, hspan⟩
  let p : LargerPoly := (MvPolynomial.X witnessA) ^ 2 * MvPolynomial.X witnessC -
    (MvPolynomial.X witnessB) ^ 3
  have hMem : p ∈ largerIdeal := by
    obtain ⟨ha, hb, hc⟩ := binary_witness_columns
    apply RingHom.mem_ker.mpr
    simp only [p, map_sub, map_pow, map_mul, largerMap, eval₂Hom_X', ha, hb, hc, sub_eq_zero]
    simp [A, B, C, Fin.prod_univ_succ]
    ring
  have hKill : p ∈ RingHom.ker observe :=
    (Ideal.span_le.mpr (hG.trans low_in_observe_kernel)) (hspan.symm ▸ hMem)
  have hnz : observe p ≠ 0 := by
    obtain ⟨ha, hb, hc⟩ := binary_witness_columns
    have hneA : A ≠ B := by decide
    have hneC : C ≠ B := by decide
    simp [p, observe_X, ha, hb, hc, hneA, hneC]
  exact hnz (RingHom.mem_ker.mp hKill)

end SevenNode
