module

public import Discordance.ClockDefs

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace Discordance.Proof

variable {V I : Type*} [AddCommGroup V] [Module ℝ V]

lemma eliminate_relation (Q : V →ₗ[ℝ] V) (e v : V) (he : e ≠ 0) (hq : Q e = 0)
    (W : Submodule ℝ V) (hv : v ∉ W) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    (hi : Function.Injective s) (x : I → V) (hx : ∀ i, x i ∈ W)
    (hr : ∀ i, Q (x i) = s i • x i - s i • v)
    (T : Finset I) (c : ℝ) (a : I → ℝ)
    (hm : c • e + ∑ i ∈ T, a i • x i = 0) : c = 0 ∧ ∀ i ∈ T, a i = 0 := by
  induction T using Finset.induction_on generalizing c a with
  | empty => simpa [he] using hm
  | @insert k T hk ih =>
    let b (i) := a i * s i
    have heq : ∑ i ∈ insert k T, b i • x i = (∑ i ∈ insert k T, b i) • v := by
      have h := congrArg Q hm
      simp only [map_add, map_smul, map_sum, hq, smul_zero, zero_add, map_zero, hr,
        smul_sub, smul_smul, sum_sub_distrib, ← Finset.sum_smul] at h
      exact sub_eq_zero.mp h
    have hsum : (∑ i ∈ insert k T, b i) = 0 := by
      by_contra hn
      apply hv
      rw [← W.smul_mem_iff hn, ← heq]
      exact W.sum_mem (fun i _ => W.smul_mem _ (hx i))
    rw [hsum, zero_smul] at heq
    let d (i) := b i - s k * a i
    have hreduce : (-(s k * c)) • e + ∑ i ∈ T, d i • x i = 0 := by
      have hdk : d k = 0 := by simp [d, b, mul_comm]
      have he' : ∑ i ∈ insert k T, d i • x i = ∑ i ∈ T, d i • x i := by
        rw [sum_insert hk, hdk, zero_smul, zero_add]
      rw [← he']
      simp only [d, sub_smul, sum_sub_distrib, heq, zero_sub, neg_smul, ← smul_smul,
        ← smul_sum, ← neg_add, ← smul_add, hm, smul_zero, neg_zero]
    obtain ⟨hc, hd⟩ := ih _ _ hreduce
    have hz (i) (h : i ∈ T) : a i = 0 := by
      have hn : s i ≠ s k := fun eq => hk (hi eq ▸ h)
      have he : a i * (s i - s k) = 0 := by
        rw [mul_sub, mul_comm (a i) (s k)]
        exact hd i h
      exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hn)
    have hb : ∑ i ∈ T, b i = 0 := sum_eq_zero fun i h => by simp [b, hz i h]
    rw [sum_insert hk, hb, add_zero] at hsum
    have ha : a k = 0 := (mul_eq_zero.mp hsum).resolve_right (hs k).ne'
    refine ⟨(mul_eq_zero.mp (neg_eq_zero.mp hc)).resolve_left (hs k).ne', fun i h => ?_⟩
    rcases mem_insert.mp h with rfl | h'
    · exact ha
    · exact hz i h'

lemma invariant_span (Q : V →ₗ[ℝ] V) (P : I → V)
    (h : ∀ i, Q (P i) ∈ Submodule.span ℝ (Set.range P)) :
    ∀ x ∈ Submodule.span ℝ (Set.range P), Q x ∈ Submodule.span ℝ (Set.range P) := by
  intro x hx
  let W := Submodule.span ℝ (Set.range P)
  induction hx using Submodule.span_induction with
  | mem x h' => obtain ⟨i, rfl⟩ := h'; exact h i
  | zero => rw [map_zero]; exact W.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact W.smul_mem _ hx

lemma invariant_solve [FiniteDimensional ℝ V] (W : Submodule ℝ V) (Q : V →ₗ[ℝ] V)
    (h : ∀ x ∈ W, Q x ∈ W) (t : ℝ) (hi : Function.Injective (t • (LinearMap.id : V →ₗ[ℝ] V) - Q))
    (v : V) (hv : v ∈ W) (x : V) (heq : Q x = t • x - t • v) : x ∈ W := by
  let C := t • (LinearMap.id : V →ₗ[ℝ] V) - Q
  have hm : ∀ x ∈ W, C x ∈ W := fun x hx => W.sub_mem (W.smul_mem _ hx) (h x hx)
  let D : W →ₗ[ℝ] W := C.restrict hm
  have hd : Function.Injective D :=
    fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hd ⟨t • v, W.smul_mem _ hv⟩
  have he : y.val = x := by
    apply hi
    exact (show C y.val = t • v from congrArg Subtype.val hy).trans
      (show (t • v) = t • x - Q x by rw [heq, sub_sub_cancel])
  exact he ▸ y.property

variable [FiniteDimensional ℝ V] [Fintype I]

/-- `lem:resolvent` A known common null vector saves one resolvent sample. -/
theorem resolvent_span (Q : V →ₗ[ℝ] V) (e v : V) (he : e ≠ 0) (hq : Q e = 0)
    (s : I → ℝ) (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (hcard : Module.finrank ℝ V ≤ Fintype.card I + 1)
    (x : I → V) (hr : ∀ i, Q (x i) = s i • x i - s i • v)
    (L : V →ₗ[ℝ] ℝ) (hle : L e = 0) (hl : ∀ i, L (x i) = 0)
    (t : ℝ) (hinj : Function.Injective (t • (LinearMap.id : V →ₗ[ℝ] V) - Q))
    (y : V) (hy : Q y = t • y - t • v) : L y = 0 := by
  let P : Option I → V := fun j => j.elim e x
  let W := Submodule.span ℝ (Set.range P)
  have hx (i) : x i ∈ W := Submodule.subset_span ⟨some i, rfl⟩
  have hv : v ∈ W := by
    by_contra hn
    have hp : LinearIndependent ℝ P := by
      apply Fintype.linearIndependent_iff.mpr
      intro a hm j
      rw [Fintype.sum_option] at hm
      obtain ⟨h₀, h₁⟩ := eliminate_relation Q e v he hq W hn s hs hi x hx hr univ
        (a none) (fun i => a (some i)) hm
      cases j with
      | none => exact h₀
      | some i => exact h₁ i (mem_univ i)
    have heq : W = ⊤ := hp.span_eq_top_of_card_eq_finrank
      (le_antisymm hp.fintype_card_le_finrank (by simpa using hcard))
    exact hn (heq.symm ▸ Submodule.mem_top)
  have hm : ∀ x ∈ W, Q x ∈ W := by
    apply invariant_span Q P
    intro i
    cases i with
    | none => exact (show Q e ∈ W by rw [hq]; exact W.zero_mem)
    | some i =>
      change Q (x i) ∈ W
      rw [hr]
      exact W.sub_mem (W.smul_mem _ (hx i)) (W.smul_mem _ hv)
  have hk : W ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro z ⟨j, rfl⟩
    cases j with
    | none => exact hle
    | some i => exact hl i
  exact hk (invariant_solve W Q hm t hinj v hv y hy)

end Discordance.Proof
