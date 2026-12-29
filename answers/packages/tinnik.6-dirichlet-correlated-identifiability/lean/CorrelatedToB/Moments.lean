module

public import CorrelatedToB.UrnDefs

@[expose] public noncomputable section

namespace CorrelatedToB

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC
open Finset Filter Topology
open scoped Classical

variable {P : Type*} [Fintype P] [DecidableEq P] {ρ : ℝ} {γ : P → ℝ} {e : P}

theorem moment_power (ρ : ℝ) (γ : P → ℝ) (e : P) (k : ℕ) :
    urnMoment ρ γ e (Polynomial.X ^ k) = allocationWeight ρ γ (fun _ : Fin k => e) := by
  rw [Polynomial.X_pow_eq_monomial,urnMoment,Polynomial.lsum_apply,
    Polynomial.sum_monomial_index _ _ (by exact map_zero _)]
  exact mul_one _

theorem moment_const (ρ : ℝ) (γ : P → ℝ) (e : P) (a : ℝ) :
    Transform (urnMoment ρ γ e) (fun _ => a) a := by
  refine ⟨Polynomial.C a,fun _ => Polynomial.eval_C,?_⟩
  rw [urnMoment,Polynomial.lsum_apply,Polynomial.sum_C_index (by exact map_zero _)]
  change allocationWeight ρ γ (fun _ : Fin 0 => e) * a = a
  simp [allocationWeight]

variable {L : Polynomial ℝ →ₗ[ℝ] ℝ} {f g : ℝ → ℝ} {x y : ℝ}

theorem transform_unique (h : Transform L f x) (h' : Transform L g y)
    (he : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = g t) :
    x = y := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := h'
  exact congrArg L (Polynomial.eq_of_infinite_eval_eq p q
    ((Set.Ioo_infinite zero_lt_one).mono fun t ht => (hp t).trans ((he t ht).trans (hq t).symm)))

theorem transform_sum {I : Type*} [Fintype I] {F : ℝ → I → ℝ} {Y : I → ℝ}
    (h : ∀ i, Transform L (fun t => F t i) (Y i)) :
    Transform L (fun t => ∑ i, F t i) (∑ i, Y i) := by
  unfold Transform at h
  choose p hp he using h
  refine ⟨∑ i, p i,?_,?_⟩
  · intro t
    rw [Polynomial.eval_finsetSum]
    exact sum_congr rfl fun i _ => hp i t
  rw [map_sum]
  exact sum_congr rfl fun i _ => he i

theorem transform_mul (h : Transform L f x) (a : ℝ) :
    Transform L (fun t => f t * a) (x * a) := by
  obtain ⟨p,hp,rfl⟩ := h
  refine ⟨a • p,fun t => ?_,?_⟩
  · rw [Polynomial.eval_smul,smul_eq_mul,hp,mul_comm]
  rw [map_smul,smul_eq_mul,mul_comm]

theorem binary_marginal {R : Type*} [Fintype R] [DecidableEq R] (a : R → P) (r : R) (hr : a r ≠ e)
    (hP : ∀ u w : P, u ≠ e → w ≠ e → u = w) (hρ : 0 ≤ ρ) (hγ : ∑ i, γ i = 1) :
    allocationWeight ρ γ a + allocationWeight ρ γ (Function.update a r e) =
      allocationWeight ρ γ (fun i : {i : R // i ≠ r} => a i.1) := by
  let j := @Subtype.val R (fun i => i ≠ r)
  let b := Function.update a r e
  have hb : b ∘ j = a ∘ j := funext fun i => Function.update_of_ne i.property _ _
  have hn : a ≠ b := fun h => hr ((congrFun h r).trans (Function.update_self _ _ _))
  have h := sum_allocationWeight_marginal hρ hγ j Subtype.val_injective (a ∘ j)
  rw [sum_eq_add_of_mem a b (mem_univ _) (mem_univ _) hn] at h
  · simp only [hb, ↓reduceIte] at h
    exact h
  intro c _ hc
  refine ite_eq_right ?_
  intro he
  have hsame (i) (hi : i ≠ r) : c i = a i := congrFun he ⟨i,hi⟩
  by_cases hc' : c r = e
  · apply hc.2
    funext i
    by_cases hi : i = r
    · subst i
      simpa [b] using hc'
    exact (hsame i hi).trans (Function.update_of_ne hi _ _).symm
  apply hc.1
  funext i
  by_cases hi : i = r
  · subst i
    exact hP _ _ hc' hr
  exact hsame i hi

theorem binary_product {R : Type*} [Fintype R] [DecidableEq R] (a : R → P) (r : R) (hr : a r ≠ e) (t : ℝ) :
    allocationWeight 0 (binaryBase e t) a +
        allocationWeight 0 (binaryBase e t) (Function.update a r e) =
      allocationWeight 0 (binaryBase e t) (fun i : {i : R // i ≠ r} => a i.1) := by
  simp only [allocationWeight_rho_zero]
  rw [← prod_erase_mul _ _ (mem_univ r),← prod_erase_mul univ
    (fun i => binaryBase e t (Function.update a r e i)) (mem_univ r)]
  have hh : ∏ i ∈ univ.erase r, binaryBase e t (Function.update a r e i) =
      ∏ i ∈ univ.erase r, binaryBase e t (a i) := by
    refine prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [hh,prod_subtype (p := fun i => i ≠ r) (F := inferInstance) (univ.erase r) (by simp),
    Function.update_self,← mul_add]
  simp [binaryBase,hr]

universe u

/-- `lem:moment` The binary urn functional sends each independent assignment polynomial to its correlated weight. -/
theorem binary_moment (hP : ∀ u w : P, u ≠ e → w ≠ e → u = w)
    (hρ : 0 ≤ ρ) (hγ : ∑ i, γ i = 1)
    {R : Type u} [Fintype R] (a : R → P) :
    Transform (urnMoment ρ γ e)
      (fun t => allocationWeight 0 (binaryBase e t) a) (allocationWeight ρ γ a) := by
  suffices aux : ∀ n : ℕ, ∀ {S : Type u} [Fintype S] (b : S → P),
      Fintype.card {i // b i ≠ e} ≤ n →
        Transform (urnMoment ρ γ e)
          (fun t => allocationWeight 0 (binaryBase e t) b) (allocationWeight ρ γ b) from
    aux _ a le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S inst b hn
    by_cases hall : ∀ i, b i = e
    · rw [show b = fun _ => e from funext hall]
      refine ⟨Polynomial.X ^ Fintype.card S,?_,?_⟩
      · intro t
        simp [allocationWeight_rho_zero,binaryBase]
      rw [moment_power]
      exact (allocationWeight_comp (Fintype.equivFin S) (fun _ => e)).symm
    push Not at hall
    obtain ⟨r,hr⟩ := hall
    let D := {i : S // i ≠ r}
    let b' := Function.update b r e
    have h1 : Fintype.card {i : D // b i.1 ≠ e} < Fintype.card {i // b i ≠ e} := by
      refine Fintype.card_lt_of_injective_of_notMem (b := ⟨r,hr⟩)
        (fun i => ⟨i.1.1,i.2⟩) ?_ ?_
      · exact fun _ _ hh => Subtype.ext (Subtype.ext (congrArg (fun j : {i // b i ≠ e} => j.1) hh))
      rintro ⟨i,hi⟩
      exact i.1.2 (congrArg Subtype.val hi)
    have hu (i) (hi : b' i ≠ e) : i ≠ r := fun he => hi (by simp [b',he])
    have h2 : Fintype.card {i // b' i ≠ e} < Fintype.card {i // b i ≠ e} := by
      refine Fintype.card_lt_of_injective_of_notMem (b := ⟨r,hr⟩)
        (fun i => ⟨i.1,fun he => i.2 ((Function.update_of_ne (hu _ i.2) _ _).trans he)⟩) ?_ ?_
      · exact fun _ _ hh => Subtype.ext (congrArg (fun j : {i // b i ≠ e} => j.1) hh)
      rintro ⟨i,hi⟩
      exact hu _ i.2 (congrArg Subtype.val hi)
    obtain ⟨p,hp,hv⟩ := ih _ (h1.trans_le hn) (fun i : D => b i.1) le_rfl
    obtain ⟨q,hq,hw⟩ := ih _ (h2.trans_le hn) b' le_rfl
    refine ⟨p - q,?_,?_⟩
    · intro t
      rw [Polynomial.eval_sub,hp,hq]
      exact sub_eq_of_eq_add (binary_product b r hr t).symm
    rw [map_sub,hv,hw]
    exact sub_eq_of_eq_add (binary_marginal b r hr hP hρ hγ).symm

end CorrelatedToB
