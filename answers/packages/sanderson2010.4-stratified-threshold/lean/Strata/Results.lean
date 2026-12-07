module

public import Strata.Defs

public section

open scoped BigOperators
open Finset

namespace Strata

private theorem outside_range {n : ℕ} (hn : 4 ≤ n) (u : Fin 3 → Fin n) :
    ∃ v, ∀ a, u a ≠ v := by
  by_contra! h
  have card := Fintype.card_le_of_surjective u (fun v => by
    obtain ⟨a, ha⟩ := h v
    exact ⟨a, ha⟩)
  simp at card
  omega

private noncomputable def isolate {n : ℕ} (u : Fin 3 → Fin n) (x : Fin n) : Fin 4 := by
  classical
  exact if h : ∃ a, u a = x then h.choose.castSucc else Fin.last 3

private theorem isolate_input {n : ℕ} {u : Fin 3 → Fin n}
    (inj : Function.Injective u) (a : Fin 3) : isolate u (u a) = a.castSucc := by
  unfold isolate
  split
  next h => rw [inj h.choose_spec]
  next h => exact (h ⟨a, rfl⟩).elim

private theorem isolate_preimage {n : ℕ} {u : Fin 3 → Fin n} {a : Fin 3} {x : Fin n}
    (h : isolate u x = a.castSucc) : x = u a := by
  unfold isolate at h
  split at h
  next he => rw [← Fin.castSucc_inj.mp h]; exact he.choose_spec.symm
  next _ => exact (Fin.castSucc_ne_last a h.symm).elim

theorem cut_necessity {n k r : ℕ} (hn : 4 ≤ n) (M : Matrix n k) (h : Good M r) :
    Triples M r := by
  classical
  intro u inj
  obtain ⟨v, hv⟩ := outside_range hn u
  have surj : Function.Surjective (isolate u) := by
    intro a
    refine Fin.lastCases ?_ (fun b => ⟨u b, isolate_input inj b⟩) a
    exact ⟨v, by simp [isolate, hv]⟩
  refine (h (isolate u) surj).trans (card_le_card ?_)
  apply monotone_filter_right
  intro i _ cross a
  obtain ⟨x, hcolor, hx⟩ := cross a.castSucc
  simpa [isolate_preimage hcolor] using hx

private theorem face_seen {n k : ℕ} {M : Matrix n k} {rep : Fin 4 → Fin n}
    {a b : Fin 4} {i : Fin k} (face : Covers M (rep ∘ a.succAbove) i) (ne : b ≠ a) :
    M i (rep b) = true := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ne
  exact face j

theorem cut_sufficiency {n k r : ℕ} (M : Matrix n k) (hi : IntersectFour M) (ht : Triples M r) :
    Good M r := by
  classical
  intro f surj
  choose rep repColor using surj
  have injective : Function.Injective rep := fun a b e =>
    (repColor a).symm.trans ((congrArg f e).trans (repColor b))
  by_contra! tooFew
  have faceMiss (a : Fin 4) : ∃ i : Fin k, Covers M (rep ∘ a.succAbove) i ∧ ¬ Crosses M f i := by
    by_contra! allCross
    have enough := ht (rep ∘ a.succAbove) (injective.comp (Fin.succAbove_right_injective (p := a)))
    exact Nat.not_le_of_lt tooFew (enough.trans (card_le_card (monotone_filter_right _ (fun i _ => allCross i))))
  choose row face misses using faceMiss
  have missing (a : Fin 4) : ¬ HasColor M f (row a) a := by
    intro has
    apply misses a
    intro b
    by_cases e : b = a
    · subst b
      exact has
    · exact ⟨rep b, repColor b, face_seen (face a) e⟩
  have distinct : Function.Injective row := by
    intro a b eq
    by_contra ne
    exact missing b ⟨rep b, repColor b, eq ▸ face_seen (face a) (Ne.symm ne)⟩
  obtain ⟨x, common⟩ := hi row distinct
  exact missing (f x) ⟨x, rfl, common (f x)⟩

theorem cut_equivalence {n k r : ℕ} (hn : 4 ≤ n) (M : Matrix n k)
    (intersect : IntersectFour M) : Good M r ↔ Triples M r :=
  ⟨cut_necessity hn M, cut_sufficiency M intersect⟩

theorem erasure_equivalence {n k r : ℕ} (M : Matrix n k) :
    Good M r ↔ ∀ erased : Finset (Fin k), erased.card < r →
      ∀ f : Fin n → Fin 4, Function.Surjective f →
        ∃ i, i ∉ erased ∧ Crosses M f i := by
  classical
  constructor
  · intro good erased small f onto
    let crossed := univ.filter (Crosses M f)
    have missing : ¬ crossed ⊆ erased := by
      intro subset
      exact Nat.not_le_of_lt small ((good f onto).trans (card_le_card subset))
    obtain ⟨i, hi, survives⟩ := not_subset.mp missing
    exact ⟨i, survives, (mem_filter.mp hi).2⟩
  · intro robust f onto
    by_contra! small
    let crossed := univ.filter (Crosses M f)
    obtain ⟨i, survives, cross⟩ := robust crossed small f onto
    exact survives (mem_filter.mpr ⟨mem_univ i, cross⟩)

private theorem overlap_sum {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
    (shared : S → ℝ) (left : X → ℝ) (right : Y → ℝ)
    (matchesLeft : S → X → Prop) (matchesRight : S → Y → Prop) :
    overlapMass shared left right matchesLeft matchesRight =
      ∑ s, shared s * eventMass left (matchesLeft s) * eventMass right (matchesRight s) := by
  classical
  unfold overlapMass eventMass
  apply sum_congr rfl
  intro s _
  rw [mul_sum (univ : Finset X), sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases hl : matchesLeft s x <;> by_cases hr : matchesRight s y <;> simp [hl, hr]

private theorem rowHist_perm {R A : Type*} [Fintype R] (row : R → A) (perm : R ≃ R) (a : A) :
    rowHist (row ∘ perm) a = rowHist row a := by
  classical
  unfold rowHist
  refine card_bij (fun i _ => perm i) ?_ (fun i _ j _ eq => perm.injective eq) ?_
  · intro i
    simp
  · intro i hi
    exact ⟨perm.symm i, by simpa using hi, perm.apply_symm_apply i⟩

private theorem matching_rows {R A : Type*} [Fintype R] (x y : R → A)
    (same : rowHist x = rowHist y) : ∃ e : R ≃ R, ∀ i, x i = y (e i) := by
  classical
  let e (a : A) : {i // x i = a} ≃ {i // y i = a} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrFun same a)
  let perm := (Equiv.sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv y))
  exact ⟨perm, fun i => (e (x i) ⟨i, rfl⟩).property.symm⟩

private theorem completion_mass_of_row_perm {R S X : Type*} [Fintype R] [DecidableEq R] [Fintype X]
    (weight : X → ℝ) (shared : R → S) (perm : R ≃ R) (target : S × X → ℕ) :
    eventMass (fun completion : R → X => ∏ i, weight (completion i))
        (fun completion => rowHist (fun i => (shared (perm i), completion i)) = target) =
      eventMass (fun completion : R → X => ∏ i, weight (completion i))
        (fun completion => rowHist (fun i => (shared i, completion i)) = target) := by
  classical
  let reindex : (R → X) ≃ (R → X) :=
    ⟨fun x => x ∘ perm.symm, fun x => x ∘ perm, by intro x; ext i; simp, by intro x; ext i; simp⟩
  unfold eventMass
  refine Fintype.sum_equiv reindex _ _ fun completion => ?_
  have products : (∏ i, weight (completion i)) =
      ∏ i, weight (reindex completion i) :=
    Fintype.prod_equiv perm _ _ fun i => by simp [reindex]
  have histogram : rowHist (fun i => (shared (perm i), completion i)) =
      rowHist (fun i => (shared i, reindex completion i)) := by
    have rows : (fun i => (shared (perm i), completion i)) =
        (fun i => (shared i, reindex completion i)) ∘ perm := by
      funext i
      simp [reindex]
    rw [rows]
    exact funext (rowHist_perm (fun i => (shared i, reindex completion i)) perm)
  simp only [histogram, products]

theorem completion_mass_of_histogram {R S X : Type*} [Fintype R] [DecidableEq R] [Fintype X]
    (weight : X → ℝ) (shared other : R → S) (target : S × X → ℕ)
    (same : rowHist shared = rowHist other) :
    eventMass (fun completion : R → X => ∏ i, weight (completion i))
        (fun completion => rowHist (fun i => (shared i, completion i)) = target) =
      eventMass (fun completion : R → X => ∏ i, weight (completion i))
        (fun completion => rowHist (fun i => (other i, completion i)) = target) := by
  obtain ⟨perm, correspondence⟩ := matching_rows shared other same
  have eq : shared = other ∘ perm := funext correspondence
  rw [eq]
  exact completion_mass_of_row_perm weight other perm target

theorem overlap_identity {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
    (shared : S → ℝ) (left : X → ℝ) (right : Y → ℝ)
    (projection : S → Prop) [DecidablePred projection] (matchesLeft : S → X → Prop) (matchesRight : S → Y → Prop)
    (cLeft cRight : ℝ)
    (leftConst : ∀ s, eventMass left (matchesLeft s) = if projection s then cLeft else 0)
    (rightConst : ∀ s, eventMass right (matchesRight s) = if projection s then cRight else 0) :
    overlapMass shared left right matchesLeft matchesRight * eventMass shared projection =
      (∑ s, shared s * eventMass left (matchesLeft s)) *
        (∑ s, shared s * eventMass right (matchesRight s)) := by
  classical
  have leftMass : (∑ s, shared s * eventMass left (matchesLeft s)) =
      eventMass shared projection * cLeft := by
    unfold eventMass at *
    rw [sum_mul]
    apply sum_congr rfl
    intro s _
    rw [leftConst s]
    by_cases h : projection s <;> simp [h]
  have rightMass : (∑ s, shared s * eventMass right (matchesRight s)) =
      eventMass shared projection * cRight := by
    unfold eventMass at *
    rw [sum_mul]
    apply sum_congr rfl
    intro s _
    rw [rightConst s]
    by_cases h : projection s <;> simp [h]
  have intersection : overlapMass shared left right matchesLeft matchesRight =
      eventMass shared projection * cLeft * cRight := by
    rw [overlap_sum]
    unfold eventMass at *
    rw [sum_mul, sum_mul]
    apply sum_congr rfl
    intro s _
    rw [leftConst s, rightConst s]
    by_cases h : projection s <;> simp [h]
  rw [intersection, leftMass, rightMass]
  ring

private theorem eventMass_mono {Ω : Type*} [Fintype Ω] {weight : Ω → ℝ}
    (positive : ∀ x, 0 ≤ weight x) {a b : Ω → Prop} (imp : ∀ x, a x → b x) :
    eventMass weight a ≤ eventMass weight b := by
  classical
  unfold eventMass
  apply sum_le_sum
  intro x _
  by_cases hx : a x
  · simp [hx, imp x hx]
  · by_cases h : b x <;> simp [hx, h, positive x]

theorem projected_union_bound {Ω C J : Type*} [Fintype Ω] [Fintype C] [Nonempty J]
    (weight : Ω → ℝ) (positive : ∀ x, 0 ≤ weight x)
    (failure exception : Ω → Prop) (badType : C → Ω → Prop)
    (projection : C → J → Ω → Prop) (bound : C → J → ℝ)
    (cover : ∀ x, failure x → exception x ∨ ∃ t, badType t x)
    (restriction : ∀ t j x, badType t x → projection t j x)
    (massBound : ∀ t j, eventMass weight (projection t j) ≤ bound t j) :
    eventMass weight failure ≤ eventMass weight exception + ∑ t, ⨅ j, bound t j := by
  classical
  have unionBound : eventMass weight failure ≤ eventMass weight exception +
      ∑ t, eventMass weight (badType t) := by
    unfold eventMass
    rw [sum_comm (s := (univ : Finset C)), ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have nonnegative : ∀ t, 0 ≤ (if badType t x then weight x else 0) := fun t => by
      split <;> simp [positive x]
    have exceptionNonnegative : 0 ≤ (if exception x then weight x else 0) := by
      split <;> simp [positive x]
    by_cases h : failure x
    · rw [ite_eq_left h]
      rcases cover x h with hex | ⟨t, ht⟩
      · rw [ite_eq_left hex]
        exact le_add_of_nonneg_right (sum_nonneg fun t _ => nonnegative t)
      · have le := single_le_sum (fun t _ => nonnegative t) (mem_univ t)
        rw [ite_eq_left ht] at le
        exact le.trans (le_add_of_nonneg_left exceptionNonnegative)
    · rw [ite_eq_right h]
      exact add_nonneg exceptionNonnegative (sum_nonneg fun t _ => nonnegative t)
  apply unionBound.trans
  refine add_le_add (le_refl _) ?_
  apply sum_le_sum
  intro t _
  apply le_ciInf
  intro j
  exact (eventMass_mono positive (restriction t j)).trans (massBound t j)

end Strata
