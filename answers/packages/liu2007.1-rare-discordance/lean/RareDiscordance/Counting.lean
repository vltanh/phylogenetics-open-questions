module

public import RareDiscordance.CountDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {m n : ℕ}

lemma sum_prepend {X : Type*} [Fintype X] {K : Type*} [AddCommMonoid K]
    (w : (Fin (n + 1) → X) → K) :
    ∑ z, w z = ∑ x, ∑ z : Fin n → X, w (prepend x z) := by
  rw [← (Fin.consEquiv (n := n) (fun _ => X)).sum_comp w, Fintype.sum_prod_type]
  rfl

lemma count_none (z : Fin n → Option (Fin m)) :
    countFlags (prepend none z) = countFlags z := by
  funext j
  rw [countFlags, Finset.card_filter, Fin.sum_univ_succ, countFlags, Finset.card_filter]
  simp [prepend]

lemma count_some (z : Fin n → Option (Fin m)) (g : Fin m) :
    countFlags (prepend (some g) z) = bump (countFlags z) g := by
  funext j
  rw [countFlags, Finset.card_filter, Fin.sum_univ_succ, bump, countFlags, Finset.card_filter]
  simp [prepend]

lemma total_bump (d : Counts m) (g : Fin m) : total (bump d g) = 1 + total d := by
  simp [total, bump, Finset.sum_add_distrib]

lemma bump_iff (u d : Counts m) (g : Fin m) :
    bump u g = d ↔ 0 < d g ∧ u = decAt d g := by
  constructor
  · rintro rfl
    refine ⟨by simp [bump], ?_⟩
    funext x
    by_cases he : x = g
    · subst x
      simp [decAt, bump, Nat.add_comm]
    · simp [decAt, bump, he, Ne.symm he]
  · rintro ⟨h, rfl⟩
    funext x
    by_cases he : x = g
    · subst x
      simp only [decAt, bump, ite_true]
      omega
    · simp [decAt, bump, he, Ne.symm he]

lemma weight_prepend (p : Law m) (eps : ℚ) (l : Likelihood m) (ls : List (Likelihood m))
    (f : Option (Fin m)) (z : Fin ls.length → Option (Fin m)) :
    explicitWeight p eps (l :: ls) (prepend f z) =
      flagFactor p eps l f * explicitWeight p eps ls z := by
  unfold explicitWeight
  erw [Fin.prod_univ_succ (fun i : Fin (ls.length + 1) =>
    flagFactor p eps ((l :: ls).get i) (prepend f z i))]
  rfl

lemma no_counts (d : Counts m) : total d = 0 ↔ (fun _ => 0) = d := by
  constructor
  · intro hd
    funext i
    have h := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Nat.eq_zero_of_le_zero (h.trans hd.le) |>.symm
  · rintro rfl
    simp [total]

/-- `thm:collapse` Count coefficients collect exactly the corresponding flagged paths. -/
theorem count_update_expansion {m : ℕ} (p : Law m) (eps : ℚ)
    (ls : List (Likelihood m)) (d : Counts m) :
    coefficients p eps ls d =
      ∑ z : Fin ls.length → Option (Fin m),
        if countFlags z = d then explicitWeight p eps ls z else 0 := by
  induction ls generalizing d with
  | nil =>
    have hc (z : Fin 0 → Option (Fin m)) : countFlags z = fun _ => 0 :=
      funext fun _ => by simp [countFlags]
    simp only [List.length_nil, hc, explicitWeight, coefficients, no_counts,
      Fintype.prod_empty, Fintype.sum_unique]
  | cons l ls ih =>
    erw [coefficients, sum_prepend (n := ls.length) (fun z : Fin (ls.length + 1) → Option (Fin m) =>
      if countFlags z = d then explicitWeight p eps (l :: ls) z else 0), Fintype.sum_option, ih, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [count_none, weight_prepend, flagFactor, mul_ite, mul_zero]
    · refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hd : 0 < d g
      · rw [ite_eq_left hd, ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [count_some, bump_iff, hd, true_and, weight_prepend, flagFactor,
          mul_ite, mul_zero]
      · simp only [count_some, bump_iff, hd, false_and, ite_false,
          Finset.sum_const_zero]

lemma count_bound (z : Fin n → Option (Fin m)) : total (countFlags z) ≤ n := by
  induction n with
  | zero => simp [total, countFlags]
  | succ n ih =>
    obtain ⟨⟨f,w⟩, rfl⟩ := (Fin.consEquiv (n := n) (fun _ => Option (Fin m))).surjective z
    change total (countFlags (prepend f w)) ≤ n + 1
    cases f with
    | none => rw [count_none]; exact Nat.le_succ_of_le (ih w)
    | some g => rw [count_some, total_bump, add_comm]; exact Nat.succ_le_succ (ih w)

lemma count_small (z : Fin n → Option (Fin m)) (g : Fin m) :
    countFlags z g < n + 1 := by
  have h := Finset.card_filter_le (s := Finset.univ) (fun i : Fin n => z i = some g)
  simpa [countFlags] using Nat.lt_succ_of_le h

lemma encode_counts (z : Fin n → Option (Fin m)) (w : Counts m → ℚ) :
    (∑ q : Fin m → Fin (n + 1),
      if countFlags z = valueCounts q then w (valueCounts q) else 0) = w (countFlags z) := by
  let t := fun g => (⟨countFlags z g, count_small z g⟩ : Fin (n + 1))
  rw [Finset.sum_eq_single t]
  · rw [ite_eq_left (show countFlags z = valueCounts t from rfl)]
    rfl
  · intro q _ hq
    exact ite_eq_right fun h => hq (funext fun g => Fin.ext (congrFun h g).symm)
  · simp

/-- `thm:collapse` The count cap and the flagged expansion give equal evidence. -/
theorem integrated_count_expansion {m : ℕ} (p : Law m) (eps : ℚ)
    (ls : List (Likelihood m)) (a : Counts m) (b : ℕ) :
    boundedEvidence p eps ls a b =
      ∑ z : Fin ls.length → Option (Fin m),
        if total (countFlags z) ≤ b then
          explicitWeight p eps ls z * dirichletMoment a (countFlags z)
        else 0 := by
  let term (q : Fin m → Fin (ls.length + 1)) (z : Fin ls.length → Option (Fin m)) :=
    if countFlags z = valueCounts q then
      (if total (valueCounts q) ≤ b then explicitWeight p eps ls z *
        dirichletMoment a (valueCounts q) else 0) else 0
  have h (q : Fin m → Fin (ls.length + 1)) :
      (if total (valueCounts q) ≤ b then coefficients p eps ls (valueCounts q) *
        dirichletMoment a (valueCounts q) else 0) = ∑ z, term q z := by
    rw [count_update_expansion, Finset.sum_mul]
    by_cases h : total (valueCounts q) ≤ b <;> simp [term, h, ite_mul]
  unfold boundedEvidence
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => encode_counts z
    (fun d => if total d ≤ b then explicitWeight p eps ls z * dirichletMoment a d else 0)

end RareDiscordance
