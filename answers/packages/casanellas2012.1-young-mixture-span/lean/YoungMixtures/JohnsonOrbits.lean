import YoungMixtures.JohnsonStates

noncomputable section
open scoped BigOperators Classical

namespace YoungMixtures.Johnson

/-- Venn cells of the representatives inside the six distinguished ground symbols. -/
def profile : Fin 16 → Fin 8 → ℕ :=
  ![![4, 0, 0, 0, 0, 0, 0, 2],
    ![3, 0, 0, 1, 1, 0, 0, 1],
    ![2, 0, 0, 2, 2, 0, 0, 0],
    ![3, 0, 1, 0, 0, 1, 0, 1],
    ![3, 1, 0, 0, 0, 0, 1, 1],
    ![2, 1, 1, 0, 1, 0, 0, 1],
    ![3, 0, 0, 1, 0, 1, 1, 0],
    ![2, 0, 1, 1, 1, 1, 0, 0],
    ![2, 1, 0, 1, 1, 0, 1, 0],
    ![1, 1, 1, 1, 2, 0, 0, 0],
    ![2, 0, 2, 0, 0, 2, 0, 0],
    ![2, 1, 1, 0, 0, 1, 1, 0],
    ![1, 1, 2, 0, 1, 1, 0, 0],
    ![2, 2, 0, 0, 0, 0, 2, 0],
    ![1, 2, 1, 0, 1, 0, 1, 0],
    ![0, 2, 2, 0, 2, 0, 0, 0]]

set_option maxHeartbeats 3500000 in
/-- The three cardinality-two equations determine sixteen profiles on the seven nonempty cells. -/
theorem profile_classification (v : Fin 8 → ℕ)
    (h₀ : v 1 + v 3 + v 5 + v 7 = 2)
    (h₁ : v 2 + v 3 + v 6 + v 7 = 2)
    (h₂ : v 4 + v 5 + v 6 + v 7 = 2) :
    ∃ r : Fin 16, ∀ s : Fin 8, s ≠ 0 → v s = profile r s := by
  have h3 : v 3 ≤ 2 := by omega
  have h5 : v 5 ≤ 2 := by omega
  have h6 : v 6 ≤ 2 := by omega
  have h7 : v 7 ≤ 2 := by omega
  interval_cases e7 : v 7 <;> interval_cases e3 : v 3 <;>
    interval_cases e5 : v 5 <;> interval_cases e6 : v 6 <;>
    try omega
  all_goals
    simp only [Fin.exists_fin_succ, Fin.forall_fin_succ]
    norm_num [profile, e7, e3, e5, e6]
    omega

theorem profile_injective :
    Function.Injective (fun r : Fin 16 => fun s : Fin 7 => profile r s.succ) := by decide

theorem profile_total (r : Fin 16) : ∑ s, profile r s = 6 := by fin_cases r <;> decide

theorem count_as_sum {α : Type} [Fintype α] (x : Fin 3 → State α) (s : Fin 8) :
    count x s = ∑ a : α, if mask x a = s then 1 else 0 := by
  simp [count,Fintype.card_subtype]

@[simp] theorem mask_representative_right (q : ℕ) (r : Fin 16) (a : Fin q) :
    mask (representative q r) (Sum.inr a) = 0 := by
  fin_cases r <;> simp [mask,representative,edge]

private theorem left_mask_independent (q : ℕ) (r : Fin 16) (a : Fin 6) :
    mask (representative q r) (Sum.inl a) = mask (representative 0 r) (Sum.inl a) := by
  have membership (i : Fin 3) :
      Sum.inl a ∈ (representative q r i).val ↔ Sum.inl a ∈ (representative 0 r i).val := by
    fin_cases r <;> fin_cases i <;> simp [representative, edge]
  apply Fin.ext
  simp only [mask]
  split_ifs <;> simp_all

set_option maxHeartbeats 5000000 in
private theorem base_profile_count (r : Fin 16) (s : Fin 8) :
    (∑ a : Fin 6, if mask (representative 0 r) (Sum.inl a) = s then 1 else 0) =
      profile r s := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases r <;> fin_cases s <;>
    norm_num [representative, mask, edge, profile, Fin.succ]


@[simp] theorem count_representative (q : ℕ) (r : Fin 16) (s : Fin 8) :
    count (representative q r) s = profile r s + if s = 0 then q else 0 := by
  rw [count_as_sum,Fintype.sum_sum_type]
  simp_rw [mask_representative_right, left_mask_independent (q := q)]
  rw [base_profile_count]
  by_cases hs : s = 0
  · subst s
    simp
  · simp [hs, Ne.symm hs]

theorem exists_profile (q : ℕ) (x : Fin 3 → JState q) :
    ∃ r : Fin 16, ∀ s, s ≠ 0 → count x s = profile r s := by
  have h₀ := count_single x 0
  have h₁ := count_single x 1
  have h₂ := count_single x 2
  norm_num [bit, Fin.sum_univ_succ, Nat.testBit_eq_decide_div_mod_eq] at h₀ h₁ h₂
  exact profile_classification (count x) (by omega) (by omega) (by omega)

def orbitIndex (q : ℕ) (x : Fin 3 → JState q) : Fin 16 :=
  Classical.choose (exists_profile q x)

theorem orbitIndex_profile (q : ℕ) (x : Fin 3 → JState q) (s : Fin 8) (hs : s ≠ 0) :
    count x s = profile (orbitIndex q x) s :=
  Classical.choose_spec (exists_profile q x) s hs

theorem count_orbitIndex (q : ℕ) (x : Fin 3 → JState q) (s : Fin 8) :
    count x s = count (representative q (orbitIndex q x)) s := by
  by_cases hs : s = 0
  · subst s
    have hx := count_total x
    have hr := count_total (representative q (orbitIndex q x))
    have hh : ∀ t : Fin 7, count x t.succ =
        count (representative q (orbitIndex q x)) t.succ := by
      intro t
      rw [count_representative,if_neg (by exact Fin.succ_ne_zero t),add_zero]
      exact orbitIndex_profile q x t.succ (Fin.succ_ne_zero t)
    simp only [Fin.sum_univ_succ] at hx hr
    simp_rw [hh] at hx
    omega
  · rw [count_representative,if_neg hs,add_zero]
    exact orbitIndex_profile q x s hs

@[simp] theorem orbitIndex_representative (q : ℕ) (r : Fin 16) :
    orbitIndex q (representative q r) = r := by
  apply profile_injective
  funext s
  have h := orbitIndex_profile q (representative q r) s.succ (Fin.succ_ne_zero s)
  simpa only [count_representative,if_neg (Fin.succ_ne_zero s),add_zero] using h.symm

theorem orbitIndex_eq_iff_counts (q : ℕ) (x y : Fin 3 → JState q) :
    orbitIndex q x = orbitIndex q y ↔ ∀ s, count x s = count y s := by
  constructor
  · intro h s
    rw [count_orbitIndex q x s,count_orbitIndex q y s,h]
  · intro h
    apply profile_injective
    funext s
    change profile (orbitIndex q x) s.succ = profile (orbitIndex q y) s.succ
    rw [← orbitIndex_profile q x s.succ (Fin.succ_ne_zero s),
      ← orbitIndex_profile q y s.succ (Fin.succ_ne_zero s),h]

@[simp] theorem orbitIndex_statePerm (q : ℕ) (g : Equiv.Perm (Ground q))
    (x : Fin 3 → JState q) : orbitIndex q (fun i => statePerm g (x i)) = orbitIndex q x := by
  apply (orbitIndex_eq_iff_counts q _ _).mpr
  exact counts_statePerm g x

theorem orbitIndex_eq_iff_orbit (q : ℕ) (x y : Fin 3 → JState q) :
    orbitIndex q x = orbitIndex q y ↔ ∃ g ∈ group, y = g ∘ x := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := orbit_of_counts x y ((orbitIndex_eq_iff_counts q x y).mp h)
    exact ⟨statePerm g,statePerm_mem g,funext (fun i => (hg i).symm)⟩
  · rintro ⟨g,⟨σ,rfl⟩,rfl⟩
    exact (orbitIndex_statePerm q σ x).symm

theorem invariant_iff_orbit_constant {K : Type} (q : ℕ)
    (f : Tensor (JState q) (Fin 3) K) :
    TensorInvariant group f ↔ ∀ x y, orbitIndex q x = orbitIndex q y → f x = f y := by
  constructor
  · intro hf x y h
    obtain ⟨g,hg,rfl⟩ := (orbitIndex_eq_iff_orbit q x y).mp h
    exact (hf g hg x).symm
  · intro hf g hg x
    apply hf
    exact ((orbitIndex_eq_iff_orbit q x (g ∘ x)).mpr ⟨g,hg,rfl⟩).symm

end YoungMixtures.Johnson
