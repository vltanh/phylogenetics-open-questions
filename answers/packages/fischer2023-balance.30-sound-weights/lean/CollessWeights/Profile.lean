module

public import CollessWeights.Defs

@[expose] public section
namespace CollessWeights
open scoped BigOperators

theorem profile_nil (k : ℕ) : profile k [] = 0 := rfl

theorem profile_cons (k d : ℕ) (w : List ℕ) :
    profile k (d::w) = (if k = d then 1 else 0) + d * profile k w := rfl

theorem profile_zero_of_not_mem (k : ℕ) (w : List ℕ) (hk : k ∉ w) :
    profile k w = 0 := by
  induction w with
  | nil => rfl
  | cons d w ih =>
      have hkd : k ≠ d := fun he => hk (List.mem_cons.mpr (Or.inl he))
      have hkw : k ∉ w := fun hw => hk (List.mem_cons.mpr (Or.inr hw))
      simp [profile, hkd, ih hkw]

theorem profile_append (k : ℕ) (u v : List ℕ) :
    profile k (u++v) = profile k u + u.prod * profile k v := by
  induction u with
  | nil => simp [profile]
  | cons d u ih =>
      simp only [List.cons_append, profile, ih, List.prod_cons, Nat.mul_add]
      ring

theorem profile_lt_product (w : List ℕ) (hw : allowed w) (k : ℕ) :
    profile k w < w.prod := by
  induction w with
  | nil => simp [profile]
  | cons d w ih =>
      have hd := hw d (by simp)
      have ht := ih (fun i hi => hw i (by simp [hi]))
      have hstep := Nat.mul_le_mul_left d (Nat.succ_le_of_lt ht)
      rw [Nat.mul_succ] at hstep
      rw [profile, List.prod_cons]
      split <;> omega

theorem last_degree_dominates (w : List ℕ) (d k : ℕ) (hw : allowed w) (hk : k ≠ d) :
    profile k (w++[d]) < profile d (w++[d]) := by
  rw [profile_append,profile_append]
  simp [profile, hk]
  have ht := profile_lt_product w hw k
  omega

private theorem sum_profile_cons (g : ℕ → ℝ) (d : ℕ) (w : List ℕ) :
    (∑ k ∈ (d::w).toFinset, (profile k (d::w) : ℝ) * g k) =
      g d + (d:ℝ) * ∑ k ∈ w.toFinset, (profile k w : ℝ) * g k := by
  simp only [List.toFinset_cons, profile, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Nat.cast_mul, add_mul, mul_assoc, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have he : (∑ k ∈ insert d w.toFinset, if k = d then g k else 0) = g d := by simp
  rw [he]
  by_cases hd : d ∈ w
  · simp [List.mem_toFinset.mpr hd]
  · rw [Finset.sum_insert (by simpa using hd)]
    simp [profile_zero_of_not_mem d w hd]

theorem degree_conservation (w : List ℕ) :
    (∑ k ∈ w.toFinset, (profile k w : ℝ) * ((k:ℝ)-1)) = (w.prod:ℝ)-1 := by
  induction w with
  | nil => simp
  | cons d w ih =>
      rw [sum_profile_cons, ih, List.prod_cons, Nat.cast_mul]
      ring

theorem adjusted_size (f : ℕ → ℝ) (w : List ℕ) (hw : allowed w) :
    fsize f (regular w) = profileSize f w := by
  induction w with
  | nil => simp [regular, fsize, profileSize]
  | cons d w ih =>
      have ht : allowed w := fun a ha => hw a (by simp [ha])
      simp only [regular, fsize, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, profileSize] at *
      rw [sum_profile_cons, ih ht]
      unfold adjusted
      ring

theorem prod_eq_of_profiles (u v : List ℕ) (hu : allowed u) (hv : allowed v)
    (h : ∀ k, 2 ≤ k → profile k u = profile k v) : u.prod = v.prod := by
  let s := u.toFinset ∪ v.toFinset
  have extend (w : List ℕ) (hw : w.toFinset ⊆ s) :
      (∑ k ∈ w.toFinset, (profile k w : ℝ) * ((k:ℝ)-1)) =
        ∑ k ∈ s, (profile k w : ℝ) * ((k:ℝ)-1) := by
    apply Finset.sum_subset hw
    intro k _ hk
    simp [profile_zero_of_not_mem k w (by simpa using hk)]
  have he : (∑ k ∈ s, (profile k u : ℝ) * ((k:ℝ)-1)) =
      ∑ k ∈ s, (profile k v : ℝ) * ((k:ℝ)-1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hmem : k ∈ u ∨ k ∈ v := by simpa [s] using hk
    rw [h k (hmem.elim (hu k) (hv k))]
  rw [← extend u Finset.subset_union_left, ← extend v Finset.subset_union_right,
    degree_conservation, degree_conservation] at he
  have he' : (u.prod:ℝ) = v.prod := by linarith
  exact_mod_cast he'

theorem recover_profile (u v : List ℕ) (hu : allowed u) (hv : allowed v)
    (eqP : ∀ k, 2 ≤ k → profile k u = profile k v) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
      cases v using List.reverseRecOn with
      | nil => rfl
      | append_singleton v b =>
          have hb := hv b (by simp)
          have he := eqP b hb
          rw [profile_nil, profile_append] at he
          have hv' : allowed v := fun k hk => hv k (by simp [hk])
          have h := profile_lt_product v hv' b
          simp [profile] at he
          exfalso
          omega
  | append_singleton u a ih =>
      have ha := hu a (by simp)
      have hu' : allowed u := fun k hk => hu k (by simp [hk])
      cases v using List.reverseRecOn with
      | nil =>
          have he := eqP a ha
          rw [profile_nil, profile_append] at he
          have h := profile_lt_product u hu' a
          change profile a u + u.prod * profile a [a] = 0 at he
          have h1 : profile a [a] = 1 := by simp [profile]
          simp only [h1, mul_one] at he
          omega
      | append_singleton v b =>
          have hb := hv b (by simp)
          have hv' : allowed v := fun k hk => hv k (by simp [hk])
          have hab : a = b := by
            by_contra h
            have hU := last_degree_dominates u a b hu' (Ne.symm h)
            have hV := last_degree_dominates v b a hv' h
            have h1 := eqP a ha
            have h2 := eqP b hb
            omega
          subst b
          have hp := prod_eq_of_profiles _ _ hu hv eqP
          simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hp
          have hp' : u.prod = v.prod := Nat.eq_of_mul_eq_mul_right (by omega) hp
          have ht : ∀ k, 2 ≤ k → profile k u = profile k v := by
            intro k hk
            have h := eqP k hk
            rw [profile_append, profile_append, hp'] at h
            omega
          rw [ih v hu' hv' ht]

end CollessWeights
