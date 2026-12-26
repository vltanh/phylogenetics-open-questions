import ThreeStateFitch.PolynomialBox

/-! The box norm depends only on the evaluation function after collecting equal exponents. -/
namespace PolynomialBox

noncomputable section
variable {d : ℕ}

private def keys (p : Poly d) := p.map Term.expo

private lemma mem_insert_keys (t : Term d) (p : Poly d) (a : Fin d → ℕ) :
    a ∈ keys (insertTerm t p) ↔ a = t.expo ∨ a ∈ keys p := by
  induction p with
  | nil => simp [insertTerm,keys]
  | cons u p ih =>
    by_cases h : ∀ i, t.expo i = u.expo i
    · rw [insertTerm, if_pos h]
      simp [keys,funext h]
    · rw [insertTerm, if_neg h]
      change a ∈ u.expo :: keys (insertTerm t p) ↔ a = t.expo ∨ a ∈ u.expo :: keys p
      rw [List.mem_cons, ih, List.mem_cons, or_left_comm]

private lemma nodup_insert_keys (t : Term d) (p : Poly d) (h : (keys p).Nodup) :
    (keys (insertTerm t p)).Nodup := by
  induction p with
  | nil => simp [insertTerm, keys]
  | cons u p ih =>
    by_cases he : ∀ i, t.expo i = u.expo i
    · rw [insertTerm, if_pos he]
      exact h
    · rw [insertTerm, if_neg he]
      change (u.expo :: keys p).Nodup at h
      change (u.expo :: keys (insertTerm t p)).Nodup
      rw [List.nodup_cons] at h ⊢
      rw [mem_insert_keys]
      exact ⟨not_or.mpr ⟨fun heq => he (congrFun heq.symm), h.1⟩, ih h.2⟩

private lemma nodup_normalize (p : Poly d) : (keys (normalize p)).Nodup := by
  induction p with
  | nil => simp [normalize,keys]
  | cons t p ih => exact nodup_insert_keys t _ ih

private def idx (a : Fin d → ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

private def formal : Poly d → MvPolynomial (Fin d) ℝ
  | [] => 0
  | t :: p => MvPolynomial.monomial (idx t.expo) (t.coeff : ℝ) + formal p

private lemma formal_eval (p : Poly d) (x : Fin d → ℝ) :
    MvPolynomial.eval x (formal p) = eval p x := by
  induction p with
  | nil => simp [formal,eval]
  | cons t p ih =>
    rw [formal, map_add, ih, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [eval,termEval,monomial,idx]

private lemma absent (p : Poly d) (a : Fin d → ℕ) (h : a ∉ keys p) :
    (formal p).coeff (idx a) = 0 := by
  induction p with
  | nil => simp [formal]
  | cons t p ih =>
    change a ∉ t.expo :: keys p at h
    rw [List.mem_cons,not_or] at h
    rw [formal,MvPolynomial.coeff_add,MvPolynomial.coeff_monomial,ih h.2]
    simp [idx, Ne.symm h.1]

private def weight (p : Poly d) (r : Fin d → ℚ) (a : Fin d → ℕ) : ℝ :=
  |(formal p).coeff (idx a)| * ∏ i, (r i : ℝ) ^ a i

private lemma sum_weight (p : Poly d) (r : Fin d → ℚ) (h : (keys p).Nodup) :
    (radiusNorm p r : ℝ) = ∑ a ∈ (keys p).toFinset, weight p r a := by
  induction p with
  | nil => simp [keys,radiusNorm]
  | cons t p ih =>
    change (t.expo :: keys p).Nodup at h
    rw [List.nodup_cons] at h
    have he : keys (t :: p) = t.expo :: keys p := rfl
    rw [he,List.toFinset_cons,Finset.sum_insert (by simpa using h.1),
      radiusNorm,Rat.cast_add,cast_radiusTerm,ih h.2]
    congr 1
    · simp [weight,formal,MvPolynomial.coeff_monomial,absent p _ h.1]
    · apply Finset.sum_congr rfl
      intro a ha
      have hn : t.expo ≠ a := by
        rintro rfl
        exact h.1 (List.mem_toFinset.mp ha)
      simp [weight,formal,MvPolynomial.coeff_monomial,idx,hn]

private lemma sum_superset (p : Poly d) (r : Fin d → ℚ) (h : (keys p).Nodup)
    (s : Finset (Fin d → ℕ)) (hs : (keys p).toFinset ⊆ s) :
    (radiusNorm p r : ℝ) = ∑ a ∈ s, weight p r a := by
  rw [sum_weight p r h]
  refine Finset.sum_subset hs ?_
  intro a _ ha
  simp [weight, absent p a (by simpa using ha)]

theorem norm_unique (p q : Poly d) (r : Fin d → ℚ)
    (hq : (q.map Term.expo).Nodup) (he : ∀ x, eval p x = eval q x) :
    radiusNorm (normalize p) r = radiusNorm q r := by
  have hf : formal (normalize p) = formal q := by
    apply MvPolynomial.funext
    intro x
    rw [formal_eval,formal_eval,eval_normalize,he]
  let s := (keys (normalize p)).toFinset ∪ (keys q).toFinset
  apply Rat.cast_injective (α := ℝ)
  rw [sum_superset _ r (nodup_normalize p) s Finset.subset_union_left,
    sum_superset _ r hq s Finset.subset_union_right]
  simp only [weight,hf]

end
end PolynomialBox
