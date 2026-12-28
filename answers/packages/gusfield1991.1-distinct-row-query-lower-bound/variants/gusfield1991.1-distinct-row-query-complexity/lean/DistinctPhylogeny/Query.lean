module

public import DistinctPhylogeny.Defs

@[expose] public section

namespace DistinctPhylogeny

@[simp] theorem mem_support {R C : Type*} [Fintype R]
    (M : Data R C) (c : C) (r : R) : r ∈ support M c ↔ M c r = true := by
  simp [support]

@[simp] theorem flip_at {R C : Type*} [DecidableEq R] [DecidableEq C]
    (M : Data R C) (p : C × R) : input (flip M p) p = !(input M p) := by
  simp [input, flip]

theorem flip_away {R C : Type*} [DecidableEq R] [DecidableEq C]
    (M : Data R C) (p q : C × R) (h : q ≠ p) :
    input (flip M p) q = input M q := by
  simp [input, flip, h]

theorem QueryTree.eval_eq_of_agree {Q : Type*} [DecidableEq Q]
    (T : QueryTree Q) (x y : Q → Bool)
    (h : ∀ p ∈ T.probes x, x p = y p) : T.eval x = T.eval y := by
  induction T with
  | answer b => rfl
  | query p f t ihf iht =>
    have hp : x p = y p := h p (by simp [QueryTree.probes])
    cases hx : x p
    · have hy : y p = false := hp.symm.trans hx
      simp only [QueryTree.eval, hx, hy, Bool.false_eq_true, ↓reduceIte]
      apply ihf
      intro q hq
      exact h q (by simp [QueryTree.probes, hx, hq])
    · have hy : y p = true := hp.symm.trans hx
      simp only [QueryTree.eval, hx, hy, ↓reduceIte]
      apply iht
      intro q hq
      exact h q (by simp [QueryTree.probes, hx, hq])

theorem correct_probes_certificate {R C : Type*} [Fintype R]
    [DecidableEq R] [DecidableEq C] (T : QueryTree (C × R)) (hT : Correct T)
    (M : Data R C) (hd : DistinctRows M) (hc : Compatible M) :
    PositiveCertificate M (T.probes (input M)) := by
  intro N hN hagree
  apply (hT N hN).mp
  rw [← T.eval_eq_of_agree (input M) (input N) hagree]
  exact (hT M hd).mpr hc

theorem sensitive_subset_certificate {R C : Type*} [Fintype R]
    [DecidableEq R] [DecidableEq C] (M : Data R C)
    (A S : Finset (C × R))
    (hA : ∀ p ∈ A, DistinctRows (flip M p) ∧ ¬Compatible (flip M p))
    (hS : PositiveCertificate M S) : A ⊆ S := by
  intro p hp
  by_contra hnot
  apply (hA p hp).2
  apply hS (flip M p) (hA p hp).1
  intro q hq
  exact (flip_away M p q (by intro h; subst q; exact hnot hq)).symm

theorem sensitive_query_bound {R C : Type*} [Fintype R]
    [DecidableEq R] [DecidableEq C] (T : QueryTree (C × R)) (hT : Correct T)
    (M : Data R C) (hd : DistinctRows M) (hc : Compatible M)
    (A : Finset (C × R))
    (hA : ∀ p ∈ A, DistinctRows (flip M p) ∧ ¬Compatible (flip M p)) :
    A.card ≤ (T.probes (input M)).card := by
  apply Finset.card_le_card
  exact sensitive_subset_certificate M A _ hA (correct_probes_certificate T hT M hd hc)

theorem incompatible_of_witness {R C : Type*} [Fintype R]
    (M : Data R C) (a b : C) (x y z : R)
    (hxa : M a x = true) (hxb : M b x = true)
    (hya : M a y = true) (hyb : M b y = false)
    (hza : M a z = false) (hzb : M b z = true) : ¬Compatible M := by
  intro h
  rcases h a b with hab | hba | hdis
  · have := hab (by simpa using hya)
    simp [mem_support, hyb] at this
  · have := hba (by simpa using hzb)
    simp [mem_support, hza] at this
  · exact Finset.disjoint_left.mp hdis (by simpa using hxa) (by simpa using hxb)

end DistinctPhylogeny
