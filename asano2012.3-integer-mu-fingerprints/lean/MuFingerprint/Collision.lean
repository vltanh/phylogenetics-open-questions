module

public import MuFingerprint.Defs

@[expose] public section

namespace MuFingerprint

open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

theorem sample_hash_update {Q : ℕ} (v : Vector α) (w : Sample α Q)
    (a : α) (c : Fin Q) :
    linearHash v (fun b => ((Function.update w a c b).val : ℤ)) =
      linearHash v (fun b => ((w b).val : ℤ)) +
        (v a : ℤ) * ((c.val : ℤ) - ((w a).val : ℤ)) := by
  classical
  unfold linearHash
  calc
    _ = ∑ b, ((v b : ℤ) * ((w b).val : ℤ) +
        if b = a then (v a : ℤ) * ((c.val : ℤ) - ((w a).val : ℤ)) else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : b = a
      · subst b
        simp only [Function.update_same, if_pos rfl]
        ring
      · simp [Function.update_apply, h, Ne.symm h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- Lemma 3.1: the exact finite-sample collision bound. The proof changes one
coordinate on a collision sample; nonzero integer coefficients guarantee
injectivity, with no characteristic assumption or bound on the coefficients. -/
theorem scalar_collision_count {Q : ℕ} (v u : Vector α) (hne : v ≠ u) :
    (scalarCollisions Q v u).card * Q ≤ Q ^ Fintype.card α := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ u a := by
    by_contra! h
    exact hne (funext h)
  let S := {w : Sample α Q // w ∈ scalarCollisions Q v u}
  let fill : S × Fin Q → Sample α Q := fun p => Function.update p.1.1 a p.2
  have hinj : Function.Injective fill := by
    rintro ⟨⟨w, hw⟩, c⟩ ⟨⟨z, hz⟩, d⟩ h
    have hcd : c = d := by simpa [fill] using congrFun h a
    subst d
    have hw' : linearHash v (fun b => ((w b).val : ℤ)) =
        linearHash u (fun b => ((w b).val : ℤ)) :=
      (Finset.mem_filter.mp hw).2
    have hz' : linearHash v (fun b => ((z b).val : ℤ)) =
        linearHash u (fun b => ((z b).val : ℤ)) :=
      (Finset.mem_filter.mp hz).2
    have heq := congrArg
      (fun r : Sample α Q => linearHash v (fun b => ((r b).val : ℤ)) -
        linearHash u (fun b => ((r b).val : ℤ))) h
    change
      linearHash v (fun b => ((Function.update w a c b).val : ℤ)) -
        linearHash u (fun b => ((Function.update w a c b).val : ℤ)) =
      linearHash v (fun b => ((Function.update z a c b).val : ℤ)) -
        linearHash u (fun b => ((Function.update z a c b).val : ℤ)) at heq
    simp only [sample_hash_update] at heq
    have hprod : ((v a : ℤ) - (u a : ℤ)) * ((c.val : ℤ) - ((w a).val : ℤ)) =
        ((v a : ℤ) - (u a : ℤ)) * ((c.val : ℤ) - ((z a).val : ℤ)) := by
      linear_combination heq - hw' + hz'
    have hcoeff : (v a : ℤ) - (u a : ℤ) ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast ha
    have hdiff := mul_left_cancel₀ hcoeff hprod
    have hva : (w a).val = (z a).val := by
      have hval : ((w a).val : ℤ) = ((z a).val : ℤ) := by linarith
      exact_mod_cast hval
    have hwz : w = z := by
      funext b
      by_cases hb : b = a
      · subst b; exact Fin.ext hva
      · have hh := congrFun h b
        simpa [fill, Function.update_apply, hb, Ne.symm hb] using hh
    apply Prod.ext
    · exact Subtype.ext hwz
    · rfl
  have hc := Fintype.card_le_of_injective fill hinj
  simpa [S, Fintype.card_prod, Fintype.card_fun] using hc

/-- Lemma 3.2: independent coordinates amplify the pairwise guarantee. -/
theorem pair_collision_count (Q t : ℕ) (v u : Vector α) :
    (pairCollisions Q t v u).card * Q ^ t ≤ (Q ^ Fintype.card α) ^ t := by
  classical
  by_cases h : v = u
  · simp [pairCollisions, h]
  · rw [pairCollisions, if_neg h, Fintype.card_piFinset_const, ← mul_pow]
    exact Nat.pow_le_pow_left (scalar_collision_count v u h) t

@[simp] theorem orderedPairs_card (M : ℕ) :
    (orderedPairs M).card = M.choose 2 := by
  simpa [orderedPairs] using (Fintype.card_product_filter_lt (α := Fin M))

/-- Theorem 3.3: exact uniform finite bound for simultaneous collisions among
every pair of M vectors, with multiplicities and arbitrary targets allowed. -/
theorem bad_sample_count {M : ℕ} (Q t : ℕ) (v : Fin M → Vector α) :
    (badSamples Q t v).card * Q ^ t ≤ M.choose 2 * (Q ^ Fintype.card α) ^ t := by
  classical
  calc
    _ ≤ (∑ p ∈ orderedPairs M, (pairCollisions Q t (v p.1) (v p.2)).card) * Q ^ t :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ p ∈ orderedPairs M,
        (pairCollisions Q t (v p.1) (v p.2)).card * Q ^ t := Finset.sum_mul ..
    _ ≤ ∑ _p ∈ orderedPairs M, (Q ^ Fintype.card α) ^ t :=
      Finset.sum_le_sum (fun p _ => pair_collision_count Q t (v p.1) (v p.2))
    _ = _ := by simp

theorem mem_pairCollisions_iff {Q t : ℕ} (v u : Vector α)
    (W : Fin t → Sample α Q) :
    W ∈ pairCollisions Q t v u ↔ v ≠ u ∧ fingerprint v W = fingerprint u W := by
  classical
  by_cases h : v = u
  · simp [pairCollisions, h]
  · simp [pairCollisions, h, Fintype.mem_piFinset, scalarCollisions,
      fingerprint, funext_iff]

theorem collision_free_of_not_bad {M Q t : ℕ} (v : Fin M → Vector α)
    (W : Fin t → Sample α Q) (hW : W ∉ badSamples Q t v) :
    ∀ i j, fingerprint (v i) W = fingerprint (v j) W → v i = v j := by
  classical
  intro i j heq
  by_contra hne
  have hij : i ≠ j := by intro h; exact hne (congrArg v h)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · apply hW
    apply Finset.mem_biUnion.mpr
    exact ⟨(i, j), by simp [orderedPairs, hlt],
      (mem_pairCollisions_iff _ _ _).mpr ⟨hne, heq⟩⟩
  · apply hW
    apply Finset.mem_biUnion.mpr
    exact ⟨(j, i), by simp [orderedPairs, hgt],
      (mem_pairCollisions_iff _ _ _).mpr ⟨Ne.symm hne, heq.symm⟩⟩

end MuFingerprint
