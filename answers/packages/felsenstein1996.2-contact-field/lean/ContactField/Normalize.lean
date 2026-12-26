module

public import ContactField.Likelihood

public section

open scoped BigOperators

namespace ContactField

noncomputable section

variable {n : ℕ} {H : Type} [Fintype H]

private def truncated (m : Model (n + 1) H) : Model n H where
  initial := m.initial
  transition i := m.transition i.castSucc
  emission i := m.emission i.castSucc
  contacts := ∅
  potential _ _ _ := 1

private theorem sum_snoc (f : (Fin (n + 1) → H) → ℝ) :
    (∑ z, f z) = ∑ h : H, ∑ z : Fin n → H, f (Fin.snoc z h) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.snocEquiv (fun _ => H)).symm _ _ (by simp [Fin.snocEquiv])

omit [Fintype H] in
private theorem snoc_single (z : Fin 0 → H) (h : H) : @Fin.snoc 0 (fun _ => H) z h 0 = h := by
  rfl

omit [Fintype H] in
private theorem chain_snoc (m : Model (n + 1) H) (z : Fin (n + 1) → H) (h : H) :
    m.chainWeight (Fin.snoc z h) =
      (truncated m).chainWeight z * m.transition (Fin.last n) (z (Fin.last n)) h := by
  unfold Model.chainWeight
  rw [Fin.prod_univ_castSucc]
  have hs (i : Fin n) : i.castSucc.succ = i.succ.castSucc := rfl
  simp only [truncated, Fin.succ_last, hs, Fin.snoc_last, Fin.snoc_castSucc, mul_assoc]
  rfl

private theorem chain_sum (m : Model n H) (initial : (∑ h, m.initial h) = 1)
    (transition : ∀ i h, (∑ x, m.transition i h x) = 1) :
    (∑ z, m.chainWeight z) = 1 := by
  induction n with
  | zero =>
    rw [sum_snoc]
    simpa [Model.chainWeight, snoc_single] using initial
  | succ n ih =>
    rw [sum_snoc, Finset.sum_comm]
    simp_rw [chain_snoc, ← Finset.mul_sum, transition, mul_one]
    exact ih (truncated m) initial (fun i h => transition i.castSucc h)

private theorem chain_nonnegative (m : Model n H) (valid : m.valid)
    (z : Fin (n + 1) → H) : 0 ≤ m.chainWeight z :=
  mul_nonneg (valid.1 _) (Finset.prod_nonneg fun i _ => valid.2.2.1 i _ _)

private theorem contact_positive (m : Model n H) (valid : m.valid)
    (z : Fin (n + 1) → H) : 0 < ∏ e ∈ m.contacts, m.potential e (z e.1) (z e.2) :=
  Finset.prod_pos fun e he => (valid.2.2.2.2.1 e he).2 _ _

theorem normalizer_positive (m : Model n H) (valid : m.valid) : 0 < m.normalizer := by
  have hsum := chain_sum m valid.2.1 valid.2.2.2.1
  have hex : ∃ z, 0 < m.chainWeight z := by
    by_contra! hn
    have h := Finset.sum_nonpos (s := Finset.univ) fun z _ => hn z
    linarith
  obtain ⟨z, hz⟩ := hex
  have hw (a : Fin (n + 1) → H) : 0 ≤ m.weight a :=
    mul_nonneg (chain_nonnegative m valid a) (contact_positive m valid a).le
  have hwt : 0 < m.weight z := mul_pos hz (contact_positive m valid z)
  exact hwt.trans_le (Finset.single_le_sum (fun a _ => hw a) (Finset.mem_univ z))

private def observed (m : Model n H) (z : Fin (n + 1) → H) : ℝ :=
  m.chainWeight z * ∏ i, m.emission i (z i)

omit [Fintype H] in
private theorem observed_snoc (m : Model (n + 1) H) (z : Fin (n + 1) → H) (h : H) :
    observed m (Fin.snoc z h) =
      observed (truncated m) z * m.transition (Fin.last n) (z (Fin.last n)) h *
        m.emission (Fin.last (n + 1)) h := by
  unfold observed
  rw [chain_snoc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, truncated]
  ring

private theorem forward_prefix (m : Model (n + 1) H) (k : ℕ) (hk : k ≤ n) (h : H) :
    m.forwardEntry k h = (truncated m).forwardEntry k h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    have hkn : k < n := hk
    have hks : k < n + 1 := by omega
    simp [Model.forwardEntry, hkn, hks, ih (Nat.le_of_lt hkn), truncated]

private theorem forward_last (m : Model n H) (h : H) :
    m.forwardEntry n h = ∑ z : Fin n → H, observed m (Fin.snoc z h) := by
  induction n generalizing h with
  | zero => simp [Model.forwardEntry, observed, Model.chainWeight, snoc_single]
  | succ n ih =>
    have hidx : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [Model.forwardEntry, dite_eq_left (Nat.lt_succ_self n), sum_snoc]
    simp only [hidx, Fin.succ_last, observed_snoc, Fin.snoc_last]
    simp_rw [forward_prefix m n le_rfl]
    simp_rw [ih (truncated m)]
    simp_rw [← Finset.sum_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring

theorem normalized_likelihood {n : ℕ} {H : Type} [Fintype H] [Nonempty H]
    (m : Model n H) (valid : m.valid) :
    0 < m.normalizer ∧ (∑ z, m.hiddenPrior z) = 1 ∧
    m.likelihood = m.evidence / m.normalizer ∧
    ((∀ e ∈ m.contacts, ∀ h h', m.potential e h h' = 1) →
      m.normalizer = 1 ∧ m.likelihood = m.forwardLikelihood) := by
  have hn := normalizer_positive m valid
  refine ⟨hn, ?_, likelihood_ratio m, ?_⟩
  · change (∑ z, m.weight z / m.normalizer) = 1
    rw [← Finset.sum_div]
    exact div_self hn.ne'
  · intro neutral
    have hweight (z : Fin (n + 1) → H) : m.weight z = m.chainWeight z := by
      simp [Model.weight, Finset.prod_congr rfl fun e he => neutral e he (z e.1) (z e.2)]
    have hn1 : m.normalizer = 1 := by
      simp only [Model.normalizer, hweight]
      exact chain_sum m valid.2.1 valid.2.2.2.1
    refine ⟨hn1, ?_⟩
    rw [likelihood_ratio, hn1, div_one]
    simp only [Model.evidence, hweight, Model.forwardLikelihood, forward_last]
    exact sum_snoc (observed m)

end

end ContactField
