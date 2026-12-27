import PairCertificates.Incidence
import PairCertificates.Cost

namespace PairCertificates

universe u
variable {V : Type u} [DecidableEq V]

def Queried (Q : Finset (DesignQuery V)) (r s : DesignRow V) : Prop := {r, s} ∈ Q

theorem queried_symmetric (Q : Finset (DesignQuery V)) : Symmetric (Queried Q) := by
  intro r s h
  simpa only [Queried, Finset.pair_comm] using h

def expandedSupport (H : ℕ → Finset (DesignRow V)) (p : ℕ → DesignRow V)
    (i : ℕ) : Finset (DesignRow V) :=
  if i % 3 = 0 then H (i / 3) else
    if i % 3 = 1 then {p (i / 3), DesignRow.connector (i / 3)}
      else {DesignRow.connector (i / 3), p (i / 3 + 1)}

theorem expanded_topic (H : ℕ → Finset (DesignRow V)) (p : ℕ → DesignRow V) (i : ℕ) :
    expandedSupport H p (3 * i) = H i := by
  simp [expandedSupport]

theorem expanded_first (H : ℕ → Finset (DesignRow V)) (p : ℕ → DesignRow V) (i : ℕ) :
    expandedSupport H p (3 * i + 1) = {p i, DesignRow.connector i} := by
  have hd : (3 * i + 1) / 3 = i := by omega
  have hm : (3 * i + 1) % 3 = 1 := by omega
  simp [expandedSupport, hd, hm]

theorem expanded_second (H : ℕ → Finset (DesignRow V)) (p : ℕ → DesignRow V) (i : ℕ) :
    expandedSupport H p (3 * i + 2) = {DesignRow.connector i, p (i + 1)} := by
  have hd : (3 * i + 2) / 3 = i := by omega
  have hm : (3 * i + 2) % 3 = 2 := by omega
  simp [expandedSupport, hd, hm]

theorem expanded_adjacent (H : ℕ → Finset (DesignRow V)) (p : ℕ → DesignRow V)
    {k : ℕ} (hk : 0 < k) (hp : ∀ i < k, p i ∈ H i) :
    ∀ i, i + 1 < 3 * k - 2 →
      ∃ z, z ∈ expandedSupport H p i ∧ z ∈ expandedSupport H p (i + 1) := by
  intro i hi
  have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hm with hm | hm | hm
  · have he : i = 3 * (i / 3) := by omega
    have hj : i / 3 < k := by omega
    refine ⟨p (i / 3), ?_, ?_⟩
    · simpa [expandedSupport, hm] using hp (i / 3) hj
    · have he' : i + 1 = 3 * (i / 3) + 1 := by omega
      rw [he', expanded_first]
      simp
  · have he : i = 3 * (i / 3) + 1 := by omega
    refine ⟨DesignRow.connector (i / 3), ?_, ?_⟩
    · conv_lhs => rw [he, expanded_first]
      simp
    · have he' : i + 1 = 3 * (i / 3) + 2 := by omega
      rw [he', expanded_second]
      simp
  · have he : i = 3 * (i / 3) + 2 := by omega
    have hj : i / 3 + 1 < k := by omega
    refine ⟨p (i / 3 + 1), ?_, ?_⟩
    · conv_lhs => rw [he, expanded_second]
      simp
    · have he' : i + 1 = 3 * (i / 3 + 1) := by omega
      rw [he', expanded_topic]
      exact hp _ hj

theorem expanded_connected_iff (H : ℕ → Finset (DesignRow V))
    (p : ℕ → DesignRow V) (Q : Finset (DesignQuery V))
    {k : ℕ} (hk : 0 < k) (hp : ∀ i j, p i ≠ DesignRow.connector j) :
    (∀ i < 3 * k - 2, SupportConnected (Queried Q) (expandedSupport H p i)) ↔
      (∀ i < k, SupportConnected (Queried Q) (H i)) ∧
      (∀ i < k - 1, Queried Q (p i) (DesignRow.connector i) ∧
        Queried Q (DesignRow.connector i) (p (i + 1))) := by
  constructor
  · intro hc
    constructor
    · intro i hi
      have h := hc (3 * i) (by omega)
      simpa only [expanded_topic] using h
    · intro i hi
      have h₁ := hc (3 * i + 1) (by omega)
      have h₂ := hc (3 * i + 2) (by omega)
      rw [expanded_first] at h₁
      rw [expanded_second] at h₂
      exact ⟨(pair_connected_iff (queried_symmetric Q) (hp i i)).mp h₁,
        (pair_connected_iff (queried_symmetric Q) (Ne.symm (hp (i + 1) i))).mp h₂⟩
  · rintro ⟨hc, hg⟩ i hi
    have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hm with hm | hm | hm
    · have he : i = 3 * (i / 3) := by omega
      rw [he, expanded_topic]
      exact hc _ (by omega)
    · have he : i = 3 * (i / 3) + 1 := by omega
      rw [he, expanded_first]
      exact (pair_connected_iff (queried_symmetric Q) (hp _ _)).mpr
        (hg (i / 3) (by omega)).1
    · have he : i = 3 * (i / 3) + 2 := by omega
      rw [he, expanded_second]
      exact (pair_connected_iff (queried_symmetric Q) (Ne.symm (hp _ _))).mpr
        (hg (i / 3) (by omega)).2

theorem guarded_identification_iff (H : ℕ → Finset (DesignRow V))
    (p : ℕ → DesignRow V) (Q : Finset (DesignQuery V))
    {k : ℕ} (hk : 0 < k) (hp : ∀ i < k, p i ∈ H i)
    (hn : ∀ i j, p i ≠ DesignRow.connector j) :
    Identifies (incidenceData (3 * k - 2) (expandedSupport H p))
      (Queried Q) (incidenceAlignment (3 * k - 2) (expandedSupport H p)) ↔
      (∀ i < k, SupportConnected (Queried Q) (H i)) ∧
      (∀ i < k - 1, Queried Q (p i) (DesignRow.connector i) ∧
        Queried Q (DesignRow.connector i) (p (i + 1))) := by
  rw [incidence_chain_identification_iff (queried_symmetric Q) (expanded_adjacent H p hk hp)]
  exact expanded_connected_iff H p Q hk hn

theorem base_connected_iff (Q : Finset (DesignQuery V)) {e : Finset V}
    (he : e.card = 2) : SupportConnected (Queried Q) (baseQuery e) ↔ baseQuery e ∈ Q := by
  rcases Finset.card_eq_two.mp he with ⟨u, v, huv, rfl⟩
  have hne : DesignRow.vertex u ≠ DesignRow.vertex v := by
    intro h; cases h; exact huv rfl
  simpa [baseQuery, Queried] using pair_connected_iff (queried_symmetric Q) hne

theorem triangle_connected_iff (Q : Finset (DesignQuery V)) {e : Finset V}
    (he : e.card = 2) (hb : baseQuery e ∈ Q) :
    SupportConnected (Queried Q) (insert DesignRow.backbone (baseQuery e)) ↔
      ∃ v ∈ e, spoke v ∈ Q := by
  rcases Finset.card_eq_two.mp he with ⟨u, v, huv, rfl⟩
  have hne₁ : (DesignRow.backbone : DesignRow V) ≠ DesignRow.vertex u := by simp
  have hne₂ : (DesignRow.backbone : DesignRow V) ≠ DesignRow.vertex v := by simp
  have huvQ : Queried Q (DesignRow.vertex u) (DesignRow.vertex v) := by
    simpa [baseQuery, Queried] using hb
  simpa [baseQuery, Queried, spoke] using
    triple_connected_iff (queried_symmetric Q) hne₁ hne₂ huvQ

end PairCertificates
