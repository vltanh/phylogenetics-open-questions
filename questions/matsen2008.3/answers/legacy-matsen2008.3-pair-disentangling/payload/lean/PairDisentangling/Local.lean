import PairDisentangling.Defs

namespace PairDisentangling

theorem five_code_determined :
    ∀ s t : Fin 15,
      (∀ i : Fin 4, fiveSplit s i.castSucc = fiveSplit t i.castSucc) →
      fiveSplit s 4 = fiveSplit t 4 := by
  decide

theorem five_disagreement {α : Type*} (p₀ p₁ : Profile α)
    (h₀ : LocalFive p₀) (h₁ : LocalFive p₁) (f : Fin 5 ↪ α)
    (hd : p₀ (fiveSet f 4) ≠ p₁ (fiveSet f 4)) :
    ∃ i : Fin 4, p₀ (fiveSet f i.castSucc) ≠ p₁ (fiveSet f i.castSucc) := by
  classical
  obtain ⟨s, hs⟩ := h₀ f
  obtain ⟨t, ht⟩ := h₁ f
  by_contra h
  push_neg at h
  have he : ∀ i : Fin 4, fiveSplit s i.castSucc = fiveSplit t i.castSucc := by
    intro i
    apply Finset.map_injective ⟨Finset.map f, Finset.map_injective f⟩
    exact (hs _).symm.trans ((h i).trans (ht _))
  apply hd
  rw [hs, ht, five_code_determined s t he]

theorem bridge_small : ∀ i j : Fin 4, ∀ k : Fin 3,
    ((bridge i j k.castSucc) ∪ (bridge i j k.succ)).card ≤ 6 := by
  decide

theorem bridge_endpoints (i j : Fin 4) :
    bridge i j 0 = anchorSet ∧ bridge i j 3 = targetSet := by
  unfold bridge
  split_ifs <;> simp

theorem seven_bridge (p₀ p₁ : Profile (Fin 7))
    (h₀ : LocalFive p₀) (h₁ : LocalFive p₁)
    (ha : p₀ anchorSet ≠ p₁ anchorSet)
    (hb : p₀ targetSet ≠ p₁ targetSet) :
    ∃ i j : Fin 4,
      (∀ k : Fin 4, p₀ (bridge i j k) ≠ p₁ (bridge i j k)) ∧
      (∀ k : Fin 3,
        ((bridge i j k.castSucc) ∪ (bridge i j k.succ)).card ≤ 6) := by
  have hl : fiveSet leftEmbedding 4 = anchorSet := by decide
  have hr : fiveSet rightEmbedding 4 = targetSet := by decide
  obtain ⟨i, hi⟩ := five_disagreement p₀ p₁ h₀ h₁ leftEmbedding
    (by simpa only [hl] using ha)
  obtain ⟨j, hj⟩ := five_disagreement p₀ p₁ h₀ h₁ rightEmbedding
    (by simpa only [hr] using hb)
  refine ⟨i, j, ?_, bridge_small i j⟩
  intro k
  fin_cases k <;> simp only [bridge]
  all_goals split_ifs
  all_goals first
    | simpa [leftSet, rightSet] using ha
    | simpa [leftSet, rightSet] using hb
    | simpa [leftSet, rightSet] using hi
    | simpa [leftSet, rightSet] using hj

theorem transport_joint_left {Q A : Type*} [DecidableEq A]
    (p₀ p₁ : Q → A) (q r : Q) (h : p₀ q ≠ p₁ q) :
    transport (joint p₀ p₁ q r) (p₀ q) = p₀ r := by
  classical
  have hex : ∃ b, (p₀ q, b) ∈ joint p₀ p₁ q r := ⟨p₀ r, by simp [joint]⟩
  rw [transport, dif_pos hex]
  have hm := Classical.choose_spec hex
  simpa [joint, h] using hm

theorem transport_joint_right {Q A : Type*} [DecidableEq A]
    (p₀ p₁ : Q → A) (q r : Q) (h : p₀ q ≠ p₁ q) :
    transport (joint p₀ p₁ q r) (p₁ q) = p₁ r := by
  have hs : joint p₀ p₁ q r = joint p₁ p₀ q r := by
    simp [joint, Finset.pair_comm]
  rw [hs]
  exact transport_joint_left p₁ p₀ q r h.symm

theorem along_left {Q A : Type*} [DecidableEq A]
    (p₀ p₁ : Q → A) (v : Fin 4 → Q)
    (hd : ∀ i : Fin 4, p₀ (v i) ≠ p₁ (v i)) :
    along p₀ p₁ v (p₀ (v 0)) = p₀ (v 3) := by
  simp only [along, transport_joint_left p₀ p₁ _ _ (hd 0),
    transport_joint_left p₀ p₁ _ _ (hd 1),
    transport_joint_left p₀ p₁ _ _ (hd 2)]

theorem along_right {Q A : Type*} [DecidableEq A]
    (p₀ p₁ : Q → A) (v : Fin 4 → Q)
    (hd : ∀ i : Fin 4, p₀ (v i) ≠ p₁ (v i)) :
    along p₀ p₁ v (p₁ (v 0)) = p₁ (v 3) := by
  simp only [along, transport_joint_right p₀ p₁ _ _ (hd 0),
    transport_joint_right p₀ p₁ _ _ (hd 1),
    transport_joint_right p₀ p₁ _ _ (hd 2)]

theorem seven_orientation (p₀ p₁ : Profile (Fin 7))
    (h₀ : LocalFive p₀) (h₁ : LocalFive p₁)
    (ha : p₀ anchorSet ≠ p₁ anchorSet)
    (hb : p₀ targetSet ≠ p₁ targetSet) :
    ∃ i j : Fin 4,
      (∀ k : Fin 3,
        ((bridge i j k.castSucc) ∪ (bridge i j k.succ)).card ≤ 6) ∧
      along p₀ p₁ (bridge i j) (p₀ anchorSet) = p₀ targetSet ∧
      along p₀ p₁ (bridge i j) (p₁ anchorSet) = p₁ targetSet := by
  obtain ⟨i, j, hd, hs⟩ := seven_bridge p₀ p₁ h₀ h₁ ha hb
  have he := bridge_endpoints i j
  exact ⟨i, j, hs, by simpa [he.1, he.2] using along_left p₀ p₁ (bridge i j) hd,
    by simpa [he.1, he.2] using along_right p₀ p₁ (bridge i j) hd⟩

end PairDisentangling
