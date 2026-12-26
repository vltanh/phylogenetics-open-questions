import Mathlib

namespace BreakpointCenter
variable {E : Type*} [DecidableEq E]

def gap (P T : Finset E) : ℕ := (P \ T).card
def candidate (R D F : Finset E) : Finset E := (R \ D) ∪ F
def live (R D F T : Finset E) : Prop :=
  D ⊆ R \ T ∧ F ⊆ T \ R

-- Cardinality argument used in Lemmas 2 and 4.
private theorem count_add {c : ℕ} (C : Fin c → Finset E)
    (hp : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    {A T : Finset E}
    (hm : ∀ i, ∃ e, e ∈ C i ∧ e ∈ T ∧ e ∉ A)
    (hA : A ⊆ T) :
    A.card + c ≤ T.card := by
  classical
  choose w hw using hm
  have hi : Function.Injective w := by
    intro i j hij
    by_contra hn
    have hmem : w i ∈ C j := by
      rw [hij]
      exact (hw j).1
    exact (Finset.disjoint_left.mp (hp i j hn)) (hw i).1 hmem
  let W : Finset E := Finset.univ.image w
  have hc : W.card = c := by
    calc
      W.card = (Finset.univ : Finset (Fin c)).card :=
        Finset.card_image_of_injective _ hi
      _ = c := by simp
  have hW : W ⊆ T := by
    intro e he
    change e ∈ Finset.univ.image w at he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact (hw i).2.1
  have hdis : Disjoint A W := by
    apply Finset.disjoint_left.mpr
    intro e he hwe
    change e ∈ Finset.univ.image w at hwe
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwe
    exact (hw i).2.2 he
  have hsub : A ∪ W ⊆ T := by
    intro e he
    rcases Finset.mem_union.mp he with ha | hw'
    · exact hA ha
    · exact hW hw'
  calc
    A.card + c = (A ∪ W).card := by rw [Finset.card_union_of_disjoint hdis, hc]
    _ ≤ T.card := Finset.card_le_card hsub

theorem gap_triangle (P Q T : Finset E) :
    gap P T ≤ gap P Q + gap Q T := by
  unfold gap
  have h : P \ T ⊆ (P \ Q) ∪ (Q \ T) := by
    intro e he
    obtain ⟨hp, ht⟩ := Finset.mem_sdiff.mp he
    by_cases hq : e ∈ Q
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hq, ht⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hp, hq⟩))
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

theorem degree_branch (K R D F O T : Finset E)
    (hl : live R D F T) (hO : O ⊆ K ∪ candidate R D F)
    (hbad : ¬ O ⊆ K ∪ T) :
    ∃ e ∈ O ∩ (R \ D), e ∉ T := by
  classical
  by_contra hn
  apply hbad
  intro e he
  rcases Finset.mem_union.mp (hO he) with hk | hs
  · exact Finset.mem_union.mpr (Or.inl hk)
  · change e ∈ (R \ D) ∪ F at hs
    rcases Finset.mem_union.mp hs with hr | hf
    · by_cases ht : e ∈ T
      · exact Finset.mem_union.mpr (Or.inr ht)
      · exact False.elim (hn ⟨e, Finset.mem_inter.mpr ⟨he, hr⟩, ht⟩)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp (hl.2 hf)).1)

theorem cycle_budget (R D F T : Finset E) {c : ℕ}
    (C : Fin c → Finset E) (hl : live R D F T)
    (hC : ∀ i, C i ⊆ R \ D)
    (hp : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hm : ∀ i, ∃ e ∈ C i, e ∉ T) :
    D.card + c ≤ gap R T := by
  apply count_add C hp _ hl.1
  intro i
  obtain ⟨e, he, ht⟩ := hm i
  obtain ⟨hr, hd⟩ := Finset.mem_sdiff.mp (hC i he)
  exact ⟨e, he, Finset.mem_sdiff.mpr ⟨hr, ht⟩, hd⟩

theorem completion_bound (P S W T : Finset E)
    (h : S \ W ⊆ T) :
    gap P T ≤ gap P S + W.card := by
  have hsub : S \ T ⊆ W := by
    intro e he
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp he
    by_contra hw
    exact ht (h (Finset.mem_sdiff.mpr ⟨hs, hw⟩))
  calc
    gap P T ≤ gap P S + gap S T := gap_triangle P S T
    _ ≤ gap P S + W.card := Nat.add_le_add_left (Finset.card_le_card hsub) _

theorem cycle_branch (P R D F T : Finset E) {c d : ℕ}
    (C : Fin c → Finset E) (hl : live R D F T)
    (hC : ∀ i, C i ⊆ R \ D)
    (hp : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hm : ∀ i, ∃ e ∈ C i, e ∉ T)
    (hgood : gap P T ≤ d)
    (hbad : d < gap P (candidate R D F) + c) :
    (∃ e ∈ P \ R, e ∉ F ∧ e ∈ T) ∨
    (∃ i, ∃ e ∈ C i, e ∉ P ∧ e ∉ T) := by
  classical
  by_cases ha : ∃ e ∈ P \ R, e ∉ F ∧ e ∈ T
  · exact Or.inl ha
  by_cases hb : ∃ i, ∃ e ∈ C i, e ∉ P ∧ e ∉ T
  · exact Or.inr hb
  exfalso
  have hsub : P \ candidate R D F ⊆ P \ T := by
    intro e he
    obtain ⟨hP, hS⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_sdiff.mpr ⟨hP, ?_⟩
    intro ht
    by_cases hr : e ∈ R
    · have hd : e ∉ D := by
        intro hd
        exact (Finset.mem_sdiff.mp (hl.1 hd)).2 ht
      exact hS (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hr, hd⟩)))
    · have hf : e ∉ F := by
        intro hf
        exact hS (Finset.mem_union.mpr (Or.inr hf))
      exact ha ⟨e, Finset.mem_sdiff.mpr ⟨hP, hr⟩, hf, ht⟩
  have hmiss : ∀ i, ∃ e, e ∈ C i ∧ e ∈ P \ T ∧
      e ∉ P \ candidate R D F := by
    intro i
    obtain ⟨e, he, ht⟩ := hm i
    have hP : e ∈ P := by
      by_contra hn
      exact hb ⟨i, e, he, hn, ht⟩
    have hs : e ∈ candidate R D F :=
      Finset.mem_union.mpr (Or.inl (hC i he))
    exact ⟨e, he, Finset.mem_sdiff.mpr ⟨hP, ht⟩,
      fun hn => (Finset.mem_sdiff.mp hn).2 hs⟩
  have hc : gap P (candidate R D F) + c ≤ gap P T :=
    count_add C hp hmiss hsub
  omega

theorem budget_depth (R D F T : Finset E) (d : ℕ)
    (hl : live R D F T) (hr : gap R T ≤ d) (ht : gap T R ≤ d) :
    D.card + F.card ≤ 2 * d := by
  have hD : D.card ≤ gap R T := Finset.card_le_card hl.1
  have hF : F.card ≤ gap T R := Finset.card_le_card hl.2
  omega

end BreakpointCenter
