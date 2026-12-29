module

public import TomCompletion.Order

@[expose] public section
namespace TomCompletion

theorem min_close {a b c d η : ℝ} (ha : |a - c| ≤ η) (hb : |b - d| ≤ η) :
    |min a b - min c d| ≤ η := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  by_cases hab : a ≤ b
  · by_cases hcd : c ≤ d
    · simpa only [min_eq_left hab, min_eq_left hcd] using ha
    · rw [min_eq_left hab, min_eq_right (le_of_not_ge hcd)]
      apply abs_le.mpr
      constructor <;> linarith
  · by_cases hcd : c ≤ d
    · rw [min_eq_right (le_of_not_ge hab), min_eq_left hcd]
      apply abs_le.mpr
      constructor <;> linarith
    · simpa only [min_eq_right (le_of_not_ge hab), min_eq_right (le_of_not_ge hcd)]
        using hb

theorem minSix_close {a b c d e f a' b' c' d' e' f' η : ℝ}
    (ha : |a-a'| ≤ η) (hb : |b-b'| ≤ η) (hc : |c-c'| ≤ η)
    (hd : |d-d'| ≤ η) (he : |e-e'| ≤ η) (hf : |f-f'| ≤ η) :
    |minSix a b c d e f - minSix a' b' c' d' e' f'| ≤ η :=
  min_close ha (min_close hb (min_close hc (min_close hd (min_close he hf))))

theorem minSix_eq {a b c d e f z : ℝ}
    (ha : z ≤ a) (hb : z ≤ b) (hc : z ≤ c)
    (hd : z ≤ d) (he : z ≤ e) (hf : z ≤ f)
    (hz : z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e ∨ z = f) :
    minSix a b c d e f = z := by
  apply le_antisymm
  · simp only [minSix, min_le_iff]
    rcases hz with h | h | h | h | h | h
    · exact Or.inl h.ge
    · exact Or.inr (Or.inl h.ge)
    · exact Or.inr (Or.inr (Or.inl h.ge))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h.ge)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.ge))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.ge))))
  · exact le_min ha (le_min hb (le_min hc (le_min hd (le_min he hf))))

variable {V : Type*} [SemilatticeInf V] {X : Set V}

theorem common_exact (hb : BreadthTwo (V := V)) (H : V → ℝ) (hm : Monotone H)
    (p q : Candidate X) :
    common (fun a b : X => H (a.val ⊓ b.val)) p q = H (pairVertex p ⊓ pairVertex q) := by
  let v := pairVertex p ⊓ pairVertex q
  have ha : v ≤ p.1.val := inf_le_left.trans inf_le_left
  have hb' : v ≤ p.2.val := inf_le_left.trans inf_le_right
  have hc : v ≤ q.1.val := inf_le_right.trans inf_le_left
  have hd : v ≤ q.2.val := inf_le_right.trans inf_le_right
  apply minSix_eq (hm (le_inf ha hb')) (hm (le_inf ha hc)) (hm (le_inf ha hd))
    (hm (le_inf hb' hc)) (hm (le_inf hb' hd)) (hm (le_inf hc hd))
  have hh : v = p.1.val ⊓ p.2.val ∨ v = p.1.val ⊓ q.1.val ∨
      v = p.1.val ⊓ q.2.val ∨ v = p.2.val ⊓ q.1.val ∨
      v = p.2.val ⊓ q.2.val ∨ v = q.1.val ⊓ q.2.val := by
    simpa only [v, pairVertex, inf_assoc] using
      inf_four_choices hb p.1.val p.2.val q.1.val q.2.val
  rcases hh with h | h | h | h | h | h
  · exact Or.inl (congrArg H h)
  · exact Or.inr (Or.inl (congrArg H h))
  · exact Or.inr (Or.inr (Or.inl (congrArg H h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg H h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (congrArg H h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (congrArg H h)))))

theorem common_close (hb : BreadthTwo (V := V)) {H : V → ℝ} (hm : Monotone H)
    {G : X → X → ℝ} {η : ℝ} (hG : KernelClose G H η) (p q : Candidate X) :
    |common G p q - H (pairVertex p ⊓ pairVertex q)| ≤ η := by
  have hh := minSix_close (hG p.1 p.2) (hG p.1 q.1) (hG p.1 q.2)
    (hG p.2 q.1) (hG p.2 q.2) (hG q.1 q.2)
  change |common G p q - common (fun a b : X => H (a.val ⊓ b.val)) p q| ≤ η at hh
  rwa [common_exact hb H hm] at hh

theorem completedDistance_close (hb : BreadthTwo (V := V)) {H : V → ℝ}
    (hm : Monotone H) {G : X → X → ℝ} {η : ℝ} (hG : KernelClose G H η)
    (p q : Candidate X) :
    |completedDistance G p q - distance H (pairVertex p) (pairVertex q)| ≤ 4 * η := by
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp (hG p.1 p.2)
  obtain ⟨hq₁, hq₂⟩ := abs_le.mp (hG q.1 q.2)
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp (common_close hb hm hG p q)
  apply abs_le.mpr
  dsimp [completedDistance, distance, pairVertex] at *
  constructor <;> linarith

theorem ancestralSlack_close (hb : BreadthTwo (V := V)) {H : V → ℝ}
    (hm : Monotone H) {G : X → X → ℝ} {η : ℝ} (hG : KernelClose G H η)
    (p q : Candidate X) :
    |ancestralSlack G p q - 2 * (H (pairVertex p) -
      H (pairVertex p ⊓ pairVertex q))| ≤ 4 * η := by
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp (hG p.1 p.2)
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp (common_close hb hm hG p q)
  apply abs_le.mpr
  dsimp [ancestralSlack, pairVertex] at *
  constructor <;> linarith

theorem overlap_exact [OrderBot V] (H : V → ℝ) (h0 : H ⊥ = 0)
    (root a b : X) (hr : root.val = ⊥) :
    overlap (fun x y : X => distance H x.val y.val) root a b = H (a.val ⊓ b.val) := by
  simp only [overlap, distance, hr, bot_inf_eq, h0]
  ring

theorem overlap_close [OrderBot V] {H : V → ℝ} (h0 : H ⊥ = 0)
    {D : X → X → ℝ} {ε : ℝ} (hD : DataClose D H ε)
    (root : X) (hr : root.val = ⊥) : KernelClose (overlap D root) H (3 * ε / 2) := by
  intro a b
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp (hD root a)
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp (hD root b)
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp (hD a b)
  have heq := overlap_exact H h0 root a b hr
  dsimp [overlap] at heq ⊢
  apply abs_le.mpr
  constructor <;> linarith

end TomCompletion
