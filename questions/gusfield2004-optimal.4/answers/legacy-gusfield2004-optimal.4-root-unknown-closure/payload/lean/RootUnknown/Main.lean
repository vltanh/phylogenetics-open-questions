import RootUnknown.Defs

namespace RootUnknown
universe u v

theorem chooseBest_spec {A : Type u} (P Q : A → Prop) (cost : A → ℕ)
    (a b : Option A) (ha : Optimal P cost a) (hb : Optimal Q cost b) :
    Optimal (fun x => P x ∨ Q x) cost (chooseBest cost a b) := by
  cases a with
  | none =>
    cases b with
    | none =>
      intro x hx
      exact hx.elim (ha x) (hb x)
    | some b =>
      change Q b ∧ (∀ y, Q y → cost b ≤ cost y) at hb
      change (P b ∨ Q b) ∧ (∀ y, P y ∨ Q y → cost b ≤ cost y)
      exact ⟨Or.inr hb.1, fun y hy => hy.elim
        (fun hp => False.elim (ha y hp)) (hb.2 y)⟩
  | some a =>
    cases b with
    | none =>
      change P a ∧ (∀ y, P y → cost a ≤ cost y) at ha
      change (P a ∨ Q a) ∧ (∀ y, P y ∨ Q y → cost a ≤ cost y)
      exact ⟨Or.inl ha.1, fun y hy => hy.elim
        (ha.2 y) (fun hq => False.elim (hb y hq))⟩
    | some b =>
      change P a ∧ (∀ y, P y → cost a ≤ cost y) at ha
      change Q b ∧ (∀ y, Q y → cost b ≤ cost y) at hb
      by_cases h : cost a ≤ cost b
      · simp only [chooseBest, if_pos h, Optimal]
        exact ⟨Or.inl ha.1, fun y hy => hy.elim (ha.2 y)
          (fun hq => le_trans h (hb.2 y hq))⟩
      · simp only [chooseBest, if_neg h, Optimal]
        exact ⟨Or.inr hb.1, fun y hy => hy.elim
          (fun hp => le_trans (le_of_lt (lt_of_not_ge h)) (ha.2 y hp))
          (hb.2 y)⟩

theorem optimal_congr {A : Type u} {P Q : A → Prop} {cost : A → ℕ}
    {o : Option A} (h : ∀ x, P x ↔ Q x) (ho : Optimal P cost o) :
    Optimal Q cost o := by
  cases o with
  | none =>
    intro x hx
    exact ho x ((h x).mpr hx)
  | some x =>
    change P x ∧ (∀ y, P y → cost x ≤ cost y) at ho
    exact ⟨(h x).mp ho.1, fun y hy => ho.2 y ((h y).mpr hy)⟩

theorem scan_spec {R : Type u} {N : Type v} (G : R × N → Prop)
    (cost : R × N → ℕ) (solve : R → Option (R × N))
    (hs : ∀ r, Optimal (fun p => p.1 = r ∧ G p) cost (solve r))
    (roots : List R) :
    Optimal (fun p => p.1 ∈ roots ∧ G p) cost (scan cost solve roots) := by
  induction roots with
  | nil =>
    simp [scan, Optimal]
  | cons r rs ih =>
    have hm := chooseBest_spec
      (fun p : R × N => p.1 = r ∧ G p)
      (fun p : R × N => p.1 ∈ rs ∧ G p)
      cost (solve r) (scan cost solve rs) (hs r) ih
    change Optimal (fun p : R × N => p.1 ∈ r :: rs ∧ G p)
      cost (chooseBest cost (solve r) (scan cost solve rs))
    apply optimal_congr
      (P := fun p : R × N => (p.1 = r ∧ G p) ∨ (p.1 ∈ rs ∧ G p))
      (Q := fun p : R × N => p.1 ∈ r :: rs ∧ G p)
      (cost := cost) (o := chooseBest cost (solve r) (scan cost solve rs))
    · intro p
      simp only [List.mem_cons]
      constructor
      · rintro (⟨h, hg⟩ | ⟨h, hg⟩)
        · exact ⟨Or.inl h, hg⟩
        · exact ⟨Or.inr h, hg⟩
      · rintro ⟨h | h, hg⟩
        · exact Or.inl ⟨h, hg⟩
        · exact Or.inr ⟨h, hg⟩
    · exact hm

theorem root_unknown_global {R : Type u} {N : Type v}
    (G W : R × N → Prop) (cost : R × N → ℕ)
    (solve : R → Option (R × N)) (roots : List R)
    (hs : ∀ r, Optimal (fun p => p.1 = r ∧ G p) cost (solve r))
    (hroot : ∀ p, G p → ∃ q, q.1 ∈ roots ∧ G q ∧ cost q ≤ cost p)
    (hglobal : (∃ p, G p) → ∃ p, G p ∧ ∀ q, W q → cost p ≤ cost q) :
    GlobalSpec G W cost (scan cost solve roots) := by
  have ho := scan_spec G cost solve hs roots
  cases h : scan cost solve roots with
  | none =>
    rw [h] at ho
    change ∀ p, ¬ (p.1 ∈ roots ∧ G p) at ho
    change ∀ p, ¬ G p
    intro p hp
    obtain ⟨q, hq, hg, _⟩ := hroot p hp
    exact ho q ⟨hq, hg⟩
  | some p =>
    rw [h] at ho
    change (p.1 ∈ roots ∧ G p) ∧
      (∀ q, q.1 ∈ roots ∧ G q → cost p ≤ cost q) at ho
    change G p ∧ (∀ q, W q → cost p ≤ cost q)
    refine ⟨ho.1.2, ?_⟩
    intro q hq
    obtain ⟨a, ha, haopt⟩ := hglobal ⟨p, ho.1.2⟩
    obtain ⟨b, hb, hbg, hbc⟩ := hroot a ha
    exact le_trans (ho.2 b ⟨hb, hbg⟩) (le_trans hbc (haopt q hq))


end RootUnknown
