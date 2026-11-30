import BoundedDup.Defs

namespace BoundedDup

theorem prefix_refl (p : Path) : Prefix p p := ⟨[], by simp⟩

theorem nil_prefix (p : Path) : Prefix [] p := ⟨p, rfl⟩

theorem prefix_trans {p q r : Path} (hpq : Prefix p q) (hqr : Prefix q r) :
    Prefix p r := by
  rcases hpq with ⟨u, hu⟩
  rcases hqr with ⟨v, hv⟩
  exact ⟨u ++ v, by rw [← List.append_assoc, hu, hv]⟩

@[simp] theorem prefix_nil_iff (p : Path) : Prefix p [] ↔ p = [] := by
  constructor
  · rintro ⟨u, hu⟩
    cases p with
    | nil => rfl
    | cons a p => simp at hu
  · rintro rfl
    exact prefix_refl []

@[simp] theorem prefix_cons_iff (a b : Bool) (p q : Path) :
    Prefix (a :: p) (b :: q) ↔ a = b ∧ Prefix p q := by
  constructor
  · rintro ⟨u, hu⟩
    simp only [List.cons_append, List.cons.injEq] at hu
    exact ⟨hu.1, u, hu.2⟩
  · rintro ⟨rfl, u, hu⟩
    exact ⟨u, by simp [hu]⟩

theorem prefix_length {p q : Path} (h : Prefix p q) : p.length ≤ q.length := by
  rcases h with ⟨u, rfl⟩
  simp

theorem prefix_eq_of_length {p q : Path} (h : Prefix p q)
    (hlen : q.length ≤ p.length) : p = q := by
  rcases h with ⟨u, rfl⟩
  cases u with
  | nil => simp
  | cons a u =>
    simp only [List.length_append, List.length_cons] at hlen
    omega

theorem prefix_antisymm {p q : Path} (h : Prefix p q) (h' : Prefix q p) : p = q :=
  prefix_eq_of_length h (prefix_length h')

theorem lcp_prefix_left (p q : Path) : Prefix (lcp p q) p := by
  induction p generalizing q with
  | nil => exact nil_prefix []
  | cons a p ih =>
    cases q with
    | nil => exact nil_prefix _
    | cons b q =>
      by_cases hab : a = b
      · subst b
        simpa only [lcp, if_pos rfl, prefix_cons_iff, true_and] using ih q
      · simpa only [lcp, if_neg hab] using nil_prefix (a :: p)

theorem lcp_prefix_right (p q : Path) : Prefix (lcp p q) q := by
  induction p generalizing q with
  | nil => exact nil_prefix q
  | cons a p ih =>
    cases q with
    | nil => exact nil_prefix []
    | cons b q =>
      by_cases hab : a = b
      · subst b
        simpa only [lcp, if_pos rfl, prefix_cons_iff, true_and] using ih q
      · simpa only [lcp, if_neg hab] using nil_prefix (b :: q)

theorem prefix_lcp_iff (p q r : Path) :
    Prefix r (lcp p q) ↔ Prefix r p ∧ Prefix r q := by
  constructor
  · intro h
    exact ⟨prefix_trans h (lcp_prefix_left p q),
      prefix_trans h (lcp_prefix_right p q)⟩
  · intro h
    induction r generalizing p q with
    | nil => exact nil_prefix _
    | cons a r ih =>
      cases p with
      | nil => have hbad := (prefix_nil_iff (a :: r)).mp h.1; cases hbad
      | cons b p =>
        cases q with
        | nil => have hbad := (prefix_nil_iff (a :: r)).mp h.2; cases hbad
        | cons c q =>
          obtain ⟨hab, hp⟩ := (prefix_cons_iff a b r p).mp h.1
          obtain ⟨hac, hq⟩ := (prefix_cons_iff a c r q).mp h.2
          subst b
          subst c
          simpa only [lcp, if_pos rfl, prefix_cons_iff, true_and] using ih p q ⟨hp, hq⟩

theorem prefix_comparable {p q r : Path} (hp : Prefix p r) (hq : Prefix q r) :
    Prefix p q ∨ Prefix q p := by
  induction r generalizing p q with
  | nil =>
    have hp' := (prefix_nil_iff p).mp hp
    subst p
    exact Or.inl (nil_prefix q)
  | cons a r ih =>
    cases p with
    | nil => exact Or.inl (nil_prefix q)
    | cons b p =>
      cases q with
      | nil => exact Or.inr (nil_prefix (b :: p))
      | cons c q =>
        obtain ⟨hba, hp'⟩ := (prefix_cons_iff b a p r).mp hp
        obtain ⟨hca, hq'⟩ := (prefix_cons_iff c a q r).mp hq
        subst b
        subst c
        rcases ih hp' hq' with hpq | hqp
        · exact Or.inl ((prefix_cons_iff a a p q).mpr ⟨rfl, hpq⟩)
        · exact Or.inr ((prefix_cons_iff a a q p).mpr ⟨rfl, hqp⟩)

theorem lcp_eq_left {p q : Path} (h : Prefix p q) : lcp p q = p := by
  apply prefix_antisymm (lcp_prefix_left p q)
  exact (prefix_lcp_iff p q p).mpr ⟨prefix_refl p, h⟩

theorem lcp_eq_right {p q : Path} (h : Prefix q p) : lcp p q = q := by
  apply prefix_antisymm (lcp_prefix_right p q)
  exact (prefix_lcp_iff p q q).mpr ⟨h, prefix_refl q⟩

theorem lcp_of_comparable {p q : Path} (h : Prefix p q ∨ Prefix q p) :
    lcp p q = p ∨ lcp p q = q := by
  rcases h with h | h
  · exact Or.inl (lcp_eq_left h)
  · exact Or.inr (lcp_eq_right h)

end BoundedDup
