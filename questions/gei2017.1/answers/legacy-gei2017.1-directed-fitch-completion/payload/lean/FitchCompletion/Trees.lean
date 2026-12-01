import FitchCompletion.Defs

namespace FitchCompletion

/-- Every leaf has a deepest marked ancestor, using the root if there is none. -/
theorem deepest_prefix (A : List (List Nat)) (w : List Nat) :
    ∃ q : List Nat, q <+: w ∧ (q = [] ∨ q ∈ A) ∧
      ∀ p ∈ A, p <+: w → p <+: q := by
  classical
  induction A with
  | nil => exact ⟨[], by simp, Or.inl rfl, by simp⟩
  | cons a A ih =>
    obtain ⟨q, hq, hm, hmax⟩ := ih
    by_cases haw : a <+: w
    · by_cases hlen : q.length ≤ a.length
      · refine ⟨a, haw, Or.inr (by simp), ?_⟩
        intro p hp hpw
        rcases List.mem_cons.mp hp with rfl | hp
        · exact List.prefix_rfl
        · exact (hmax p hp hpw).trans
            (List.prefix_of_prefix_length_le hq haw hlen)
      · refine ⟨q, hq, ?_, ?_⟩
        · exact hm.imp_right (List.mem_cons_of_mem a ·)
        · intro p hp hpw
          rcases List.mem_cons.mp hp with rfl | hp
          · exact List.prefix_of_prefix_length_le haw hq (by omega)
          · exact hmax p hp hpw
    · refine ⟨q, hq, ?_, ?_⟩
      · exact hm.imp_right (List.mem_cons_of_mem a ·)
      · intro p hp hpw
        rcases List.mem_cons.mp hp with rfl | hp
        · exact False.elim (haw hpw)
        · exact hmax p hp hpw

theorem deepest_mark {V : Type} (T : MarkedTree V) (y : V) :
    ∃ q : List Nat, q <+: T.path y ∧
      (q = [] ∨ q ∈ T.marks) ∧
      ∀ p ∈ T.marks, p <+: T.path y → p <+: q :=
  deepest_prefix T.marks (T.path y)

theorem arc_deepest {V : Type} (T : MarkedTree V) (x y : V)
    (q : List Nat) (hq : q <+: T.path y)
    (hmem : q = [] ∨ q ∈ T.marks)
    (hmax : ∀ p ∈ T.marks, p <+: T.path y → p <+: q) :
    T.arc x y ↔ x ≠ y ∧ ¬ q <+: T.path x := by
  constructor
  · rintro ⟨hne, p, hp, hpy, hpx⟩
    exact ⟨hne, fun hqx => hpx ((hmax p hp hpy).trans hqx)⟩
  · rintro ⟨hne, hqx⟩
    rcases hmem with rfl | hmem
    · exact False.elim (hqx (by simp))
    · exact ⟨hne, q, hmem, hq, hqx⟩

/-- Vertices that an anchor does not reach lie on a common ordered chain.
Every arc between them strictly increases deepest-mark depth. -/
theorem anchor_rank {V : Type} (T : MarkedTree V) (a : V) :
    ∃ r : V → Nat, ∀ x y, x ≠ a → y ≠ a →
      ¬ T.arc a x → ¬ T.arc a y → T.arc x y → r x < r y := by
  classical
  let q : V → List Nat := fun y => Classical.choose (deepest_mark T y)
  have hq (y : V) : q y <+: T.path y := (Classical.choose_spec (deepest_mark T y)).1
  have hmem (y : V) : q y = [] ∨ q y ∈ T.marks :=
    (Classical.choose_spec (deepest_mark T y)).2.1
  have hmax (y : V) : ∀ p ∈ T.marks, p <+: T.path y → p <+: q y :=
    (Classical.choose_spec (deepest_mark T y)).2.2
  refine ⟨fun x => (q x).length, ?_⟩
  intro x y hxa hya hax hay hxy
  have hqa : q x <+: T.path a := by
    apply Classical.byContradiction
    intro h
    exact hax ((arc_deepest T a x (q x) (hq x) (hmem x) (hmax x)).mpr
      ⟨Ne.symm hxa, h⟩)
  have hqb : q y <+: T.path a := by
    apply Classical.byContradiction
    intro h
    exact hay ((arc_deepest T a y (q y) (hq y) (hmem y) (hmax y)).mpr
      ⟨Ne.symm hya, h⟩)
  have hnot : ¬ q y <+: T.path x :=
    ((arc_deepest T x y (q y) (hq y) (hmem y) (hmax y)).mp hxy).2
  have hlt : ¬ (q y).length ≤ (q x).length := by
    intro hle
    exact hnot ((List.prefix_of_prefix_length_le hqb hqa hle).trans (hq x))
  change (q x).length < (q y).length
  omega

/-- The key reverse-reduction certificate is extracted from any actual
edge-labelled tree, with no forest-characterization hypothesis. -/
theorem nonneighbors_ranked {V : Type}
    (H : Digraph V) (hF : Fitch H) (a : V) (S : V → Bool)
    (ha : S a = false) (hS : ∀ x, S x = true → ¬ H a x) : RankedOn H S := by
  obtain ⟨T, hT⟩ := hF
  obtain ⟨r, hr⟩ := anchor_rank T a
  refine ⟨r, ?_⟩
  intro x y hx hy hxy
  apply hr x y
  · intro h; subst x; simp [ha] at hx
  · intro h; subst y; simp [ha] at hy
  · exact fun h => hS x hx ((hT a x).mpr h)
  · exact fun h => hS y hy ((hT a y).mpr h)
  · exact (hT x y).mp hxy

end FitchCompletion
