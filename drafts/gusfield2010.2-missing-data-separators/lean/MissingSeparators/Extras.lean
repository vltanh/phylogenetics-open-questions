import MissingSeparators.Main

/-! Remaining finite statements in the manuscript: row distinctness,
separator sizes, and actual connectivity. Source-reviewed, not compiled. -/

namespace MissingSeparators

variable {n : ℕ}

def selectedVertex (f : Fin n → Bool) (i : Fin n) : Vertex n :=
  match f i with
  | false => (.left i, false)
  | true => (.right i, false)

theorem selectedVertex_injective (f : Fin n → Bool) :
    Function.Injective (selectedVertex f) := by
  intro i j h
  cases hi : f i <;> cases hj : f j <;>
    simp_all [selectedVertex]

theorem cutFin_eq_image (f : Fin n → Bool) :
    cutFin f = Finset.univ.image (selectedVertex f) := by
  classical
  apply Finset.Subset.antisymm
  · intro v hv
    have hcut : v ∈ cut f := (mem_cutFin f v).mp hv
    rcases v with ⟨c, b⟩
    have hb : b = false := hcut.1
    subst b
    cases c with
    | source => exfalso; simpa [cut, chosen] using hcut
    | target => exfalso; simpa [cut, chosen] using hcut
    | left i =>
        have hi := (mem_cut_left f i).mp hcut
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [selectedVertex, hi]⟩
    | right i =>
        have hi := (mem_cut_right f i).mp hcut
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [selectedVertex, hi]⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rw [mem_cutFin]
    cases hi : f i <;> simp [selectedVertex, hi]

theorem cutFin_card (f : Fin n → Bool) : (cutFin f).card = n := by
  classical
  rw [cutFin_eq_image, Finset.card_image_of_injective _ (selectedVertex_injective f)]
  simp

theorem observed_true_iff_witness (r : Row n) (c : Column n) :
    matrix r c = some true ↔ r = Row.witness c := by
  constructor
  · intro h
    exact (completion_true_iff r c).mp (completion_extends r c true h)
  · rintro rfl
    simp [matrix]

/-- No two different taxon rows are the same literal partial-character row. -/
theorem matrix_injective : Function.Injective (matrix (n := n)) := by
  intro r s h
  cases r with
  | witness c =>
      have hs : matrix s c = some true := by
        rw [← congrFun h c]
        simp [matrix]
      exact ((observed_true_iff_witness s c).mp hs).symm
  | start i =>
      cases s with
      | witness c =>
          have hc : matrix (Row.start i) c = some true :=
            (congrFun h c).trans (by simp [matrix])
          have bad := (observed_true_iff_witness (Row.start i) c).mp hc
          cases bad
      | start j =>
          have hij : i = j := by
            by_contra hne
            have hc := congrFun h (Column.left i)
            simp [matrix, hne] at hc
          subst j
          rfl
      | middle j =>
          have hc := congrFun h Column.source
          simp [matrix] at hc
      | finish j =>
          have hc := congrFun h Column.source
          simp [matrix] at hc
  | middle i =>
      cases s with
      | witness c =>
          have hc : matrix (Row.middle i) c = some true :=
            (congrFun h c).trans (by simp [matrix])
          have bad := (observed_true_iff_witness (Row.middle i) c).mp hc
          cases bad
      | start j =>
          have hc := congrFun h Column.source
          simp [matrix] at hc
      | middle j =>
          have hij : i = j := by
            by_contra hne
            have hc := congrFun h (Column.left i)
            simp [matrix, hne] at hc
          subst j
          rfl
      | finish j =>
          have hc := congrFun h Column.target
          simp [matrix] at hc
  | finish i =>
      cases s with
      | witness c =>
          have hc : matrix (Row.finish i) c = some true :=
            (congrFun h c).trans (by simp [matrix])
          have bad := (observed_true_iff_witness (Row.finish i) c).mp hc
          cases bad
      | start j =>
          have hc := congrFun h Column.source
          simp [matrix] at hc
      | middle j =>
          have hc := congrFun h Column.target
          simp [matrix] at hc
      | finish j =>
          have hij : i = j := by
            by_contra hne
            have hc := congrFun h (Column.right i)
            simp [matrix, hne] at hc
          subst j
          rfl

theorem piAdj_symmetric (u v : Vertex n) (h : piAdj u v) : piAdj v u := by
  obtain ⟨hne, r, hu, hv⟩ := h
  exact ⟨hne.symm, r, hv, hu⟩

theorem Avoid.reverse {V : Type*} {R : V → V → Prop} {S : Set V}
    (hsym : ∀ u v, R u v → R v u) {u v : V} (h : Avoid R S u v) :
    Avoid R S v u := by
  induction h with
  | here hu => exact .here hu
  | @step x y z hx hxy hyz ih =>
      exact ih.trans (.step hyz.start_not_mem (hsym x y hxy) (.here hx))

private theorem zero_to_source (hn : 0 < n) (c : Column n) :
    Avoid piAdj (∅ : Set (Vertex n)) (c, false) (Column.source, false) := by
  cases c with
  | source => exact .here (by simp)
  | left i =>
      exact Avoid.step (v := (Column.source, false)) (by simp)
        ((piAdj_iff _ _).mpr (by simp [expandedAdj, skeleton])) (.here (by simp))
  | right i =>
      apply Avoid.step (v := (Column.left i, false)) (by simp)
        ((piAdj_iff _ _).mpr (by simp [expandedAdj, skeleton]))
      exact Avoid.step (v := (Column.source, false)) (by simp)
        ((piAdj_iff _ _).mpr (by simp [expandedAdj, skeleton])) (.here (by simp))
  | target =>
      let i : Fin n := ⟨0, hn⟩
      apply Avoid.step (v := (Column.right i, false)) (by simp)
        ((piAdj_iff _ _).mpr (by simp [expandedAdj, skeleton]))
      apply Avoid.step (v := (Column.left i, false)) (by simp)
        ((piAdj_iff _ _).mpr (by simp [expandedAdj, skeleton]))
      exact Avoid.step (v := (Column.source, false)) (by simp)
        ((piAdj_iff _ _).mpr (by simp [expandedAdj, skeleton])) (.here (by simp))

theorem vertex_to_source (hn : 0 < n) (u : Vertex n) :
    Avoid piAdj (∅ : Set (Vertex n)) u (Column.source, false) := by
  rcases u with ⟨c, b⟩
  cases b with
  | false => exact zero_to_source hn c
  | true =>
      exact Avoid.step (v := (parent c, false)) (by simp)
        ((piAdj_iff _ _).mpr (by simp [expandedAdj])) (zero_to_source hn (parent c))

/-- Actual walk connectivity of the matrix-derived graph, for every positive n. -/
theorem piAdj_connected (hn : 1 ≤ n) (u v : Vertex n) :
    Avoid piAdj (∅ : Set (Vertex n)) u v := by
  have hn' : 0 < n := by omega
  exact (vertex_to_source hn' u).trans
    (Avoid.reverse piAdj_symmetric (vertex_to_source hn' v))

end MissingSeparators
