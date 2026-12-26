module

public import ThreeNeighbor.Defs

@[expose] public section

set_option autoImplicit false

namespace ThreeNeighbor

open PairStep

private theorem mirror_mirror (x : PairStep) : mirror (mirror x) = x := by cases x <;> rfl

private theorem filter_cons_length (keep : PairStep → Bool) (x : PairStep) (xs : List PairStep) :
    ((x :: xs).filter keep).length = (if keep x then 1 else 0) + (xs.filter keep).length := by
  cases h : keep x <;> simp [h, Nat.add_comm]

private theorem daggerFrom_count (keep : PairStep → Bool) (pending path : List PairStep) :
    ((daggerFrom pending path).filter keep).length =
      (pending.filter (keep ∘ mirror)).length + (path.filter (keep ∘ mirror)).length := by
  induction path generalizing pending with
  | nil => simp [daggerFrom, List.filter_map, Function.comp_def]
  | cons x path ih =>
    cases x <;>
      simp [daggerFrom, ih, List.filter_append, List.filter_map, List.length_append,
        filter_cons_length, Function.comp_apply, mirror, add_comm, add_left_comm]; rfl

theorem dagger_compatible {A : Type} (x y : List A) (path : List PairStep)
    (h : compatible x y path) : compatible y x (dagger path) := by
  have hIns : ((· != insertion) ∘ mirror) = fun t => t != deletion := by
    funext t
    cases t <;> rfl
  have hDel : ((· != deletion) ∘ mirror) = fun t => t != insertion := by
    funext t
    cases t <;> rfl
  rcases h with ⟨hx, hy⟩
  constructor
  · simpa [dagger, daggerFrom_count, hIns] using hy
  · simpa [dagger, daggerFrom_count, hDel] using hx

private theorem daggerFrom_prefix (gap pending path : List PairStep) (hgap : matchCell ∉ gap) :
    daggerFrom pending (gap ++ path) = daggerFrom (gap.reverse ++ pending) path := by
  induction gap generalizing pending with
  | nil => rfl
  | cons x gap ih =>
    have hrest : matchCell ∉ gap := fun h => hgap (List.mem_cons_of_mem _ h)
    cases x with
    | matchCell => exact (hgap (by simp)).elim
    | deletion => simp [daggerFrom, List.reverse_cons, List.append_assoc, ih _ hrest]
    | insertion => simp [daggerFrom, List.reverse_cons, List.append_assoc, ih _ hrest]

theorem dagger_gap (gap : List PairStep) (hgap : matchCell ∉ gap) :
    dagger gap = gap.reverse.map mirror := by
  simpa [dagger, daggerFrom] using daggerFrom_prefix gap [] [] hgap

theorem dagger_gap_anchor (gap rest : List PairStep) (hgap : matchCell ∉ gap) :
    dagger (gap ++ matchCell :: rest) = gap.reverse.map mirror ++ matchCell :: dagger rest := by
  unfold dagger
  rw [daggerFrom_prefix _ _ _ hgap]
  simp [daggerFrom]

theorem mirror_gap (gap : List PairStep) (hgap : matchCell ∉ gap) :
    matchCell ∉ gap.reverse.map mirror := by
  simp only [List.mem_map, List.mem_reverse]
  rintro ⟨x, hx, hm⟩
  cases x with
  | matchCell => exact hgap hx
  | deletion => cases hm
  | insertion => cases hm

private theorem gap_mirror_involutive (gap : List PairStep) :
    ((gap.reverse.map mirror).reverse.map mirror) = gap := by
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  simp [Function.comp_def, mirror_mirror]

theorem split_gap (path : List PairStep) :
    ∃ gap, matchCell ∉ gap ∧ (path = gap ∨ ∃ tail, path = gap ++ matchCell :: tail) := by
  induction path with
  | nil => exact ⟨[], by simp, Or.inl rfl⟩
  | cons head path ih =>
    by_cases hhead : head = matchCell
    · subst head
      exact ⟨[], by simp, Or.inr ⟨path, rfl⟩⟩
    · obtain ⟨gap, hg, heq | ⟨tail, heq⟩⟩ := ih
      · exact ⟨head :: gap, by simp [Ne.symm hhead, hg], Or.inl (by rw [heq])⟩
      · exact ⟨head :: gap, by simp [Ne.symm hhead, hg], Or.inr ⟨tail, by rw [heq]; rfl⟩⟩

theorem dagger_involutive (path : List PairStep) : dagger (dagger path) = path := by
  induction path using WellFounded.induction (measure List.length).wf with
  | h path ih =>
    obtain ⟨gap, hg, heq | ⟨tail, heq⟩⟩ := split_gap path
    · subst path
      rw [dagger_gap gap hg, dagger_gap _ (mirror_gap gap hg), gap_mirror_involutive]
    · have hlt : tail.length < path.length := by rw [heq]; simp; omega
      have ht := ih tail hlt
      rw [heq, dagger_gap_anchor _ _ hg, dagger_gap_anchor _ _ (mirror_gap gap hg),
        gap_mirror_involutive, ht]

end ThreeNeighbor
