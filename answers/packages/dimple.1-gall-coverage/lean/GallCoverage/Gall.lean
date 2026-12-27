module

public import GallCoverage.Arms

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

lemma suffix_swap {X : Type*} [DecidableEq X] (x y : X) (xs : List X) :
    suffixClusters (xs ++ [x, y]) = suffixClusters (xs ++ [y, x]) := by
  have step (a : X) (s : List X) (hs : s ≠ []) :
      suffixClusters (a :: s) = insert ((a :: s).toFinset) (suffixClusters s) := by
    cases s <;> simp_all [suffixClusters]
  induction xs with
  | nil =>
    simp [suffixClusters]
    ext a
    simp [or_comm]
  | cons a xs ih =>
    rw [List.cons_append, List.cons_append, step _ _ (by simp), step _ _ (by simp), ih]
    simp [Finset.insert_comm x y]

/-- `lem:gall` -/
theorem last_pair_swap_invisible {X : Type*} [DecidableEq X]
    (initial other : List X) (h x y : X) (selected : Finset X)
    (missing : ¬ (h ∈ selected ∧ x ∈ selected ∧ y ∈ selected)) :
    observeGall ⟨h, initial ++ [x,y], other⟩ selected =
      observeGall ⟨h, initial ++ [y,x], other⟩ selected := by
  by_cases hx : x ∈ selected
  · by_cases hy : y ∈ selected
    · have hh : h ∉ selected := fun hh => missing ⟨hh, hx, hy⟩
      simp [observeGall, hh, List.filter_append, hx, hy, suffix_swap x y]
    · simp [observeGall, List.filter_append, hx, hy]
  · by_cases hy : y ∈ selected <;> simp [observeGall, List.filter_append, hx, hy]

variable {X : Type*} [DecidableEq X]

lemma occurrence {taxa : Finset X} {g : Gall X} (hg : validGall taxa g) (x : X) :
    x ∈ g.left ++ g.right ↔ x ∈ taxa ∧ x ≠ g.hybrid := by
  have hh := (List.nodup_cons.mp hg.1).1
  rw [←hg.2,List.mem_toFinset,List.mem_cons]
  grind

lemma hybrid_mem {taxa : Finset X} {g : Gall X} (hg : validGall taxa g) :
    g.hybrid ∈ taxa := by rw [←hg.2]; simp

lemma observe_sides {taxa Y : Finset X} {g : Gall X}
    (hg : validGall taxa g) (hh : g.hybrid ∈ Y)
    {x : X} (hx : x ∈ taxa) (hne : x ≠ g.hybrid) (hY : x ∈ Y) :
    observeGall g Y =
      .gall g.hybrid (arms (chosen Y g.left) (chosen Y g.right)) := by
  have h : x ∈ chosen Y g.left ∨ x ∈ chosen Y g.right := by
    have hl := (occurrence hg x).mpr ⟨hx,hne⟩
    simpa [hY] using hl
  have pos : chosen Y g.left ≠ [] ∨ chosen Y g.right ≠ [] :=
    h.imp (fun h e => by rw [e] at h; simp at h) (fun h e => by rw [e] at h; simp at h)
  exact ite_eq_left ⟨hh,pos⟩

lemma anchored_extract {taxa : Finset X} {a b : Gall X}
    (va : validGall taxa a) {x : X} (hx : x ∈ taxa) (hne : x ≠ a.hybrid)
    {Y : Finset X} (hh : a.hybrid ∈ Y) (hY : x ∈ Y)
    (eq : observeGall a Y = observeGall b Y) :
    a.hybrid = b.hybrid ∧
    arms (chosen Y a.left) (chosen Y a.right) =
      arms (chosen Y b.left) (chosen Y b.right) := by
  rw [observe_sides va hh hx hne hY] at eq
  simp only [observeGall] at eq
  split at eq
  · exact Topology.gall.inj eq
  · contradiction

lemma pivot {taxa : Finset X} (large : 3 ≤ taxa.card) {h : X} (ht : h ∈ taxa) (x : X) :
    ∃ y ∈ taxa, y ≠ h ∧ y ≠ x := by
  obtain ⟨y,hy,ne⟩ := exists_mem_ne
    (show 1 < (taxa.erase h).card by rw [card_erase_of_mem ht]; omega) x
  exact ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1,ne⟩

lemma gall_word_valid (taxa : Finset X) {h x y : X} (ht : h ∈ taxa)
    (xt : x ∈ taxa) (yt : y ∈ taxa) (hx : h ≠ x) (hy : h ≠ y) (xy : x ≠ y) :
    validGall taxa ⟨h,[x,y],(((taxa.erase h).erase x).erase y).toList⟩ := by
  constructor
  · simp [hx,hy,xy,Finset.nodup_toList]
  · ext i
    simp
    grind

/-- `lem:gall` -/
theorem swap_pair {X : Type*} [DecidableEq X] (taxa : Finset X) (h x y : X)
    (ht : h ∈ taxa) (xt : x ∈ taxa) (yt : y ∈ taxa)
    (hx : h ≠ x) (hy : h ≠ y) (xy : x ≠ y) :
    ∃ a b : Gall X, validGall taxa a ∧ validGall taxa b ∧
      a.hybrid = h ∧ b.hybrid = h ∧ ¬ sameGall a b ∧
        ∀ Y : Finset X, observeGall a Y ≠ observeGall b Y ↔
          h ∈ Y ∧ x ∈ Y ∧ y ∈ Y := by
  let w := (((taxa.erase h).erase x).erase y).toList
  let a : Gall X := ⟨h,[x,y],w⟩
  let b : Gall X := ⟨h,[y,x],w⟩
  have va : validGall taxa a := gall_word_valid taxa ht xt yt hx hy xy
  have vb : validGall taxa b := by
    have e := gall_word_valid taxa ht yt xt hy hx xy.symm
    rw [erase_right_comm] at e
    exact e
  have no (z : List X) : arms [x,y] z ≠ arms [y,x] z := by
    intro he
    rcases arms_cases he with ⟨t,_⟩|⟨u,v⟩
    · exact xy (List.cons.inj t).1
    · exact xy (List.cons.inj (u.trans v)).1
  refine ⟨a,b,va,vb,rfl,rfl,fun e => no w e.2,fun Y => ⟨?_,?_⟩⟩
  · intro hobs
    exact by_contradiction fun e => hobs (last_pair_swap_invisible [] w h x y Y e)
  · rintro ⟨hh,hxY,hyY⟩ e
    have he := anchored_extract (b := b) va xt hx.symm hh hxY e
    apply no (chosen Y w)
    simpa [chosen,a,b,hxY,hyY] using he.2

end GallCoverageProof
