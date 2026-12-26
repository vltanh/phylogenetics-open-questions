module
public import SplitDecorations.Defs

public section
namespace SplitDecorations
open Finset

theorem generator_bounds {degrees : List ℕ} {e r : ℕ} (hd : ∀ d ∈ degrees, 3 ≤ d)
    (hs : degrees.sum = 2 * e) (hr : r + degrees.length = e + 1) :
    degrees.length + 2 ≤ 2 * r ∧ e + 3 ≤ 3 * r := by
  have sumBound : 3 * degrees.length ≤ degrees.sum := by
    clear hs hr
    induction degrees with
    | nil => simp
    | cons d rest ih =>
      have dBound := hd d (by simp)
      have restBound := ih (fun x hx => hd x (by simp [hx]))
      simp only [List.length_cons, List.sum_cons]
      omega
  omega

theorem name_injective {k i j l x y : ℕ}
    (equal : name k i j = name l x y) : k = l ∧ i = x ∧ j = y := by
  unfold name at equal
  obtain ⟨hk, hij⟩ := Nat.pair_eq_pair.mp equal
  exact ⟨hk, Nat.pair_eq_pair.mp hij⟩

theorem theta_multiplicity (d : ℕ) (ports : d = 3) :
    thetaNumber d = 4 := by
  subst d
  decide

theorem branch_factors_at_three :
    factor 3 0 = 1 ∧ factor 3 1 = 1 ∧ factor 3 2 = 4 := by
  decide

theorem elementary_path_step {n : ℕ} (D : Digraph n) (taxon v child height : ℕ)
    (internal : v ≠ taxon) (oneChild : dchildren D v = {child}) :
    paths D taxon (height + 1) v = paths D taxon height child := by
  simp [paths, internal, oneChild]

theorem two_taxon_coefficient_even (k : ℕ) :
    coefficient 2 ({{1}} : System) (2 * k) = 1 := by
  classical
  simp only [coefficient, Finset.filter_singleton, Finset.card_singleton]
  simp only [Nat.reduceLeDiff, ↓reduceIte, Finset.toList_empty, List.map_nil, vertexProduct,
    Nat.add_sub_cancel_left, Nat.choose_self, one_mul]
  have half : 2 * k / 2 = k := by omega
  rw [half]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj different
    have inside := Finset.mem_range.mp hj
    have positive : 2 * k - 2 * j ≠ 0 := by omega
    simp [positive]
  · simp

theorem two_taxon_coefficient_odd (k : ℕ) :
    coefficient 2 ({{1}} : System) (2 * k + 1) = 0 := by
  classical
  simp only [coefficient, Finset.filter_singleton, Finset.card_singleton]
  simp only [Nat.reduceLeDiff, ↓reduceIte, Finset.toList_empty, List.map_nil, vertexProduct,
    Nat.add_sub_cancel_left, Nat.choose_self, one_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have inside := Finset.mem_range.mp hj
  have positive : 2 * k + 1 - 2 * j ≠ 0 := by omega
  simp [positive]

private theorem cut_symm {n : ℕ} {D : Digraph n} {e : ℕ × ℕ} {a b : ℕ}
    (path : cutReach D e a b) : cutReach D e b a := by
  induction path with
  | refl => exact .refl
  | tail path step ih =>
    have reversed : cutReach D e _ _ := Relation.ReflTransGen.single
      ⟨step.1.symm, step.2.2, step.2.1⟩
    exact reversed.trans ih

private theorem cut_or_crosses {n : ℕ} {D : Digraph n} {e : ℕ × ℕ} {a b : ℕ}
    (noReverse : (e.2,e.1) ∉ D.arcs)
    (path : Relation.ReflTransGen (fun u v => (u,v) ∈ D.arcs) a b) :
    cutReach D e a b ∨ (cutReach D e a e.1 ∧ cutReach D e e.2 b) := by
  induction path with
  | refl => exact Or.inl .refl
  | @tail u v path step ih =>
    by_cases used : (u,v) = e
    · obtain ⟨sameU, sameV⟩ := Prod.mk.injEq u v e.1 e.2 |>.mp used
      rcases ih with path' | ⟨path', _⟩
      · exact Or.inr ⟨sameU ▸ path', sameV ▸ Relation.ReflTransGen.refl⟩
      · exact Or.inr ⟨path', sameV ▸ Relation.ReflTransGen.refl⟩
    · have reverse : (v,u) ≠ e := by
        intro equality
        have hu : u = e.2 := congrArg Prod.snd equality
        have hv : v = e.1 := congrArg Prod.fst equality
        exact noReverse (hu ▸ hv ▸ step)
      have allowed : ((u,v) ∈ D.arcs ∨ (v,u) ∈ D.arcs) ∧ (u,v) ≠ e ∧ (v,u) ≠ e :=
        ⟨Or.inl step, used, reverse⟩
      rcases ih with path' | ⟨path', rest⟩
      · exact Or.inl (path'.tail allowed)
      · exact Or.inr ⟨path', rest.tail allowed⟩

theorem directed_bridge {n : ℕ} {D : Digraph n} {e : ℕ × ℕ} (hd : rooted D)
    (he : e ∈ D.arcs) (hb : ¬ cutReach D e e.1 e.2) :
    cutReach D e D.root e.1 ∧ ∃ i, cutReach D e e.2 (D.lab i) := by
  classical
  obtain ⟨_, endpoints, ⟨order, ascending⟩, reach, leaves⟩ := hd
  have noReverse : (e.2,e.1) ∉ D.arcs := by
    intro reverse
    exact (not_lt_of_ge (ascending _ he).le) (ascending _ reverse)
  have sourcePresent : e.1 ∈ D.verts :=
    endpoints (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
  have targetPresent : e.2 ∈ D.verts :=
    endpoints (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  constructor
  · rcases cut_or_crosses noReverse (reach e.1 sourcePresent) with clean | ⟨_, wrong⟩
    · exact clean
    · exact False.elim (hb (cut_symm wrong))
  · let descendants := D.verts.filter (Relation.ReflTransGen (fun u v => (u,v) ∈ D.arcs) e.2)
    have populated : descendants.Nonempty := ⟨e.2, Finset.mem_filter.mpr ⟨targetPresent, .refl⟩⟩
    obtain ⟨last, inDescendants, greatest⟩ := Finset.exists_max_image descendants order populated
    obtain ⟨lastPresent, lastReached⟩ := Finset.mem_filter.mp inDescendants
    have sink : dchildren D last = ∅ := by
      by_contra nonempty
      obtain ⟨child, childMem⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
      obtain ⟨⟨u,v⟩, arcMem, rfl⟩ := Finset.mem_image.mp childMem
      obtain ⟨arc, arcSource⟩ := Finset.mem_filter.mp arcMem
      change u = last at arcSource
      subst u
      have childPresent : v ∈ D.verts :=
        endpoints (Finset.mem_union_right _ (Finset.mem_image_of_mem _ arc))
      have childIn : v ∈ descendants := Finset.mem_filter.mpr ⟨childPresent, lastReached.tail arc⟩
      exact (not_lt_of_ge (greatest v childIn)) (ascending _ arc)
    have labelled : last ∈ Finset.univ.image D.lab := by
      rw [leaves]
      exact Finset.mem_filter.mpr ⟨lastPresent, sink⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp labelled
    rcases cut_or_crosses noReverse lastReached with clean | ⟨wrong, _⟩
    · exact ⟨i, clean⟩
    · exact False.elim (hb (cut_symm wrong))

end SplitDecorations
