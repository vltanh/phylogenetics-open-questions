module

public import LocusQuartets.RootRank

@[expose] public section

namespace LocusQuartets.Root

/-- A binary tree of distinct root lineages. Orient the children by the
numerical order of the two masks. -/
inductive Tree.On : ℕ → Tree → Prop
  | leaf (m : ℕ) (h : (lineages m).card = 1) : On m (.leaf m)
  | join {m a b : ℕ} {l r : Tree}
      (order : a < b) (disjoint : Disjoint (lineages a) (lineages b))
      (cover : lineages a ∪ lineages b = lineages m)
      (left : On a l) (right : On b r) : On m (.join l r)

theorem Tree.On.pos {m : ℕ} {t : Tree} (h : t.On m) : 0 < m := by
  induction h with
  | leaf m hs =>
    rw [← lineages_nonempty, ← Finset.card_pos, hs]
    exact Nat.zero_lt_one
  | join _ _ cover _ _ hl _ =>
    rw [← lineages_nonempty, ← cover]
    exact ((lineages_nonempty _).mpr hl).mono Finset.subset_union_left

def shapes (d m : ℕ) : List Tree := (histories d m).map Prod.snd

theorem shape_mask {m d : ℕ} {t : Tree} (h : t ∈ shapes d m) : t.mask = m := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact history_mask hq

theorem shapes_one {m : ℕ} (d : ℕ) (h : size m = 1) :
    shapes d m = [.leaf m] := by
  cases d <;> simp [shapes, histories, h]

theorem shapes_step {m : ℕ} (d : ℕ) (h : size m ≠ 1) :
    shapes (d+1) m = (cuts m).flatMap (fun (a,b) =>
      (shapes d a).flatMap fun l => (shapes d b).map (Tree.join l)) := by
  simp only [shapes, histories, beq_iff_eq, h, ite_false, List.map_flatMap,
    List.map_map, List.flatMap_map, Function.comp_def, graft]

theorem Tree.On.mem {m : ℕ} {t : Tree} (h : t.On m) (d : ℕ) (hd : size m ≤ d+1) :
    t ∈ shapes d m := by
  induction h generalizing d with
  | leaf m hm =>
    rw [lineages_card] at hm
    simp [shapes_one _ hm]
  | @join m a b l r order disjoint cover left _ ihl ihr =>
    have hab : (a,b) ∈ cuts m := mem_cuts.mpr ⟨left.pos, order, disjoint, cover⟩
    have := cut_sizes hab
    cases d with
    | zero => omega
    | succ d =>
      rw [shapes_step d (by omega)]
      exact List.mem_flatMap.mpr ⟨(a,b), hab, List.mem_flatMap.mpr ⟨l, ihl _ (by omega),
        List.mem_map.mpr ⟨r, ihr _ (by omega), rfl⟩⟩⟩

theorem shape_on {m d : ℕ} {t : Tree} (h : t ∈ shapes d m) : t.On m := by
  induction d generalizing m t with
  | zero =>
    simp only [shapes, histories] at h
    split at h
    next hs =>
      simp only [List.map_singleton, List.mem_singleton] at h
      subst t
      exact .leaf m ((lineages_card m).trans (beq_iff_eq.mp hs))
    contradiction
  | succ d ih =>
    by_cases hm : size m = 1
    · rw [shapes_one _ hm, List.mem_singleton] at h
      subst t
      exact .leaf m ((lineages_card m).trans hm)
    rw [shapes_step _ hm] at h
    obtain ⟨⟨a,b⟩, hab, ht⟩ := List.mem_flatMap.mp h
    obtain ⟨l, hl, ht'⟩ := List.mem_flatMap.mp ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨_,order,disjoint,cover⟩ := mem_cuts.mp hab
    exact .join order disjoint cover (ih hl) (ih hr)

theorem shapes_iff {m : ℕ} {t : Tree} : t ∈ shapes (size m - 1) m ↔ t.On m :=
  ⟨shape_on, fun h => h.mem _ (by omega)⟩

private theorem nodup_join (xs ys : List Tree) (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap fun l => ys.map (Tree.join l)).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · exact fun _ _ => hy.map (by intro u v he; cases he; rfl)
  · apply List.Pairwise.imp _ hx
    intro l l' hne
    apply List.disjoint_iff_ne.mpr
    intro t ht t' ht' eq
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨r', _, rfl⟩ := List.mem_map.mp ht'
    exact hne (Tree.join.inj eq).1

/-- The grouped enumeration visits each unranked labelled tree only once. -/
theorem shapes_nodup (d m : ℕ) : (shapes d m).Nodup := by
  induction d generalizing m with
  | zero =>
    simp only [shapes, histories]
    split <;> simp
  | succ d ih =>
    by_cases hm : size m = 1
    · simp [shapes_one _ hm]
    rw [shapes_step _ hm, List.nodup_flatMap]
    constructor
    · rintro ⟨a,b⟩ _
      exact nodup_join _ _ (ih a) (ih b)
    · apply List.Pairwise.imp _ (cuts_nodup m)
      rintro ⟨a,b⟩ ⟨a',b'⟩ hne
      apply List.disjoint_iff_ne.mpr
      intro t ht t' ht' eq
      obtain ⟨l, hl, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      obtain ⟨l', hl', ht'⟩ := List.mem_flatMap.mp ht'
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp ht'
      cases eq
      exact hne (Prod.ext ((shape_mask hl).symm.trans (shape_mask hl'))
        ((shape_mask hr).symm.trans (shape_mask hr')))

end LocusQuartets.Root
