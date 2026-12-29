module

public import BinetCounts.RootCuts
public import BinetCounts.FiniteJoin

@[expose] public section
namespace BinetCounts

open Finset

variable {E : Edges} [DecidableRel E] {X A B : Taxa}

omit [DecidableRel E] in
theorem split_bounds {ser : Bool} (h : Split E X ser A B) :
    (A.card ≤ X.card ∧ B.card ≤ X.card) ∧
    (A.Nonempty → B.card < X.card) ∧ (B.Nonempty → A.card < X.card) := by
  have he : X.card = A.card + B.card := h.2.1 ▸ card_union_of_disjoint h.1
  simp only [← card_pos]
  omega

theorem count_ordinary (prev : Taxa → Counts)
    (h : ∀ Y : Taxa, Y.card < X.card → Correct E Y (prev Y)) :
    Counted (networkAt E X) (nextOrdinary E prev X) := by
  have hl : Counted (leafAt E X) (leafLabels E X).card := by
    classical
    refine ⟨(leafLabels E X).image Net.leaf, card_image_of_injective _ ?_, ?_⟩
    · intro a b h
      exact Net.leaf.inj h
    · intro z
      simp only [mem_image, leafAt]
  have hf : Counted (Join (cuts E X .fork) (networkAt E) (networkAt E) Net.fork)
      (convolve (cuts E X .fork) (fun A => (prev A).ordinary) (fun B => (prev B).ordinary)) := by
    apply count_join
    · rintro ⟨A,B⟩ hc
      obtain ⟨hs,_,hB⟩ := mem_cuts.mp hc
      exact (h A ((split_bounds hs).2.2 hB)).1
    · rintro ⟨A,B⟩ hc
      obtain ⟨hs,⟨a,ha,_⟩,_⟩ := mem_cuts.mp hc
      exact (h B ((split_bounds hs).2.1 ⟨a,ha⟩)).1
    · intro p _ q _ a b c d ha hb hc hd he
      obtain ⟨rfl,rfl⟩ := Net.fork.inj he
      exact ⟨Prod.ext ((network_taxa ha).symm.trans (network_taxa hc))
        ((network_taxa hb).symm.trans (network_taxa hd)),rfl,rfl⟩
  have hg : Counted (Join (cuts E X .gall) (sideAt E) (networkAt E) Side.attach)
      (convolve (cuts E X .gall) (fun A => (prev A).side) (fun B => (prev B).ordinary)) := by
    apply count_join
    · rintro ⟨A,B⟩ hc
      obtain ⟨hs,_,hB⟩ := mem_cuts.mp hc
      exact (h A ((split_bounds hs).2.2 hB)).2.2
    · rintro ⟨A,B⟩ hc
      obtain ⟨hs,hA,_⟩ := mem_cuts.mp hc
      exact (h B ((split_bounds hs).2.1 hA)).1
    · rintro p _ q _ ⟨a,l,r⟩ b ⟨c,u,v⟩ d ha hb hc hd he
      obtain ⟨rfl,rfl,rfl,rfl⟩ := Net.gall.inj he
      exact ⟨Prod.ext ((side_taxa ha).symm.trans (side_taxa hc))
        ((network_taxa hb).symm.trans (network_taxa hd)),rfl,rfl⟩
  have hlf := hl.add hf (by
    rintro n ⟨a,_,rfl⟩ ⟨_,_,l,r,_,_,he⟩
    cases he)
  rw [show networkAt E X = _ from funext fun n => propext (root_choices E X n)]
  apply hlf.add hg
  rintro _ (⟨a,_,rfl⟩ | ⟨_,_,l,r,_,_,rfl⟩) ⟨_,_,s,b,_,_,he⟩ <;> cases he

theorem count_forest (prev : Taxa → Counts)
    (h : ∀ Y : Taxa, Y.card < X.card → Correct E Y (prev Y)) :
    Counted (forestAt E X) (nextForest E prev X) := by
  have he : Counted (emptyAt X) (if X = ∅ then 1 else 0) := by
    classical
    split
    · next hx => exact ⟨{[]}, by simp, by simp [emptyAt,hx]⟩
    · next hx => exact ⟨∅,by simp,by simp [emptyAt,hx]⟩
  have ht : Counted (Join (cuts E X .cons) (networkAt E) (forestAt E) List.cons)
      (convolve (cuts E X .cons) (nextOrdinary E prev) (fun B => (prev B).forest)) := by
    apply count_join
    · rintro ⟨A,B⟩ hc
      obtain ⟨hs,_⟩ := mem_cuts.mp hc
      exact count_ordinary prev (fun Y hy => h Y (hy.trans_le (split_bounds hs).1.1))
    · rintro ⟨A,B⟩ hc
      obtain ⟨hs,hA⟩ := mem_cuts.mp hc
      exact (h B ((split_bounds hs).2.1 hA)).2.1
    · intro p _ q _ a b c d ha hb hc hd hh
      obtain ⟨rfl,rfl⟩ := List.cons.inj hh
      exact ⟨Prod.ext ((network_taxa ha).symm.trans (network_taxa hc))
        ((forest_taxa hb).symm.trans (forest_taxa hd)),rfl,rfl⟩
  rw [show forestAt E X = _ from funext fun l => propext (forest_choices E X l)]
  apply he.add ht
  rintro _ ⟨_,rfl⟩ ⟨_,_,n,l,_,_,hh⟩
  cases hh

theorem next_correct (prev : Taxa → Counts)
    (h : ∀ Y : Taxa, Y.card < X.card → Correct E Y (prev Y)) :
    Correct E X (nextCounts E prev X) := by
  refine ⟨count_ordinary prev h,count_forest prev h,?_⟩
  rw [show sideAt E X = _ from funext fun s => propext (side_choices E X s)]
  apply count_join
  · rintro ⟨A,B⟩ hc
    obtain ⟨hs,_⟩ := mem_cuts.mp hc
    exact count_forest prev (fun Y hy => h Y (hy.trans_le (split_bounds hs).1.1))
  · rintro ⟨A,B⟩ hc
    obtain ⟨hs,_⟩ := mem_cuts.mp hc
    exact count_forest prev (fun Y hy => h Y (hy.trans_le (split_bounds hs).1.2))
  · rintro ⟨A,B⟩ hp ⟨C,D⟩ hq a b c d ha hb hc hd he
    cases a with
    | nil => exact False.elim (left_nonempty E X hp ha rfl)
    | cons i l =>
      cases c with
      | nil => exact False.elim (left_nonempty E X hq hc rfl)
      | cons j r =>
        obtain ⟨rfl,rfl,rfl⟩ := Side.mk.inj he
        exact ⟨Prod.ext ((forest_taxa ha).symm.trans (forest_taxa hc))
          ((forest_taxa hb).symm.trans (forest_taxa hd)),rfl,rfl⟩

theorem table_correct (E : Edges) [DecidableRel E] (d : ℕ) (X : Taxa) (h : X.card ≤ d) :
    Correct E X (table E d X) := by
  induction d generalizing X with
  | zero =>
    rw [table]
    exact next_correct _ (fun Y hy => by omega)
  | succ d ih =>
    rw [table]
    exact next_correct _ (fun Y hy => ih Y (by omega))

theorem network_count (E : Edges) [DecidableRel E] (X : Taxa) :
    Finite {n // networkAt E X n} ∧ Nat.card {n // networkAt E X n} = countNetworks E X :=
  (table_correct E X.card X le_rfl).1.card

omit [DecidableRel E] in
theorem networkAt_iff (n : Net) :
    networkAt E X n ↔ n.Valid ∧ n.taxa = X ∧
      ∀ a ∈ X, ∀ b ∈ X, (n.rel a b ↔ E a b) := by
  constructor
  · rintro ⟨⟨hn,hx,h⟩,hc⟩
    exact ⟨⟨hn,hc⟩,hx,fun a ha b hb => by simpa [ha,hb] using h a b⟩
  · rintro ⟨⟨hn,hc⟩,rfl,h⟩
    refine ⟨⟨hn,rfl,fun a b => ⟨?_,?_⟩⟩,hc⟩
    · intro he
      obtain ⟨ha,hb⟩ := rel_mem_taxa n he
      exact ⟨ha,hb,(h a ha b hb).mp he⟩
    · rintro ⟨ha,hb,he⟩
      exact (h a ha b hb).mpr he

theorem count_iff (E : Edges) [DecidableRel E] (X : Taxa) :
    (0 < countNetworks E X ↔ ∃ n, networkAt E X n) ∧
    (countNetworks E X = 1 ↔ ∃! n, networkAt E X n) := by
  obtain ⟨s,h,hs⟩ := (table_correct E X.card X le_rfl).1
  change s.card = countNetworks E X at h
  rw [← h, card_pos, card_eq_one]
  constructor
  · exact ⟨fun ⟨x,hx⟩ => ⟨x,(hs x).mp hx⟩,fun ⟨x,hx⟩ => ⟨x,(hs x).mpr hx⟩⟩
  · constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,(hs x).mp (mem_singleton_self x),fun y hy => mem_singleton.mp ((hs y).mpr hy)⟩
    · rintro ⟨x,hx,hu⟩
      refine ⟨x,?_⟩
      ext y
      rw [hs,mem_singleton]
      exact ⟨hu y, fun he => he.symm ▸ hx⟩

end BinetCounts
