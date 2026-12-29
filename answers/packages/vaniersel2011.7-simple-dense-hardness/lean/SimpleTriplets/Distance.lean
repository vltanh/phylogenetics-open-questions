module

public import SimpleTriplets.Wedge
public import SimpleTriplets.Cardinality
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets
open Finset

variable {a b c d : Tree} {x y z w : ℕ} {C X F : Taxa}

variable {S A B D E U V W : Taxa} {H : Finset Taxa}

theorem Division.smaller (d : Division S A B) : A.card < S.card ∧ B.card < S.card := by
  have l := card_pos.mpr d.left
  have r := card_pos.mpr d.right
  rw [← d.eq,card_union_of_disjoint d.apart]
  omega

theorem cell_size {T : Profile} (R : Taxa) (m : R ∈ ambiguous X T) : R.card = 3 :=
  (mem_powersetCard.mp (mem_filter.mp m).1).2

theorem internal_cost {S : Taxa} (p : Pair a b) (pr : NoSharedCluster a b)
    (sub : S ⊂ a.labels) (cl : ClosedBy (a.clades ∪ b.clades) S) :
    S.card.choose 2 ≤ (crowded (ambiguous a.labels (Data a b)) S).card := by
  by_cases n : 2 ≤ S.card
  · obtain ⟨D,hd,E,he,dp,r,z,hz,ne⟩ := split_union p pr sub n
    have split := split_across p cl sub.1 hd dp hz ne
    have sep : Disjoint S {z} := by simp [ne]
    have bound := crowded_cross cell_size r sep split
    rw [card_singleton,Nat.mul_one] at bound
    have left := internal_cost p pr (Finset.ssubset_of_subset_of_ssubset inter_subset_left sub)
      (cl.shrink hd)
    have right := internal_cost p pr (Finset.ssubset_of_subset_of_ssubset inter_subset_left sub)
      (cl.shrink he)
    have eq : S.card = (S ∩ D).card + (S ∩ E).card :=
      (congrArg Finset.card r.eq.symm).trans (card_union_of_disjoint r.apart)
    rw [eq,choose_sum]
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add left right) _) bound
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  exact Nat.zero_le _
termination_by S.card
decreasing_by
  · exact r.smaller.1
  · exact r.smaller.2

theorem root_parts (h : a.valid) (n : 3 ≤ a.labels.card) :
    ∃ A ∈ a.clades, ∃ B ∈ a.clades, Division a.labels A B ∧ 2 ≤ A.card := by
  cases a with
  | leaf u => simp [Tree.labels] at n
  | fork a b =>
    rw [Tree.valid] at h
    rw [Tree.labels,card_union_of_disjoint h.2.2] at n
    have l : a.labels ∈ (Tree.fork a b).clades :=
      mem_insert_of_mem (mem_union_left _ a.root_mem)
    have r : b.labels ∈ (Tree.fork a b).clades :=
      mem_insert_of_mem (mem_union_right _ b.root_mem)
    by_cases hn : 2 ≤ a.labels.card
    · exact ⟨_,l,_,r,⟨a.nonempty,b.nonempty,h.2.2,rfl⟩,hn⟩
    exact ⟨_,r,_,l,⟨b.nonempty,a.nonempty,h.2.2.symm,union_comm _ _⟩,by omega⟩

theorem Division.lsub (d : Division S A B) : A ⊂ S := by
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨d.eq ▸ (subset_union_left : A ⊆ A ∪ B),fun e => d.smaller.1.ne (congrArg _ e)⟩

theorem Division.flip (d : Division S A B) : Division S B A :=
  ⟨d.right,d.left,d.apart.symm,(union_comm _ _).trans d.eq⟩

theorem Division.dichotomy (d : Division S A B) (hx : x ∈ S) : x ∈ A ∨ x ∈ B :=
  mem_union.mp (d.eq.symm ▸ hx)

theorem opposite_mixes (l : Division S A B) (r : Division S D E) (ne : A ≠ E)
    (miss : ¬ (A ∩ D).Nonempty) : (B ∩ D).Nonempty ∧ (B ∩ E).Nonempty := by
  have sub : A ⊆ E := by
    intro x hx
    exact (r.dichotomy (l.lsub.1 hx)).resolve_left fun h => miss ⟨x,mem_inter.mpr ⟨hx,h⟩⟩
  obtain ⟨x,hx⟩ := r.left
  have bx := (l.dichotomy (r.lsub.1 hx)).resolve_left fun h => miss ⟨x,mem_inter.mpr ⟨h,hx⟩⟩
  obtain ⟨y,hy,ny⟩ := (ssubset_iff_of_subset sub).mp
    (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
  have by' := (l.dichotomy (r.flip.lsub.1 hy)).resolve_left ny
  exact ⟨⟨x,mem_inter.mpr ⟨bx,hx⟩⟩,⟨y,mem_inter.mpr ⟨by',hy⟩⟩⟩

theorem crossing_root (p : Pair a b) (pr : NoSharedCluster a b) (n : 3 ≤ a.labels.card) :
    ∃ U ∈ a.clades, ∃ V ∈ a.clades, ∃ D ∈ b.clades, ∃ E ∈ b.clades,
      Division a.labels U V ∧ Division a.labels D E ∧ Division U (U ∩ D) (U ∩ E) := by
  obtain ⟨A,ha,B,hb,l,big⟩ := root_parts p.left n
  obtain ⟨D,hd,E,he,r,_⟩ := root_parts p.right (p.eq ▸ n)
  rw [← p.eq] at r
  have miss : A ∉ b.clades := by
    intro h
    have := (pr A (mem_inter.mpr ⟨ha,h⟩)).resolve_right (ne_of_ssubset l.lsub)
    omega
  have mix : ((A ∩ D).Nonempty ∧ (A ∩ E).Nonempty) ∨
      ((B ∩ D).Nonempty ∧ (B ∩ E).Nonempty) := by
    by_cases u : (A ∩ D).Nonempty
    · by_cases v : (A ∩ E).Nonempty
      · exact Or.inl ⟨u,v⟩
      exact Or.inr (opposite_mixes l r.flip (fun e => miss (e.symm ▸ hd)) v).symm
    exact Or.inr (opposite_mixes l r (fun e => miss (e.symm ▸ he)) u)
  have mk (P : Taxa) (ps : P ⊆ a.labels) (h : (P ∩ D).Nonempty ∧ (P ∩ E).Nonempty) :
      Division P (P ∩ D) (P ∩ E) := by
    refine ⟨h.1,h.2,r.apart.mono inter_subset_right inter_subset_right,?_⟩
    rw [← inter_union_distrib_left,r.eq,inter_eq_left.mpr ps]
  rcases mix with u|v
  · exact ⟨_,ha,_,hb,_,hd,_,he,l,r,mk A l.lsub.1 u⟩
  exact ⟨_,hb,_,ha,_,hd,_,he,l.flip,r,mk B l.flip.lsub.1 v⟩

theorem root_across (hu : U ∈ a.clades) (hd : D ∈ b.clades)
    (he : E ∈ b.clades) (l : Division a.labels U V) (r : Division a.labels D E) :
    Across (ambiguous a.labels (Data a b)) (U ∩ D) (U ∩ E) V := by
  intro x hx y hy z hz
  obtain ⟨xu,xd⟩ := mem_inter.mp hx
  obtain ⟨yu,ye⟩ := mem_inter.mp hy
  have zX := l.flip.lsub.1 hz
  have zu := disjoint_right.mp l.apart hz
  rcases r.dichotomy zX with zd|ze
  · exact discordant (l.lsub.1 xu) (l.lsub.1 yu) zX (mem_union_left _ hu) xu yu zu
      (mem_union_right _ hd) xd zd (disjoint_right.mp r.apart ye)
  have h := discordant (l.lsub.1 yu) (l.lsub.1 xu) zX (mem_union_left _ hu) yu xu zu
    (mem_union_right _ he) ye ze (disjoint_left.mp r.apart xd)
  rwa [insert_comm] at h

theorem prime_distance (a b : Tree) (p : Pair a b) (pr : NoSharedCluster a b)
    (n : 3 ≤ a.labels.card) :
    (a.labels.card - 1).choose 2 ≤ (ambiguous a.labels (Data a b)).card := by
  obtain ⟨U,hu,V,hv,D,hd,E,he,l,r,split⟩ := crossing_root p pr n
  have sub := l.lsub
  have cl : ClosedBy (a.clades ∪ b.clades) U := .of_mem (mem_union_left _ hu)
  have q := internal_cost p pr (Finset.ssubset_of_subset_of_ssubset inter_subset_left sub)
    (cl.shrink (mem_union_right _ hd))
  have w := internal_cost p pr (Finset.ssubset_of_subset_of_ssubset inter_subset_left sub)
    (cl.shrink (mem_union_right _ he))
  have g := internal_cost p pr l.flip.lsub (.of_mem (mem_union_left _ hv))
  have cross := crowded_cross cell_size split l.apart (root_across hu hd he l r)
  have combine := crowded_add (H := ambiguous a.labels (Data a b)) cell_size l
  have total := card_le_card (filter_subset
    (fun t : Taxa => 2 ≤ (t ∩ a.labels).card) (ambiguous a.labels (Data a b)))
  have sz : a.labels.card = (U ∩ D).card + (U ∩ E).card + V.card := by
    calc
      _ = U.card + V.card := (congrArg Finset.card l.eq.symm).trans
        (card_union_of_disjoint l.apart)
      _ = _ := congrArg (· + V.card) ((congrArg Finset.card split.eq.symm).trans
          (card_union_of_disjoint split.apart))
  rw [sz]
  refine (choose_three _ _ _ (card_pos.mpr split.left) (card_pos.mpr split.right)
    (card_pos.mpr l.right)).trans ?_
  exact (Nat.add_le_add ((Nat.add_le_add_right (Nat.add_le_add q w) _).trans cross) g).trans
    (combine.trans total)

end SimpleTriplets
