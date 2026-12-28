module
public import GeodesicSharing.Load
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

def tiled (X : Finset V) (E : Finset Pair) :=
  ∃ T : Finset (Finset V), (∀ t ∈ T, t ⊆ X ∧ t.card = 3) ∧
    (↑T : Set (Finset V)).PairwiseDisjoint pairs ∧ T.biUnion pairs = E

variable {D : SplitData} {a b c : V} {t : Finset V} {E : Finset Pair}

theorem triple_sort (m : t.card = 3) :
    ∃ a b c, t = {a,b,c} ∧ Encodable.encode a < Encodable.encode b ∧
      Encodable.encode b < Encodable.encode c := by
  obtain ⟨x,y,z,i,j,k,rfl⟩ := card_eq_three.mp m
  have l : Encodable.encode x ≠ Encodable.encode y := fun e => i (Encodable.encode_injective e)
  have r : Encodable.encode x ≠ Encodable.encode z := fun e => j (Encodable.encode_injective e)
  have h : Encodable.encode y ≠ Encodable.encode z := fun e => k (Encodable.encode_injective e)
  rcases lt_or_gt_of_ne l with u|u
  · rcases lt_or_gt_of_ne h with v|v
    · exact ⟨x,y,z,rfl,u,v⟩
    rcases lt_or_gt_of_ne r with w|w
    · exact ⟨x,z,y,by ext;simp only [mem_insert,mem_singleton];tauto,w,v⟩
    exact ⟨z,x,y,by ext;simp only [mem_insert,mem_singleton];tauto,w,u⟩
  rcases lt_or_gt_of_ne r with v|v
  · exact ⟨y,x,z,by ext;simp only [mem_insert,mem_singleton];tauto,u,v⟩
  rcases lt_or_gt_of_ne h with w|w
  · exact ⟨y,z,x,by ext;simp only [mem_insert,mem_singleton];tauto,w,v⟩
  exact ⟨z,y,x,by ext;simp only [mem_insert,mem_singleton];tauto,w,u⟩

theorem triple_pairs (u : Encodable.encode a < Encodable.encode b)
    (v : Encodable.encode b < Encodable.encode c) :
    pairs {a,b,c} = {(a,b),(a,c),(b,c)} := by
  ext ⟨i,j⟩
  simp only [mem_pairs,mem_insert,mem_singleton,Prod.mk.injEq]
  grind

theorem median_lengths (w : Nat → ℝ≥0) (a b c : V) :
    let d := hamming w
    let m := maj a b c
    d a m + d b m = d a b ∧ d a m + d c m = d a c ∧ d b m + d c m = d b c := by
  dsimp only
  rw [ham_symm w b (maj ..),ham_symm w c (maj ..)]
  refine ⟨ham_add w ?_,ham_add w ?_,?_⟩
  · intro i;simp only [mem_delta,mem_maj];grind only
  · intro i;simp only [mem_delta,mem_maj];grind only
  rw [ham_symm w (maj ..) b]
  apply ham_add
  intro i;simp only [mem_delta,mem_maj];grind only

theorem triangle_tree (s : t ⊆ D.X) (h : t.card = 3) :
    ∃ G ⊆ skeleton D, realizes (hamming D.w) (pairs t) G ∧
      mass G ≤ total (hamming D.w) (pairs t) / 2 := by
  obtain ⟨a,b,c,rfl,u,v⟩ := triple_sort h
  have i := s (show a ∈ ({a,b,c} : Finset V) by simp)
  have j := s (show b ∈ ({a,b,c} : Finset V) by simp)
  have k := s (show c ∈ ({a,b,c} : Finset V) by simp)
  have m := median_survives D _ _ _ i j k
  obtain ⟨A,l,p,x⟩ := skeleton_path (terminal_alive i) m
  obtain ⟨B,r,q,y⟩ := skeleton_path (terminal_alive j) m
  obtain ⟨C,o,w,z⟩ := skeleton_path (terminal_alive k) m
  obtain ⟨ab,ac,bc⟩ := median_lengths D.w a b c
  rw [triple_pairs u v]
  let G := A ∪ B ∪ C
  have g : G ⊆ skeleton D := union_subset (union_subset l r) o
  refine ⟨G,g,in_host g ?_,?_⟩
  · have a1 : A ⊆ G := subset_union_left.trans subset_union_left
    have b1 : B ⊆ G := subset_union_right.trans subset_union_left
    have c1 : C ⊆ G := subset_union_right
    intro e h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact ab ▸ (p.mono a1).add (q.mono b1).rev
    · exact ac ▸ (p.mono a1).add (w.mono c1).rev
    exact bc ▸ (q.mono b1).add (w.mono c1).rev
  have ab' : a ≠ b := fun e => u.ne (congrArg _ e)
  have bc' : b ≠ c := fun e => v.ne (congrArg _ e)
  have cost : mass G ≤ mass A + mass B + mass C :=
    (mass_subadd ..).trans (add_le_add_left (mass_subadd ..) _)
  apply cost.trans
  rw [le_div_iff₀ (by norm_num : (0:ℝ≥0)<2),mul_two,x,y,z]
  simp only [total,sum_insert (show (a,b) ∉ ({(a,c),(b,c)} : Finset Pair) by simp [bc']),
    sum_insert (show (a,c) ∉ ({(b,c)} : Finset Pair) by simp [ab']),sum_singleton,← ab,← ac,← bc]
  exact le_of_eq (by ac_rfl)

theorem triangle_optimum (D : SplitData) (E : Finset Pair)
    (t : tiled D.X E) (h : doubleLoad (hamming D.w) E) :
    let d := hamming D.w
    hostOpt (skeleton D) d E = opt d E ∧ opt d E = ↑(total d E / 2) := by
  obtain ⟨T,s,r,rfl⟩ := t
  have a (i) (m : i ∈ T) := triangle_tree (s i m).1 (s i m).2
  choose! P p g l using a
  have k := biUnion_subset_iff_forall_subset.mpr p
  have m : realizes (hamming D.w) (T.biUnion pairs) (T.biUnion P) := by
    apply in_host k
    intro q u
    obtain ⟨i,b,c⟩ := mem_biUnion.mp u
    exact (realized_walk (g _ b) c).mono (subset_biUnion_of_mem P b)
  have ub : len (T.biUnion P) ≤ ↑(total (hamming D.w) (T.biUnion pairs) / 2) := by
    apply (len_biUnion ..).trans
    unfold total
    rw [sum_biUnion r,sum_div,ENNReal.ofNNReal_finsetSum]
    exact sum_le_sum fun i b => by rw [len_eq,ENNReal.coe_le_coe];exact l i b
  have u := (host_le k m).trans ub
  have v := load_lower _ _ h
  exact ⟨le_antisymm (u.trans v) (opt_host _),le_antisymm ((opt_host _).trans u) v⟩

end GeodesicSharing
