module
public import GeodesicSharing.Quartet
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {D : SplitData} {a b c e : V} {L M R U V' : Network}

def Both (D : SplitData) (a b c e : V) (s : ℝ≥0) :=
  let d := hamming D.w
  ∃ S ⊆ skeleton D, WalkLen S a b (d a b) ∧ WalkLen S c e (d c e) ∧
    mass S + s ≤ d a b + d c e

theorem aligned (ha : a ∈ D.X) (hb : b ∈ D.X) (hc : c ∈ D.X) (he : e ∈ D.X)
    (h : max (hamming D.w a c + hamming D.w b e) (hamming D.w a e + hamming D.w b c) ≤
      hamming D.w a b + hamming D.w c e) :
    let d := hamming D.w
    Both D a b c e ((d a b + d c e - (d a c + d b e)) / 2) := by
  have n := no_separation ha hb hc he h
  obtain ⟨s,t,z⟩ := median_delta ha hb hc he n
  have w := quartet_balance ha hb hc he
  dsimp only at w ⊢
  rw [quartet_zero n,mul_zero,add_zero] at w
  have sub : (hamming D.w a b + hamming D.w c e - (hamming D.w a c + hamming D.w b e)) / 2 =
      hamming D.w (maj a c e) (maj e a b) := by
    rw [w,add_tsub_cancel_left,z,mul_comm,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ≥0) ≠ 0)]
  rw [sub]
  have u := median_survives D _ _ _ ha hc he
  have v := median_survives D _ _ _ he ha hb
  obtain ⟨L,l,a1,b1⟩ := skeleton_path (terminal_alive ha) u
  obtain ⟨R,r,a2,b2⟩ := skeleton_path v (terminal_alive hb)
  obtain ⟨M,m,a3,b3⟩ := skeleton_path u v
  obtain ⟨U,i,a4,b4⟩ := skeleton_path (terminal_alive hc) u
  obtain ⟨W,j,a5,b5⟩ := skeleton_path v (terminal_alive he)
  let S := (L ∪ R) ∪ (U ∪ W) ∪ M
  have lm : M ⊆ S := subset_union_right
  have li : L ∪ R ⊆ S := subset_union_left.trans subset_union_left
  have ui : U ∪ W ⊆ S := subset_union_right.trans subset_union_left
  refine ⟨S,union_subset (union_subset (union_subset l r) (union_subset i j)) m,?_,?_,?_⟩
  · rw [← s]
    exact ((a1.mono (subset_union_left.trans li)).add (a3.mono lm)).add
      (a2.mono (subset_union_right.trans li))
  · rw [← t]
    exact ((a4.mono (subset_union_left.trans ui)).add (a3.mono lm)).add
      (a5.mono (subset_union_right.trans ui))
  have price : mass S ≤ (mass L + mass R) + (mass U + mass W) + mass M :=
    (mass_subadd ..).trans (add_le_add_left ((mass_subadd ..).trans
      (add_le_add (mass_subadd ..) (mass_subadd ..))) _)
  apply (add_le_add_left price _).trans_eq
  rw [← s,← t,b1,b2,b3,b4,b5]
  ac_rfl

theorem both_routes (ha : a ∈ D.X) (hb : b ∈ D.X) (hc : c ∈ D.X) (he : e ∈ D.X) :
    Both D a b c e (saving (hamming D.w) (a,b) (c,e)) := by
  let d := hamming D.w
  let A := d a b + d c e
  let B := d a c + d b e
  let C := d a e + d b c
  change Both D a b c e (if max B C ≤ A then (A - min B C) / 2 else 0)
  split
  next h =>
    rcases le_total B C with k|k
    · rw [min_eq_left k]
      exact aligned ha hb hc he h
    rw [min_eq_right k]
    have z : max C B ≤ d a b + d e c := by
      rw [max_comm,show d e c = d c e from ham_symm ..]
      exact h
    obtain ⟨S,s,t,p,l⟩ := aligned ha hb he hc z
    rw [ham_symm D.w e c] at l p
    exact ⟨S,s,t,p.rev,l⟩
  obtain ⟨L,i,p,f⟩ := skeleton_path (terminal_alive ha) (terminal_alive hb)
  obtain ⟨R,j,q,g⟩ := skeleton_path (terminal_alive hc) (terminal_alive he)
  exact ⟨L ∪ R,union_subset i j,p.mono subset_union_left,q.mono subset_union_right,by
    rw [add_zero,← f,← g]; exact mass_subadd ..⟩

theorem two_routes (D : SplitData) (p q : Pair) (hp : p ∈ pairs D.X) (hq : q ∈ pairs D.X)
    (_hne : p ≠ q) : let d := hamming D.w
    hostOpt (skeleton D) d {p,q} = opt d {p,q} ∧
    opt d {p,q} = ↑(d p.1 p.2 + d q.1 q.2 - saving d p q) := by
  obtain ⟨a,b,_⟩ := mem_pairs.mp hp
  obtain ⟨c,e,_⟩ := mem_pairs.mp hq
  obtain ⟨G,s,t,u,w⟩ := both_routes a b c e
  have r : realizes (hamming D.w) {p,q} G := by
    apply in_host s
    intro z h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact t
    exact u
  have l := two_lower D.metric hp hq
  have k := opt_host (E := ({p,q} : Finset Pair)) (d := hamming D.w) (skeleton D)
  have j := (host_le s r).trans (show len G ≤
    ↑(hamming D.w p.1 p.2 + hamming D.w q.1 q.2 - saving (hamming D.w) p q) from by
      rw [len_eq,ENNReal.coe_le_coe]
      exact le_tsub_of_add_le_right w)
  exact ⟨le_antisymm (j.trans l) k,le_antisymm (k.trans j) l⟩

end GeodesicSharing
