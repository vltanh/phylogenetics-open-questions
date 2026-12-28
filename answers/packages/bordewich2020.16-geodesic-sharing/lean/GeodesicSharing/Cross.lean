module
public import GeodesicSharing.Minimum
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

variable {x y z w u v : V} {G S T L R A B M : Network} {f : Edge → ℕ}
  {d : Dist} {E : Finset Pair} {p q : Pair} {P : Pair → Network}

def Lower (G : Network) (d : Dist) (x y : V) := (d x y : ℝ≥0∞) ≤ distIn G x y

theorem Lower.bound {a : ℝ≥0} (l : Lower G d x y) (w : WalkLen G x y a) : d x y ≤ a :=
  le_dist_iff.mp l _ w

theorem Segment.cross (a : Segment G f x y u v S L M R)
    (b : Segment G f z w u v T A M B)
    (i : Lower G d x z) (j : Lower G d y w) (k : Lower G d x w) (l : Lower G d y z) :
    d x z + d y w + 2 * mass M ≤ mass S + mass T ∧
      d x w + d y z ≤ mass S + mass T := by
  rw [a.cost,b.cost,two_mul]
  constructor
  · exact (add_le_add_left (add_le_add
      (i.bound (a.left.walk.add b.left.walk.rev))
      (j.bound (a.right.walk.rev.add b.right.walk))) _).trans_eq (by ac_rfl)
  exact (add_le_add
    (k.bound ((a.left.walk.add a.mid.walk).add b.right.walk))
    (l.bound ((a.right.walk.rev.add b.mid.walk.rev).add b.left.walk.rev))).trans_eq (by ac_rfl)

theorem Routes.share (r : Routes G f d E P) (h : realizes d E G) (sep : Separates f G)
    (hp : p ∈ E) (hq : q ∈ E) (n : (P p ∩ P q).Nonempty) :
    let (s,i,j) := sums d p q
    max i j ≤ s ∧ min i j + 2 * mass (P p ∩ P q) ≤ s := by
  have g : Positive G := h.1
  obtain ⟨u,v,L,R,a,t,w⟩ := (r.good _ hp).common g sep (r.good _ hq) n
  have l {x y} (i : x ∈ terminals E) (j : y ∈ terminals E) : Lower G d x y :=
    h.2.1 _ i _ j
  have i := l (term1 hp) (term1 hq)
  have j := l (term2 hp) (term2 hq)
  have k := l (term1 hp) (term2 hq)
  have o := l (term2 hp) (term1 hq)
  simp only [sums,← r.cost _ hp,← r.cost _ hq]
  rcases le_total (rho G q.1 u) (rho G q.1 v) with e|e
  · obtain ⟨A,M,B,b⟩ := (r.good _ hq).ordered g t w e
    have eq := b.mid.unique sep a.mid
    subst M
    obtain ⟨s,c⟩ := a.cross b i j k o
    exact ⟨max_le (le_self_add.trans s) c,(add_le_add_left (min_le_left ..) _).trans s⟩
  obtain ⟨A,M,B,b⟩ := (r.good _ hq).ordered g w t e
  have eq := b.mid.unique sep a.mid.rev
  subst M
  have rev : Segment G f q.2 q.1 u v (P q) B (P p ∩ P q) A := by
    obtain ⟨i,j⟩ := disjoint_union_right.mp b.disj
    exact ⟨b.right.rev,b.mid.rev,b.left.rev,b.union.trans (by ac_rfl),
      disjoint_union_right.mpr ⟨b.last.symm,j.symm⟩,i.symm⟩
  obtain ⟨s,c⟩ := a.cross rev k o i j
  exact ⟨max_le c (le_self_add.trans s),(add_le_add_left (min_le_right ..) _).trans s⟩

theorem Routes.interact (r : Routes G f d E P) (h : realizes d E G) (sep : Separates f G)
    (hp : p ∈ E) (hq : q ∈ E) (ne : p ≠ q) (n : (P p ∩ P q).Nonempty) :
    interacts d p q := by
  have m : 0 < mass (P p ∩ P q) := sum_pos
    (fun _ i => h.1 _ ((r.good p hp).sub (mem_inter.mp i).1)) n
  obtain ⟨k,j⟩ := r.share h sep hp hq n
  exact ⟨ne,k,lt_of_lt_of_le (lt_add_of_pos_right _ (by exact mul_pos (by norm_num : (0:ℝ≥0)<2) m)) j⟩

theorem Routes.saved (r : Routes G f d E P) (h : realizes d E G) (sep : Separates f G)
    (hp : p ∈ E) (hq : q ∈ E) : mass (P p ∩ P q) ≤ saving d p q := by
  rcases eq_empty_or_nonempty (P p ∩ P q) with a|a
  · rw [a,mass_empty];exact bot_le
  have w := r.share h sep hp hq a
  unfold saving
  generalize sums d p q = zz at w ⊢
  obtain ⟨s,i,j⟩ := zz
  dsimp only at w ⊢
  rw [ite_eq_left w.1,le_div_iff₀ (by norm_num : (0:ℝ≥0)<2),mul_comm]
  exact le_tsub_of_add_le_left w.2

theorem two_lower {X : Finset V} (hd : validMetric X d) (hp : p ∈ pairs X) (hq : q ∈ pairs X) :
    ↑(d p.1 p.2 + d q.1 q.2 - saving d p q) ≤ opt d {p,q} := by
  have s : ({p,q} : Finset Pair) ⊆ pairs X := insert_subset hp (singleton_subset_iff.mpr hq)
  obtain ⟨G,h,eq,_⟩ := local_size X d hd _ s
  obtain ⟨f,sep⟩ := separate G
  obtain ⟨P,r⟩ := choose_routes f h
  have a : p ∈ ({p,q} : Finset Pair) := by simp
  have b : q ∈ ({p,q} : Finset Pair) := by simp
  rw [← eq,len_eq,ENNReal.coe_le_coe,tsub_le_iff_right,← r.cost _ a,← r.cost _ b,
    ← show mass (P p ∪ P q) + mass (P p ∩ P q) = mass (P p) + mass (P q) from sum_union_inter ..]
  exact add_le_add (mass_mono (union_subset (r.good p a).sub (r.good q b).sub))
    (r.saved h sep a b)

end GeodesicSharing
