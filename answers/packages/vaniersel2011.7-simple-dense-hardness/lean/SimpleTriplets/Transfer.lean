module

public import SimpleTriplets.Wrap
public import SimpleTriplets.Simplicity
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets
open Finset

variable {a b c d : Tree} {x y z w : ℕ} {C X F : Taxa}

variable {s : Cost}

theorem prime_opt (opt : Optima s) (p : Pair a b) (sz : 3 ≤ a.labels.card)
    (pr : NoSharedCluster a b) :
    Opt (SimpleFeasible a.labels (Data a b)) (ordered s a b) := by
  obtain ⟨⟨N,fit,cap⟩,best⟩ := opt.triplet p sz
  refine ⟨⟨N,fit,every_witness_simple a b p.left p.right p.eq sz pr N fit,cap⟩,?_⟩
  rintro k ⟨N',fit',_,cap'⟩
  exact best k ⟨N',fit',cap'⟩

theorem hybrid_iff (opt : Optima s) (p : Pair a b) (k : ℕ) :
    HybridFeasible a b k ↔ ordered s a b ≤ k := by
  refine ⟨(opt.display p).2 _,?_⟩
  obtain ⟨N,good,l,r,cap⟩ := (opt.display p).1
  exact fun h => ⟨N,good,l,r,cap.trans h⟩

theorem simple_iff {T : Profile} {h : ℕ} (opt : Opt (SimpleFeasible X T) h) (k : ℕ) :
    SimpleFeasible X T k ↔ h ≤ k := by
  refine ⟨opt.2 _,?_⟩
  obtain ⟨N,fit,sim,cap⟩ := opt.1
  exact fun h => ⟨N,fit,sim,cap.trans h⟩

theorem bounded_overhead (law : CostLaws s) (opt : Optima s)
    (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hn : 2 ≤ a.labels.card)
    (h m : Nat) (hh : Opt (HybridFeasible a b) h) (hm : 1 ≤ m) :
    ∃ A B r, A.valid ∧ B.valid ∧ A.labels = B.labels ∧ 3 ≤ A.labels.card ∧
      A.labels.card ≤ 2 + m * (a.labels.card - 1) ∧ NoSharedCluster A B ∧
      Opt (SimpleFeasible A.labels (Data A B)) r ∧ m*h ≤ r ∧ r ≤ m*h+1 := by
  have p : Pair a b := ⟨ha,hb,hx⟩
  have eq : ordered s a b = h := le_antisymm ((opt.display p).2 _ hh.1) (hh.2 _ (opt.display p).1)
  obtain ⟨c,d,mark,sz,dis,H⟩ := stacked law p hn m hm 0 {1}
  have fresh : 1 ∉ c.labels := fun h => disjoint_left.mp dis
    (mem_erase.mpr ⟨by decide,h⟩) (mem_singleton_self _)
  have pair := wrap_pair mark fresh
  have pr := wrap_prime mark fresh
  have card : (c.out 1).labels.card = m * (a.labels.card - 1) + 2 := by
    rw [Tree.out_labels,card_insert_of_notMem fresh,sz]
  have pos : 1 ≤ m * (a.labels.card - 1) := Nat.mul_pos hm (by omega)
  have big : 3 ≤ (c.out 1).labels.card := by omega
  have costs := wrap_cost law mark fresh
  rw [H,eq] at costs
  exact ⟨_,_,_,pair.left,pair.right,pair.eq,big,by omega,pr,prime_opt opt pair big pr,costs⟩

theorem simultaneous_thresholds (law : CostLaws s) (opt : Optima s)
    (a b : Tree) (ha : a.valid) (hb : b.valid)
    (hx : a.labels = b.labels) (hn : 2 ≤ a.labels.card) :
    ∃ A B, A.valid ∧ B.valid ∧ A.labels = B.labels ∧ NoSharedCluster A B ∧
      3 ≤ A.labels.card ∧ A.labels.card ≤ 2 * a.labels.card ∧
      ∀ k, HybridFeasible a b k ↔ SimpleFeasible A.labels (Data A B) (2*k+1) := by
  have p : Pair a b := ⟨ha,hb,hx⟩
  obtain ⟨A,B,r,l,g,eq,lo,hi,pr,hr,lower,upper⟩ :=
    bounded_overhead law opt a b ha hb hx hn _ 2 (opt.display p) (by decide)
  refine ⟨A,B,l,g,eq,pr,lo,by omega,fun k => ?_⟩
  rw [hybrid_iff opt p,simple_iff hr]
  exact threshold_of_double_bounds lower upper k

theorem exact_reduction (law : CostLaws s) (opt : Optima s)
    (a b : Tree) (p : Pair a b) (hn : 2 ≤ a.labels.card) (m : ℕ) (hm : 1 ≤ m) :
    ∃ A B, Pair A B ∧ A.labels.card = m * (a.labels.card - 1) + 3 ∧
      NoSharedCluster A B ∧ Opt (SimpleFeasible A.labels (Data A B)) (m * ordered s a b + 1) ∧
      ∀ k, HybridFeasible a b k ↔ SimpleFeasible A.labels (Data A B) (m*k+1) := by
  obtain ⟨c,d,mark,sz,dis,H⟩ := stacked law p hn m hm 0 {1,2}
  have hx : 1 ∉ c.labels := fun h => disjoint_left.mp dis (mem_erase.mpr ⟨by decide,h⟩) (by decide)
  have hy : 2 ∉ c.labels := fun h => disjoint_left.mp dis (mem_erase.mpr ⟨by decide,h⟩) (by decide)
  obtain ⟨pair,pr,eq⟩ := exact_wrap law mark hx hy (by decide)
  have card : ((c.out 2).out 1).labels.card = m * (a.labels.card - 1) + 3 := by
    rw [Tree.out_labels,Tree.out_labels,card_insert_of_notMem (by simp [hx]),
      card_insert_of_notMem hy,sz]
  have best := prime_opt opt pair (by omega) pr
  rw [eq,H] at best
  refine ⟨_,_,pair,card,pr,best,fun k => ?_⟩
  rw [hybrid_iff opt p,simple_iff best,Nat.add_le_add_iff_right, Nat.mul_le_mul_left_iff hm]

end SimpleTriplets
