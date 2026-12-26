module
public import Alloc.Defs
@[expose] public noncomputable section
namespace Alloc
open Finset

theorem no_return (w : Price) (u v : ℝ) (n a b s : ℕ) (x y : Strand)
    (hx : Short w u n x) (hy : Short w v n y) (ha : a ≤ s) (hb : s ≤ b) (bn : b ≤ n)
    (left : x a = y a) (right : x b = y b)
    (test : Test u v (cost w x a b) (cost w y a b)) : x s = y s := by
  by_contra ne
  exact (not_lt_of_ge (test (hx a b y (ha.trans hb) bn left right ⟨s,ha,hb,ne⟩)))
    (hy a b x (ha.trans hb) bn left.symm right.symm ⟨s,ha,hb,Ne.symm ne⟩)

theorem miss {K : Type} [Fintype K] (x y : Routes K) (s : ℕ)
    (sx : Function.Injective (fun i => x i s)) (sy : Function.Injective (fun i => y i s))
    (diff : sites x s ≠ sites y s) : ∃ j, ∀ i, x i s ≠ y j s := by
  by_contra! bad
  apply diff
  have sub : sites y s ⊆ sites x s := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    obtain ⟨i,eq⟩ := bad j
    exact mem_image.mpr ⟨i,mem_univ _,eq⟩
  symm
  apply eq_of_subset_of_card_le sub
  unfold sites
  rw [card_image_of_injective _ sx,card_image_of_injective _ sy]

theorem fresh {K : Type} [Fintype K] {n r : ℕ} (w : Price) (u v : ℝ) (c : Cuts n r)
    (x y : Routes K) (pt : ℕ → K → K → ℕ) (h : ℕ)
    (sx : Strong w u n x) (sy : Strong w v n y)
    (test : Checks w u v c x y pt h) (a b : ℕ) (pa : 0 < a) (ab : a < b)
    (br : b ≤ r) (near : b ≤ a + h) (i j : K)
    (aa : Meets c x y a i j (pt a i j)) (bb : Meets c x y b i j (pt b i j)) :
    x i (c.d b) = y j (c.d b) := by
  have z := ((c.inside a pa (by omega)).2.trans (c.sorted (a+1) b ab (by omega)))
  have last := c.sorted (b+1) (r+1) (by omega) le_rfl
  rw [c.finish] at last
  exact no_return w u v n _ _ _ _ _ (sx.2.1 i) (sy.2.1 j) (aa.2.1.trans z)
    bb.1 (bb.2.1.trans ((c.inside b (by omega) br).2.trans last))
    aa.2.2 bb.2.2 (test.1 a b pa ab br near i j aa bb)

theorem common {K : Type} [Fintype K] {n r : ℕ} (w : Price) (u v : ℝ) (c : Cuts n r)
    (x y : Routes K) (pt : ℕ → K → K → ℕ) (h : ℕ)
    (sx : Strong w u n x) (sy : Strong w v n y)
    (full : Full c x y) (chosen : Contacts c x y pt) (test : Checks w u v c x y pt h)
    (cap : Fintype.card K * Fintype.card K < h)
    (a : ℕ) (enough : a+h ≤ r) :
    ∃ b, a < b ∧ b ≤ a+h ∧ sites x (c.d b) = sites y (c.d b) := by
  classical
  by_contra! diff
  have bad (q : Fin h) : ∃ z : K × K,
      Meets c x y (a+q.val+1) z.1 z.2 (pt (a+q.val+1) z.1 z.2) ∧
      x z.1 (c.d (a+q.val+1)) ≠ y z.2 (c.d (a+q.val+1)) := by
    have last := c.sorted (a+q.val+1) (r+1) (by omega) le_rfl
    rw [c.finish] at last
    obtain ⟨j,hj⟩ := miss x y _ (sx.1 _ (Nat.zero_le _) last)
      (sy.1 _ (Nat.zero_le _) last) (diff (a+q.val+1) (by omega) (by omega))
    obtain ⟨i,s,hit⟩ := full (a+q.val+1) (by omega) (by omega) j
    exact ⟨(i,j),chosen _ i j ⟨s,hit⟩,hj i⟩
  choose f hf using bad
  have none (k l : Fin h) (lt : k < l) (eq : f k = f l) : False := by
    have first := (hf k).1
    rw [eq] at first
    have : k.val < l.val := lt
    exact (hf l).2 (fresh w u v c x y pt h sx sy test (a+k.val+1) (a+l.val+1)
      (by omega) (by omega) (by omega) (by omega) _ _ first (hf l).1)
  obtain ⟨k,l,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact cap)
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact none k l lt eq
  · exact none l k lt eq.symm

end Alloc
