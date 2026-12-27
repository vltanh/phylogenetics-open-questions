module

public import CoverTransfer.TreeBound
public import CoverTransfer.Truncate

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

private theorem avgPenalty {S : Type} [Fintype S] (q : S → ℝ)
    (prob : distribution q) (A : Finset S) : avg q (fine A) = 1 - weight q A := by
  have a : avg q (fine A) + weight q A = 1 := by
    unfold avg weight
    have b : (∑ i ∈ A, q i) = ∑ i, if i ∈ A then q i else 0 := by
      rw [← sum_filter]; simp
    rw [b,← sum_add_distrib,← prob.2]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ A <;> simp [fine,h]
  linarith

theorem orientDemand {V S : Type} [Fintype S] [LinearOrder S] (d : Demand V S)
    (p q : V → S → ℝ) (h : ∀ v, truncated (p v) (q v))
    (a : initialSet d.wanted) :
    avg (q (side d p)) (fine d.wanted) ≤ due d p := by
  rw [avgPenalty _ (h _).1]
  have t := prefixMass _ _ (h (side d p)) d.wanted a
  have b : weight (p d.left) d.wanted + weight (p d.right) d.wanted ≤
      2 * weight (p (side d p)) d.wanted := by
    unfold side
    split <;> linarith
  unfold due
  rcases le_total 1 (2 * weight (p (side d p)) d.wanted) with l|r
  · rw [min_eq_left l] at t
    exact (sub_nonpos.mpr t).trans (le_max_right _ _)
  rw [min_eq_right r] at t
  exact le_trans (by linarith) (le_max_left _ _)

private theorem grouped {V S J : Type} [Fintype V] [Fintype S] [Fintype J]
    (D : J → Demand V S) (p q u : V → S → ℝ) :
    (∑ v, avg (q v) (assigned D p u v)) =
    (∑ v, avg (q v) (u v)) + ∑ j, avg (q (side (D j) p)) (fine (D j).wanted) := by
  have e (v : V) : avg (q v) (assigned D p u v) =
      avg (q v) (u v) + ∑ j, if side (D j) p = v then avg (q v) (fine (D j).wanted) else 0 := by
    simp only [avg,assigned,mul_add,mul_sum,sum_add_distrib]
    rw [sum_comm (s := (univ : Finset S)) (t := (univ : Finset J))]
    simp only [mul_ite,mul_zero,sum_ite_irrel,sum_const_zero]
  simp only [e,sum_add_distrib]
  rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset J))]
  simp

private theorem doubledUnary {S : Type} [Fintype S] [LinearOrder S]
    (p q u : S → ℝ) (h : truncated p q) (pos : ∀ s, 0 ≤ u s) :
    avg q u ≤ 2 * avg p u := by
  rw [avg,avg,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.2.1 i) (pos i)

theorem orientForest {V E J S : Type} [Fintype V] [Fintype E] [Fintype J]
    [Fintype S] [LinearOrder S] (F : Forest V E) (D : J → Demand V S)
    (u p q : V → S → ℝ) (nonneg : ∀ v i, 0 ≤ u v i)
    (nested : ∀ j, initialSet (D j).wanted)
    (law : ∀ v, distribution (p v)) (trunc : ∀ v, truncated (p v) (q v)) :
    treeLP F univ (assigned D p u) q ≤ 2 * spsLP F D u p := by
  have tests := sum_le_sum (s := univ) fun j _ => orientDemand (D j) p q trunc (nested j)
  have vertices := sum_le_sum (s := univ)
    fun v _ => doubledUnary _ _ (u v) (trunc v) (nonneg v)
  have arcs := sum_le_sum (s := univ)
    fun i _ => doubleVariation _ _ _ _ (law (F.src i)) (law (F.dst i))
      (trunc (F.src i)) (trunc (F.dst i))
  have z : 0 ≤ ∑ j, due (D j) p := sum_nonneg fun j _ => le_max_right _ _
  rw [← mul_sum] at vertices arcs
  unfold spsLP treeLP
  rw [grouped]
  linarith

private theorem diracTV {S : Type} [Fintype S] (s t : S) :
    tv (pointMass s) (pointMass t) = change s t := by
  by_cases h : s = t
  · simp [tv,change,h]
  have a (i : S) : max (pointMass s i - pointMass t i) 0 =
      (if s = i then 1 else (0:ℝ)) := by
    by_cases e : s = i
    · subst i
      simp [pointMass,Ne.symm h]
    by_cases f : t = i <;> norm_num [pointMass,e,f]
  simp [tv,a,change,h]

private theorem diracDue {V S : Type} (d : Demand V S) (x : V → S) :
    due d (fun v => pointMass (x v)) =
      min (fine d.wanted (x d.left)) (fine d.wanted (x d.right)) := by
  by_cases l : x d.left ∈ d.wanted <;> by_cases r : x d.right ∈ d.wanted <;>
    norm_num [due,fine,weight,pointMass,l,r]

theorem integralCost {V E J S : Type} [Fintype V] [Fintype E] [Fintype J] [Fintype S]
    (F : Forest V E) (D : J → Demand V S) (u : V → S → ℝ) (x : V → S) :
    spsLP F D u (fun v => pointMass (x v)) = spsCost F D u x := by
  have a (v : V) : avg (pointMass (x v)) (u v) = u v (x v) := by
    simp [avg,pointMass,ite_mul]
  simp only [spsCost,spsLP,treeLP,treeCost,diracDue,diracTV,a]

private theorem pointProb {S : Type} [Fintype S] (s : S) :
    distribution (pointMass s) := by
  constructor
  · intro i
    unfold pointMass
    split <;> simp
  simp [pointMass]

theorem nestedDouble {V E J S : Type} [Fintype V] [Fintype E] [Fintype J]
    [Fintype S] [Nonempty S] [LinearOrder S] (F : Forest V E) (D : J → Demand V S)
    (u p : V → S → ℝ) (nonneg : ∀ v i, 0 ≤ u v i)
    (nested : ∀ j, initialSet (D j).wanted) (law : ∀ v, distribution (p v))
    (optimal : ∀ q, (∀ v, distribution (q v)) → spsLP F D u p ≤ spsLP F D u q) :
    ∃ x, ∀ y, treeCost F univ (assigned D p u) x ≤ 2 * spsCost F D u y := by
  choose q h using fun v => truncateExists (p v) (law v)
  obtain ⟨x,tx⟩ := forestLabelling F univ (assigned D p u) q (fun v => (h v).1)
  refine ⟨x,fun y => (tx.trans (orientForest F D u p q nonneg nested law h)).trans ?_⟩
  rw [← integralCost]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply optimal
  intro v
  exact pointProb _

end
end CoverTransfer
