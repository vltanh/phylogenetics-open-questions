module
public import ClockRegions.MetricSpaceLaw
public import ClockRegions.Mimic
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ClockRegions
open Finset Filter Topology
open scoped Classical

variable {X : Type} [Fintype X]


theorem common_law (S T : Set (X → ℝ)) (p : X → ℝ) (hp : law p)
    (s : p ∈ closure (convexHull ℝ S)) (t : p ∈ closure (convexHull ℝ T))
    (E : X → Prop) (r : ℝ)
    (left : ∀ q ∈ S, eventMass q E ≤ r)
    (right : ∀ q ∈ T, eventMass q (fun x => ¬ E x) ≤ r) :
    1/2 ≤ r := by
  have sum : eventMass p E + eventMass p (fun x => ¬ E x) = 1 := by
    rw [eventMass,eventMass,sum_filter,sum_filter,← sum_add_distrib,← hp.2]
    apply sum_congr rfl
    intro x _
    by_cases h : E x <;> simp [h]
  linarith [extend_event S E r left p s, extend_event T _ r right p t]

theorem overlap (p q : X → ℝ) (hp : law p) (hq : law q) :
    affinity p q ≤ 1 ∧ (affinity p q = 1 ↔ p = q) := by
  have gap : (∑ x, (Real.sqrt (p x) - Real.sqrt (q x))^2) = 2 - 2*affinity p q := by
    simp only [sub_sq,Real.sq_sqrt (hp.1 _),Real.sq_sqrt (hq.1 _),sum_add_distrib,
      sum_sub_distrib,hp.2,hq.2,mul_assoc,← mul_sum,affinity]
    ring
  have nn := fun x (_ : x ∈ (univ : Finset X)) => sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x))
  refine ⟨by linarith [sum_nonneg nn],?_,?_⟩
  · intro h
    have z := (sum_eq_zero_iff_of_nonneg nn).mp (by linarith)
    funext x
    have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp (z x (mem_univ x)))
    exact Real.sqrt_inj (hp.1 x) (hq.1 x) |>.mp eq
  · rintro rfl
    simp [affinity,← sq,Real.sq_sqrt (hp.1 _),hp.2]


variable {I K : Type} [Fintype I] [Fintype K]

omit [Fintype X] in
theorem mix_product (w : K → ℝ) (hw : law w) (F : I → X → K → ℝ)
    (S : Set (X → ℝ)) (all : ∀ k : I → K, (fun x => ∏ i, F i x (k i)) ∈ S) :
    (fun x => ∏ i, ∑ k, w k * F i x k) ∈ convexHull ℝ S := by
  let W := fun k : I → K => ∏ i, w (k i)
  let G := fun (k : I → K) (x : X) => ∏ i, F i x (k i)
  have mass : (∑ k, W k) = 1 := by
    rw [show W = (fun k : I → K => ∏ i, w (k i)) from rfl,← Fintype.prod_sum]
    simp [hw.2]
  have eq : (fun x => ∏ i, ∑ k, w k * F i x k) = ∑ k, W k • G k := by
    funext x
    rw [Fintype.prod_sum,Finset.sum_apply]
    simp only [prod_mul_distrib,Pi.smul_apply,smul_eq_mul,W,G]
  rw [eq]
  exact (convex_convexHull ℝ S).sum_mem (fun _ _ => prod_nonneg (fun _ _ => hw.1 _))
    mass (fun k _ => subset_convexHull ℝ _ (all k))

theorem bounded_blocks (a b r h : ℝ) (age : a < b) (pos : 0 < h) (m : ℕ) :
    let n := Fintype.card (Fin (m+1) × Fin (m+1))
    ∃ t s : ℝ, a < t ∧ t < s ∧ s < b ∧
      ∀ (F : I → X → List Term), (∀ i x, (F i x).length ≤ m) →
      ∀ (S T : Set (X → ℝ)),
      (∀ k : I → Fin n, (fun x => ∏ i,
         block (F i x) (nodes r h (k i)) (sisters r h t (k i))) ∈ S) →
      (∀ k : I → Fin n, (fun x => ∏ i,
         block (F i x) (nodes r h (k i)) (sisters r h s (k i))) ∈ T) →
      (∀ p ∈ S, law p) →
      ∀ (E : X → Prop) (u : ℝ), (∀ p ∈ S, eventMass p E ≤ u) →
        (∀ q ∈ T, eventMass q (fun x => ¬ E x) ≤ u) → 1/2 ≤ u := by
  obtain ⟨t,s,lt,mid,gt,w,v,hw,hv,equal⟩ := ambiguity a b r h age pos m
  refine ⟨t,s,lt,mid,gt,?_⟩
  intro F cap S T left right valid E u hs ht
  let n := Fintype.card (Fin (m+1) × Fin (m+1))
  let g := fun z i x (k : Fin n) => block (F i x) (nodes r h k) (sisters r h z k)
  have ha := mix_product w hw (g t) S left
  have hb := mix_product v hv (g s) T right
  have eq : (fun x => ∏ i, ∑ k, v k * g s i x k) = (fun x => ∏ i, ∑ k, w k * g t i x k) :=
    funext fun x => prod_congr rfl (fun i _ => equal _ (cap i x))
  rw [eq] at hb
  have lawS : S ⊆ {p | law p} := fun p hp => valid p hp
  have cx : Convex ℝ {p : X → ℝ | law p} := by
    intro p hp q hq d e hd he sum
    change law p at hp
    change law q at hq
    refine ⟨fun x => add_nonneg (mul_nonneg hd (hp.1 x)) (mul_nonneg he (hq.1 x)),?_⟩
    simp [sum_add_distrib,← mul_sum,hp.2,hq.2,sum]
  exact common_law S T _ (convexHull_min lawS cx ha) (subset_closure ha)
    (subset_closure hb) E u hs ht

end ClockRegions
