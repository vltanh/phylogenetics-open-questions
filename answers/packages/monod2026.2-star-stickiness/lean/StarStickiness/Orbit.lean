module

public import StarStickiness.Margins

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter
open scoped BigOperators Topology Classical

variable {X : Type*} [DecidableEq X]

theorem relabel_pair (p : Equiv.Perm X) {x y : X} (h : x ≠ y) :
    relabelPair p (pairOf x y h) = pairOf (p x) (p y) (p.injective.ne h) := by
  apply Subtype.ext
  simp [relabelPair,pairOf]

theorem undo_pair (p : Equiv.Perm X) (e : LeafPair X) :
    relabelPair p.symm (relabelPair p e) = e := by
  obtain ⟨x,y,h,rfl⟩ := pair_rep e
  apply Subtype.ext
  simp [pairOf,relabelPair]

def pairPerm (p : Equiv.Perm X) : Equiv.Perm (LeafPair X) where
  toFun := relabelPair p
  invFun := relabelPair p.symm
  left_inv := undo_pair p
  right_inv := undo_pair p.symm

theorem relabel_mul (p q : Equiv.Perm X) (e : LeafPair X) :
    relabelPair p (relabelPair q e) = relabelPair (p*q) e := by
  obtain ⟨a,b,h,rfl⟩ := pair_rep e
  rw [relabel_pair,relabel_pair,relabel_pair]
  rfl

theorem pair_transitive (e f : LeafPair X) : ∃ p : Equiv.Perm X, relabelPair p e = f := by
  obtain ⟨a,b,h,rfl⟩ := pair_rep e
  obtain ⟨x,y,h',rfl⟩ := pair_rep f
  let p := Equiv.swap a x
  have hx : p a = x := Equiv.swap_apply_left _ _
  have hb : x ≠ p b := hx ▸ p.injective.ne h
  refine ⟨p.trans (Equiv.swap (p b) y),?_⟩
  rw [relabel_pair]
  apply Subtype.ext
  simp [pairOf,hx,Equiv.swap_apply_of_ne_of_ne hb h']

theorem ultra_relabel {y : LeafPair X → ℝ} (hy : Ultra y) (p : Equiv.Perm X) :
    Ultra (relabel p y) := by
  intro a b c hab hac hbc
  unfold relabel
  rw [relabel_pair,relabel_pair,relabel_pair]
  exact hy _ _ _ _ _ _

theorem radius_relabel (y : LeafPair X → ℝ) (p : Equiv.Perm X) :
    Radius (relabel p y) = Radius y := by
  have hr : Set.range (relabel p y) = Set.range y := by
    ext a
    constructor
    · rintro ⟨e,rfl⟩
      exact ⟨relabelPair p e,rfl⟩
    rintro ⟨e,rfl⟩
    exact ⟨relabelPair p.symm e,congrArg y (undo_pair p.symm e)⟩
  rw [Radius,hr]
  rfl

variable [Fintype X]

theorem max_relabel (y : LeafPair X → ℝ) (p : Equiv.Perm X) (e : LeafPair X) :
    e ∈ MaximumSet (relabel p y) ↔ relabelPair p e ∈ MaximumSet y := by
  rw [MaximumSet,MaximumSet,mem_filter,mem_filter]
  simp only [mem_univ,true_and,relabel]
  refine ⟨fun h f => ?_,fun h _ => h _⟩
  have he : relabelPair p (relabelPair p.symm f) = f := undo_pair p.symm f
  simpa only [he] using h (relabelPair p.symm f)

theorem min_relabel (y : LeafPair X → ℝ) (p : Equiv.Perm X) (e : LeafPair X) :
    e ∈ MinimumSet (relabel p y) ↔ relabelPair p e ∈ MinimumSet y := by
  rw [MinimumSet,MinimumSet,mem_filter,mem_filter]
  simp only [mem_univ,true_and,relabel]
  refine ⟨fun h f => ?_,fun h _ => h _⟩
  have he : relabelPair p (relabelPair p.symm f) = f := undo_pair p.symm f
  simpa only [he] using h (relabelPair p.symm f)

theorem pair_average (f : LeafPair X → ℝ) (e : LeafPair X) :
    (Fintype.card (LeafPair X) : ℝ) * (∑ p : Equiv.Perm X, f (relabelPair p e)) =
      (Fintype.card (Equiv.Perm X) : ℝ) * ∑ a, f a := by
  have hsum (a : LeafPair X) : (∑ p : Equiv.Perm X, f (relabelPair p e)) =
      ∑ p : Equiv.Perm X, f (relabelPair p a) := by
    obtain ⟨q,hq⟩ := pair_transitive a e
    apply Fintype.sum_equiv (Equiv.mulRight q)
    intro p
    rw [← hq,relabel_mul]
    rfl
  calc
    _ = ∑ _a : LeafPair X, ∑ p : Equiv.Perm X, f (relabelPair p e) := by simp
    _ = ∑ a : LeafPair X, ∑ p : Equiv.Perm X, f (relabelPair p a) :=
      sum_congr rfl (fun a _ => hsum a)
    _ = ∑ _p : Equiv.Perm X, ∑ a, f a := by
      rw [sum_comm]
      exact sum_congr rfl (fun p _ => Equiv.sum_comp (pairPerm p) f)
    _ = _ := by simp

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_eq (p : Prop) [Decidable p] : bit p = if p then 1 else 0 := by
  unfold bit
  split <;> simp_all

theorem count_inter {E : Type*} [DecidableEq E] (w s : Finset E) :
    (∑ e ∈ w, bit (e ∈ s)) = ((s ∩ w).card : ℝ) := by
  have h : (w.filter fun e => e ∈ s) = s ∩ w := by ext; simp [and_comm]
  simp only [bit_eq,sum_boole,h]

theorem orbit_counts (s : Finset (LeafPair X))
    (sets : Equiv.Perm X → Finset (LeafPair X))
    (h : ∀ p e, e ∈ sets p ↔ relabelPair p e ∈ s) :
    (∀ p, (sets p).card = s.card) ∧
    (∀ e, (Fintype.card (LeafPair X) : ℝ) * (∑ p, bit (e ∈ sets p)) =
      (Fintype.card (Equiv.Perm X) : ℝ) * (s.card : ℝ)) ∧
    (∀ w, (Fintype.card (LeafPair X) : ℝ) * (∑ p, (((sets p) ∩ w).card : ℝ)) =
      (Fintype.card (Equiv.Perm X) : ℝ) * (s.card : ℝ) * (w.card : ℝ)) := by
  have hsum (e : LeafPair X) : (Fintype.card (LeafPair X) : ℝ) * (∑ p, bit (e ∈ sets p)) =
      (Fintype.card (Equiv.Perm X) : ℝ) * (s.card : ℝ) := by
    have t := pair_average (fun a => bit (a ∈ s)) e
    rw [count_inter,inter_univ] at t
    simp only [h,t]
  refine ⟨fun p => ?_,hsum,fun w => ?_⟩
  · have he : (∑ e : LeafPair X, bit (e ∈ sets p)) = ∑ e : LeafPair X, bit (e ∈ s) := by
      simp only [h]
      exact Equiv.sum_comp (pairPerm p) (fun e => bit (e ∈ s))
    rw [count_inter,inter_univ,count_inter,inter_univ] at he
    exact_mod_cast he
  simp_rw [← count_inter]
  rw [sum_comm,mul_sum]
  simp_rw [hsum]
  simp [mul_comm]

end StarStickinessDraft
