module

public import CoverTransfer.Decode

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

private theorem guardLow {E : Type} (g : Guard E) (i : Inc E) :
    1 ≤ move false (g.port (i,true)) + move false (g.port (i,false)) + guardRoute g i := by
  have h : 1 ≤ move false (g.port (i,g.pick i)) + guardRoute g i := by
    unfold guardRoute
    cases g.port (i,g.pick i) <;> cases g.label i <;> decide
  cases e : g.pick i <;> rw [e] at h <;> omega

theorem twoGuards {E : Type} [Fintype E] (front back : Guard E) :
    4 * Fintype.card E ≤ (∑ w, (move false (front.port w) + move (back.port w) false)) +
      ∑ i, (guardRoute front i + guardRoute back i) := by
  have h : 4 * Fintype.card E = (∑ _i : Inc E, (2:ℕ)) := by
    simp [Inc,Fintype.card_prod]
    ring
  rw [h,Fintype.sum_prod_type (fun w => move false (front.port w) + move (back.port w) false),
    ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_bool]
  have b (x : Bool) : move x false = move false x := by cases x <;> rfl
  rw [b,b]
  have x := guardLow front i
  have y := guardLow back i
  omega

private theorem beforeTail (xs ys : List Bool) (B : ℕ) (bound : ∀ a, B ≤ flips a ys)
    (s : Bool) : flips s xs + B ≤ flips s (xs ++ ys) := by
  induction xs generalizing s with
  | nil => simpa [flips] using bound s
  | cons x xs ih =>
    rw [flips,List.cons_append,flips,add_assoc]
    exact Nat.add_le_add_left (ih x) _

private theorem dropFirst (a : Bool) (xs : List Bool) :
    flips (firstState xs) xs ≤ flips a xs := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs => simp [flips,firstState,move]

private theorem wireInternal {E : Type} (order : OrderAt E) (w : Rail E)
    (passes : List (Pass E)) (b a : Bool) :
    (passes.map fun P => transitions order P w).sum + move b false ≤
      flips a ((passes.flatMap fun P => bits order P w) ++ [b,false]) := by
  induction passes generalizing a with
  | nil => simp [flips]
  | cons P ps ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.append_assoc,add_assoc]
    exact (Nat.add_le_add_right (dropFirst a _) _).trans (beforeTail _ _ _ ih a)

theorem wireLow {E : Type} (order : OrderAt E) (w : Rail E)
    (front back : Guard E) (passes : List (Pass E)) (q : Bool) :
    (move false (front.port w) + move (back.port w) false) +
      (passes.map fun P => transitions order P w).sum ≤
    path false (q :: wire order front back passes w) false := by
  have hi := wireInternal order w passes (back.port w) (front.port w)
  have g : move false (front.port w) ≤ move false q + move q (front.port w) := by
    cases q <;> cases front.port w <;> decide
  simp only [path,wire,List.cons_append,List.append_assoc,List.nil_append,flips]
  omega

private theorem totalPasses {V E : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (passes : List (Pass E)) :
    (passes.map (passCost own order)).sum =
      (∑ w, (passes.map fun P => transitions order P w).sum) +
      (passes.map (passRoutes own)).sum := by
  induction passes with
  | nil => simp
  | cons P ps ih =>
    simp only [List.map_cons,List.sum_cons,ih,passCost,sum_add_distrib]
    omega

theorem guardAccount {V E R : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (B : Scaffold R E) (lab : R ⊕ Rail E → Bool)
    (front back : Guard E) (passes : List (Pass E)) :
    4 * Fintype.card E + (passes.map (passCost own order)).sum ≤
      networkScore own order B lab front back passes := by
  have w := sum_le_sum (s := univ)
    fun w _ => wireLow order w front back passes (lab (.inr w))
  rw [sum_add_distrib] at w
  have g := twoGuards front back
  rw [totalPasses,networkScore]
  omega

private theorem constantBits (s : Bool) (xs : List Bool)
    (h : ∀ x ∈ xs, x = s) (ys : List Bool) :
    flips s (xs ++ ys) = flips s ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,flips,h x (by simp),ih (fun a ha => h a (by simp [ha]))]
    simp [move]

theorem constantWire {V E : Type} (own : Inc E → V) (order : OrderAt E)
    (c : V → Bool) (t : ℕ) (w : Rail E) :
    path false (false :: wire order (staticGuard own c) (staticGuard own c)
      (List.replicate t (staticPass own c)) w) false =
      if staticBit own c w then 2 else 0 := by
  have h : ∀ x ∈ ((List.replicate t (staticPass own c)).flatMap fun P => bits order P w),
      x = staticBit own c w := by
    intro x hx
    obtain ⟨P,hp,hx⟩ := List.mem_flatMap.mp hx
    have eq := (List.mem_replicate.mp hp).2
    subst P
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
    rfl
  simp only [path,wire,List.cons_append,List.append_assoc,staticGuard,flips]
  rw [constantBits _ _ h]
  cases staticBit own c w <;> rfl

theorem staticScore {V E R : Type} [Fintype E] (own : Inc E → V) (order : OrderAt E)
    (B : Scaffold R E) (c : V → Bool) (t : ℕ) :
    networkScore own order B (fun _ => false) (staticGuard own c) (staticGuard own c)
      (List.replicate t (staticPass own c)) = 4 * Fintype.card E + t * uncut own c := by
  have h (i : Inc E) : guardRoute (staticGuard own c) i = 0 := by
    simp [guardRoute,staticGuard,move,staticBit]
  have k (i : Inc E) : (∑ b : Bool, if staticBit own c (i,b) then (2:ℕ) else 0) = 2 := by
    rw [Fintype.sum_bool]
    by_cases e : c (own i) = true <;> simp [staticBit,e]
  simp only [networkScore,constantWire,h,List.map_replicate,List.sum_replicate,staticRoutes]
  rw [Fintype.sum_prod_type]
  simp only [k]
  simp [Inc,Fintype.card_prod,move]
  ring

end
end CoverTransfer
