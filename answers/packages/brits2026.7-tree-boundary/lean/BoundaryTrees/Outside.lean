module

public import BoundaryTrees.Isolation

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

lemma normalized_mul {f g : Spectrum} (u : positiveNormalized f) (v : positiveNormalized g) :
    positiveNormalized (fun h => f h * g h) :=
  ⟨by simp [u.1,v.1],fun _ => mul_pos (u.2 _) (v.2 _)⟩

lemma isolated.mul {U V : Signal X} (u : isolated C U) (v : isolated C V) :
    isolated C (fun g => U g * V g) := by
  obtain ⟨L,h,k⟩ := u
  obtain ⟨R,i,j⟩ := v
  exact ⟨fun x t => L x t * R x t,fun x => normalized_mul (h _) (i _),fun g a b =>
    by simp only [k _ a b,j _ a b,prod_mul_distrib]⟩

lemma isolated.product {Y : Type} (S : Finset Y) (U : Y → Signal X)
    (h : ∀ i ∈ S, isolated C (U i)) : isolated C (fun g => ∏ i ∈ S, U i g) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => identity,fun _ => normalized_id,by simp [identity]⟩
  | @insert i S m ih =>
    simp only [prod_insert m]
    exact (h i (mem_insert_self _ _)).mul (ih (fun x hx => h x (mem_insert_of_mem hx)))

lemma Layout.legal.isolate_base (h : H.legal D c a) (i : Fin H.count) :
    isolated (H.cycle i) (extend one H.base.sides a) := by
  rw [show extend one H.base.sides a = fun g => ∏ s ∈ H.base.sides, factor s (a s) g by
    funext g;rw [extend,one,one_mul]]
  refine isolated.product _ (fun s => factor s (a s)) (fun s hs => ?_)
  obtain ⟨u,b⟩ := H.localCuts i _ hs
  have ok := ((h.1 s).in hs).1.1
  refine isolate u ?_ b ⟨by simp [factor,ok.1],fun _ => ok.2 _⟩ (ignores.factor _ _)
  unfold canonical
  split <;> simp_all

lemma Layout.legal.isolate_cycles (h : H.legal D c a) (i : Fin H.count) :
    isolated (H.cycle i) (fun g => ∏ j ∈ univ.erase i, (c j).core g) := by
  refine isolated.product _ (fun j => (c j).core) (fun j hj => ?_)
  obtain ⟨u,b⟩ := H.localCycles i j (mem_erase.mp hj).1.symm
  refine isolate u ?_ b (h.2 j).core (ignores.cycle _ _)
  simp [Cycle.far,Cycle.samePort]

/-- `lem:isolate` The components attached to the selected ports contribute
independent positive normalized factors. -/
theorem Proof.isolate_cycle {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D : Law) (c : H.Data) (a : Finset X → Spectrum)
    (h : H.legal D c a) (i : Fin H.count) :
    ∃ L : X → Spectrum, (∀ x, positiveNormalized (L x)) ∧ ∀ g : X → Character,
      (∑ x, g x) = 0 → (H.cycle i).sparse g →
      H.signal c a g = (c i).core g * ∏ x, L x (g x) := by
  obtain ⟨L,m,k⟩ := (h.isolate_base i).mul (h.isolate_cycles i)
  refine ⟨L,m,fun g n p => ?_⟩
  rw [Layout.signal,balance_eq _ n,← mul_prod_erase _ _ (mem_univ i),← k g n p,mul_left_comm]

lemma singles (L : X → Spectrum) (m : ∀ x, positiveNormalized (L x)) (x : X) (p : Character) :
    ∏ y, L y (singletonLabel x p y) = L x p := by
  rw [prod_eq_single_of_mem x (mem_univ _)]
  · simp [singletonLabel]
  intro y _ n
  simp [singletonLabel,n,(m y).1]

lemma singles_add (L : X → Spectrum) (m : ∀ x, positiveNormalized (L x)) (x : X)
    (p : Character) (n : g x = 0) : ∏ y, L y ((g + singletonLabel x p) y) =
    (∏ y, L y (g y)) * L x p := by
  rw [← singles L m x p,← prod_mul_distrib]
  refine prod_congr rfl (fun y _ => ?_)
  by_cases e : y = x
  · simp [e,n,(m x).1]
  simp [singletonLabel,e,(m y).1]

end
end BoundaryTrees
