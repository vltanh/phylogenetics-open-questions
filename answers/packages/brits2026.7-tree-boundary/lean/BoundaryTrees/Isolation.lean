module

public import BoundaryTrees.Backbone

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

lemma balanced (o : X) (g : X → Character) : ∑ x, balance o g x = 0 := by
  rw [← sum_erase_add _ _ (mem_univ o),sum_congr (s₂ := univ.erase o) (g := g) rfl
    (fun x hx => Function.update_of_ne (mem_erase.mp hx).1 _ _)]
  rw [balance,Function.update_self,twice]

lemma balance_eq (o : X) (n : ∑ x, g x = 0) : balance o g = g := by
  rw [← sum_erase_add _ _ (mem_univ o)] at n
  rw [balance,char_solve _ _ n,Function.update_eq_self]

lemma sum_pair (u x : X) (h : Character) : ∑ y, pair u x h y = 0 := by
  simp only [pair,Pi.add_apply,sum_add_distrib,sum_single,mem_univ,ite_true,twice]

lemma canonical_sum (m : ∑ x, g x = 0) (s : Finset X) (u : X) :
    ∑ x ∈ canonical u s, g x = ∑ x ∈ s, g x := by
  rw [canonical]
  split
  · exact (char_solve _ _ ((sum_add_sum_compl s g).trans m)).symm
  rfl

lemma canonical_balance (s : Finset X) (o : X) (g : X → Character) :
    ∑ x ∈ canonical o s, g x = ∑ x ∈ s, balance o g x := by
  rw [← canonical_sum (balanced o g) s o]
  refine sum_congr rfl (fun x h => ?_)
  have n : o ∉ canonical o s := by unfold canonical;split <;> simp_all
  exact (Function.update_of_ne (fun eq : x = o => n (eq ▸ h)) _ _).symm

def ignores (U : Signal X) (s : Finset X) :=
  ∀ g h : X → Character, (∑ x, g x) = 0 → (∑ x, h x) = 0 →
    (∀ x ∈ s, g x = h x) → U g = U h

lemma ignores.factor {a : Spectrum} (u : X) (s : Finset X) :
    ignores (factor s a) (canonical u s) := by
  intro g h i j e
  rw [BoundaryTrees.factor,BoundaryTrees.factor,← canonical_sum i s u,← canonical_sum j s u,
    sum_congr rfl e]

lemma ignores.cycle (u : X) (b : CycleData C) : ignores b.core (C.far u) := by
  intro g h i j e
  have eq (s : Finset X) (v : ∀ x, C.samePort u x → (u ∈ s ↔ x ∈ s)) :
      ∑ x ∈ s, g x = ∑ x ∈ s, h x := by
    rw [← canonical_sum i s u,← canonical_sum j s u]
    refine sum_congr rfl (fun x hx => e _ ?_)
    simp only [Cycle.far,mem_filter,mem_univ,true_and]
    intro k
    have z := v _ k
    unfold canonical at hx
    split at hx
    · exact mem_compl.mp hx (z.mp (by assumption))
    exact (by assumption : u ∉ s) (z.mpr hx)
  have eqr (c) := eq (C.right c) (fun _ m => by simp only [Cycle.right,mem_compl,mem_union,m.2 c,m.1])
  have eql (c) := eq (C.left c) (fun _ m => m.2 c)
  have eqh := eq C.hub (fun _ m => m.1)
  simp only [CycleData.core,eqh,BoundaryTrees.factor,eqr,eql]

def isolated (C : Cycle X) (U : Signal X) := ∃ L : X → Spectrum, (∀ x, positiveNormalized (L x)) ∧
  ∀ g : X → Character, (∑ x, g x) = 0 → C.sparse g → U g = ∏ x, L x (g x)

omit [Fintype X] in
lemma pairaway {u v : X} (n : u ∉ s) (m : v ∉ s) (p : Character) (x : X) (b : x ∈ s) :
    pair u v p x = (0 : X → Character) x := by
  have i : x ≠ u := fun e => n (e ▸ b)
  have j : x ≠ v := fun e => m (e ▸ b)
  simp [pair,singletonLabel,i,j]

lemma isolate {U : Signal X} (u : X) (v : u ∉ s) (b : C.confined s)
    (k : healthy U) (z : ignores U s) : isolated C U := by
  let L (x : X) (p : Character) := U (pair u x p)
  have l (x) : positiveNormalized (L x) := by
    refine ⟨?_,fun _ => k.2 _⟩
    rw [show L x 0 = U (pair u x 0) from rfl,
      show pair u x 0 = 0 from funext fun _ => by simp [pair,singletonLabel],k.1]
  refine ⟨L,l,fun g n m => ?_⟩
  have trivial (x) (s0 : x ∈ s → g x = 0) : L x (g x) = 1 := by
    by_cases w : x ∈ s
    · rw [s0 w];exact (l x).1
    exact (z _ 0 (sum_pair u x _) (by simp) (pairaway v w _)).trans k.1
  by_cases ex : ∃ x ∈ s, g x ≠ 0
  · obtain ⟨x,hx,p⟩ := ex
    have y (y : X) (hy : y ∈ s) (e : y ≠ x) : g y = 0 := by
      by_contra f
      exact e (m _ _ f p (b y hy x hx))
    rw [prod_eq_single_of_mem x (mem_univ _) (fun w _ e => trivial w (fun i => y w i e))]
    refine z _ _ n (sum_pair u x _) (fun w hw => ?_)
    have nw : w ≠ u := fun e => v (e ▸ hw)
    by_cases h : w = x
    · simp [pair,singletonLabel,h,show x ≠ u from fun e => v (e ▸ hx)]
    simp [pair,singletonLabel,nw,h,y w hw h]
  push Not at ex
  rw [prod_eq_one (fun w _ => trivial w (ex w)),← k.1]
  exact z _ _ n (by simp) ex

end
end BoundaryTrees
