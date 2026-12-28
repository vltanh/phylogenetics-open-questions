module

public import NetworkPrecision.Process
public import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal

variable {n : ℕ} {X : Type} {N : BinaryNetwork n X} {i v p q w : Vertex n}
variable [Fintype X] [DecidableEq X] {u : Noise n (Fintype.card X)}
  {x y : Lineage X} {xs : Forest X} {b : Reticulation N → Bool}
  {t : Vertex n → Vertex n → ℝ} {st : State n X}
variable {γ : Vertex n → ℝ}

variable {Ω A B : Type} [MeasurableSpace Ω] {z : Ω → A}

def reads (z : Ω → A) := ∀ P : A → Prop, MeasurableSet {w | P (z w)}

lemma reads.const (a : A) : reads (fun _ : Ω => a) := by
  intro P
  by_cases h : P a <;> simp [h]

lemma reads.map (h : reads z) (f : A → B) : reads (fun w => f (z w)) :=
  fun P => h (fun a => P (f a))

lemma reads.measurable (h : reads z) [MeasurableSpace B] (f : A → B) :
    Measurable (fun w => f (z w)) := fun S _ => h (fun a => f a ∈ S)

lemma reads.bind [Countable A] (h : reads z) (f : A → Ω → B)
    (j : ∀ a, reads (f a)) : reads (fun w => f (z w) w) := by
  intro P
  rw [show {w | P (f (z w) w)} = ⋃ a, {w | z w = a} ∩ {w | P (f a w)} by
    ext w
    simp]
  exact MeasurableSet.iUnion (fun a => (h (· = a)).inter (j a P))

lemma reads.ite {p : Ω → Prop} [DecidablePred p] {y : Ω → A}
    (v : MeasurableSet {w | p w}) (h : reads z) (j : reads y) :
    reads (fun w => if p w then z w else y w) := by
  intro P
  rw [show {w | P (if p w then z w else y w)} =
      {w | p w} ∩ {w | P (z w)} ∪ {w | p w}ᶜ ∩ {w | P (y w)} by
    ext w
    by_cases a : p w <;> simp [a]]
  exact (v.inter (h P)).union (v.compl.inter (j P))

lemma reads.filter (f : Ω → A → Bool) (h : ∀ a, MeasurableSet {w | f w a})
    (l : List A) : reads (fun w => l.filter (f w)) := by
  induction l with
  | nil => exact .const []
  | cons a s ih =>
    simp only [List.filter_cons]
    exact reads.ite (h a) (ih.map (List.cons a)) ih

instance lineage_finite [Finite A] : Finite (Lineage A) :=
  Finite.of_injective (fun x => (x.leaves,x.clades)) (by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    simp_all)

lemma reads.partition [Countable A] (f : Ω → A → Bool)
    (h : ∀ a, MeasurableSet {w | f w a}) (l : List A) :
    reads (fun w => l.partition (f w)) := by
  simp only [List.partition_eq_filter_filter]
  have b := reads.filter (fun w => not ∘ f w) (fun a => by
    rw [show {w | (not ∘ f w) a = true} = {w | f w a = true}ᶜ from by ext w;simp]
    exact (h a).compl) l
  exact (reads.filter f h l).bind (fun xs w => (xs,l.filter (not ∘ f w)))
    (fun xs => b.map (Prod.mk xs))

lemma measurable_draw {k : ℕ} (tag : Fin 3) (v p : Vertex n) (j : ℕ) :
    Measurable (fun u : Noise n k => draw u tag v p j) := by
  unfold draw
  by_cases h : j < k + 1
  · simp only [dite_eq_left h]
    exact measurable_pi_apply _
  simp [h]

omit [Fintype X] in
lemma reads_merge {z : Ω → ℝ} (h : Measurable z) (xs : Forest X) :
    reads (fun w => mergeAt (z w) xs) := by
  let idx := fun w => ⌊z w * ((pairIndices xs.length).length : ℝ)⌋₊
  have a : Measurable idx := (h.mul_const _).nat_floor
  have b : reads idx := fun P => a (Set.to_countable {n | P n}).measurableSet
  unfold mergeAt
  exact b.map (fun i =>
    match (pairIndices xs.length)[i]? with
    | none => xs
    | some (j,k) =>
      match xs[j]?,xs[k]? with
      | some x,some y => merge x y :: (xs.eraseIdx k).eraseIdx j
      | _,_ => xs)

end
end NetworkPrecision
