module

public import InheritanceMoments.MixtureDefs

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

/-- J indexes alignment entries and B indexes lineage and site pairs. -/
abbrev ArrayDNA (J : Type*) := (J → DNA) → ℝ

def groupLabel {J B : Type*} [Fintype J] [DecidableEq B] (ρ : J → B)
    (k : J → DNA) (b : B) : DNA :=
  ((Finset.univ.filter (fun i => ρ i = b)).toList.map k).foldr combine neutral

def shift {J B : Type*} (ρ : J → B) (z : B → DNA) (x : J → DNA) : J → DNA :=
  fun i => combine (x i) (z (ρ i))

/-- Survival with a common additive substitution on descendants of each lineage. -/
def branch {J B : Type*} [Fintype B] [DecidableEq B]
    (ρ : J → B) (r d t : ℝ) (v : ArrayDNA J) : ArrayDNA J :=
  fun y => Real.exp (-r*t) * ∑ z : B → DNA,
    (∏ b, substitution (d*t) neutral (z b)) * v (shift ρ z y)

/-- The final ancestral word is uniform and copied to all its descendants. -/
def ancestral {J B : Type*} [DecidableEq J] [Fintype J] [Fintype B] [DecidableEq B]
    (ρ : J → B) : ArrayDNA J :=
  fun y => (∑ z : B → DNA, if y = z ∘ ρ then (1 : ℝ) else 0) / 4^Fintype.card B

structure Population (J B S : Type*) where
  index : S → J → B
  hazard : S → ℝ
  decay : ℝ
  jumps : S → List (ℝ × S)

def atMode {J B S : Type*} [Fintype J] [Fintype B] [DecidableEq B]
    (M : Population J B S) (k : J → DNA) : Epoch S where
  loss s := M.hazard s + M.decay * activeSites (groupLabel (M.index s) k)
  jumps := M.jumps
  boundary := fun _ => 0

def epochDNA {J B S : Type*} [Fintype B] [DecidableEq B]
    (M : Population J B S) (v : S → ArrayDNA J) : ℕ → S → ℝ → ArrayDNA J
  | 0, s, t => branch (M.index s) (M.hazard s) M.decay t (v s)
  | n+1, s, t => fun y =>
      branch (M.index s) (M.hazard s) M.decay t (v s) y +
      ((M.jumps s).map fun e => e.1 * ∫ u in (0:ℝ)..t,
        branch (M.index s) (M.hazard s) M.decay u (epochDNA M v n e.2 (t-u)) y).sum

def rootDNA {J B S : Type*} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    (M : Population J B S) : ℕ → S → ArrayDNA J
  | 0, s => ancestral (M.index s)
  | n+1, s => if (M.jumps s).isEmpty then ancestral (M.index s) else
    fun y => ((M.jumps s).map fun e => e.1 * ∫ u in Set.Ioi (0:ℝ),
      branch (M.index s) (M.hazard s) M.decay u (rootDNA M n e.2) y).sum

def rootMode {J B S : Type*} [Fintype J] [Fintype B] [DecidableEq B]
    (M : Population J B S) (k : J → DNA) : ℕ → S → ℝ
  | 0, s => if ∀ b, groupLabel (M.index s) k b = neutral then 1 else 0
  | n+1, s => if (M.jumps s).isEmpty then
      if ∀ b, groupLabel (M.index s) k b = neutral then 1 else 0
    else ((M.jumps s).map fun e =>
      e.1 * rootMode M k n e.2 / (atMode M k).loss s).sum

inductive Stage (I J B S : Type*) where
  | elapsed (M : Population J B S) (n : ℕ) (t : ℝ)
  | pulse (choices : S → List ((I → ℕ) × (I → ℕ) × S))

def onDNA {I J B S : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (p : I → unitInterval) :
    Stage I J B S → (S → ArrayDNA J) → S → ArrayDNA J
  | .elapsed M n t, v, s => epochDNA M v n s t
  | .pulse choices, v, s => fun y =>
      ((choices s).map fun e => monomial e.1 e.2.1 p * v e.2.2 y).sum

def onMode {I J B S : Type*} [Fintype J] [Fintype B] [DecidableEq B]
    (k : J → DNA) : Stage I J B S → Layer I S
  | .elapsed M n t => timeLayer I (atMode M k) n t
  | .pulse choices => routingLayer choices

def regularStage {I J B S : Type*} [Fintype J] [Fintype B] [DecidableEq B] :
    Stage I J B S → Prop
  | .elapsed M _ _ => ∀ k, descending (atMode M k)
  | .pulse _ => True

def positiveRoot {J B S : Type*} [Fintype J] [Fintype B] [DecidableEq B]
    (M : Population J B S) : Prop :=
  ∀ k s, ¬(M.jumps s).isEmpty → 0 < (atMode M k).loss s

end

end InheritanceMoments
