module
public import MixtureRisk.Interval
public import MixtureRisk.Robust
public import MixtureRisk.Push
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

theorem boundary (g : ℝ → ℝ) (mono : StrictMono g) (a b : ℝ) (ha : 0 < a) :
    let h := g (2*b+a) - 2*g (a+b) + g (3*a)
    (2*g (a+b) < g (2*b+a) + g (3*a) ↔ 0 < h) ∧
    (g (2*b+a) + g (3*a) < 2*g (a+b) ↔ h < 0) ∧
    (2*g (a+b) = g (2*b+a) + g (3*a) ↔ h = 0) ∧
    2*g (a+b) < 2*g (2*a+b) := by
  intro h
  unfold h
  have rising := mono (show a+b < 2*a+b by linarith)
  refine ⟨?_,?_,?_,?_⟩
  all_goals first | linarith | constructor <;> intro h <;> linarith

theorem falling (w R : I → ℝ) (hw : law w) (i j : I)
    (wi : 0 < w i) (wj : 0 < w j) (lt : R i < R j)
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    let g := MixtureRisk.dist w R
    g (2*(b+t)+a) - 2*g (a+(b+t)) + g (3*a) <
      g (2*b+a) - 2*g (a+b) + g (3*a) := by
  intro g
  have step := exchange w R hw i j wi wj lt (a+b) b t hb ht
  have step' := exchange w R hw i j wi wj lt (a+b) (b+t) t (by linarith) ht
  unfold g
  ring_nf at step step' ⊢
  linarith

theorem mixture_region (p W : I → ℝ) (hp : law p) (g c : ℝ)
    (hg : 0 < g) (hc : 0 < c) (lb : ∀ i, c ≤ W i) :
    ∃ ε ∈ Set.Ioo (0:ℝ) 1, ∀ P, law P → (∀ i, (1-ε)*p i ≤ P i) →
      ∀ Q, (∀ i, Q i ∈ Set.Ioc (0:ℝ) 1) → score p Q + g ≤ score p W →
      score P Q < score P W := by
  obtain ⟨ε,hε,cost⟩ := positive_radius g c hg
  refine ⟨ε,hε,?_⟩
  intro P hP near Q bounds gap
  exact transport p P Q W ε g c hp hP near hε.2.le hc lb bounds gap cost

theorem model_inclusion {Y : Type} (S : Y → ℝ) (A B C E : Set Y)
    (witness : Y) (hw : witness ∈ A) (includeA : A ⊆ B)
    (includeE : E ⊆ C) (loss : ∀ y ∈ C, S y < S witness) :
    witness ∈ B ∧ ∀ y ∈ E, S y < S witness := by
  exact ⟨includeA hw,fun y hy => loss y (includeE hy)⟩

end MixtureRisk
