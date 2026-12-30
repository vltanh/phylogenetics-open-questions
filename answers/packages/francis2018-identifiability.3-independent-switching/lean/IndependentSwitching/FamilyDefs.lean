module

public import IndependentSwitching.ResolutionDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

def Mutation (A : Type*) [Fintype A] := {μ : ℝ // 0 < μ ∧ 0 < 1 - Fintype.card A * μ}

def Switches (r : ℕ) := {p : Fin r → ℝ // ∀ i, 0 ≤ p i ∧ p i ≤ 1}

/-- A history, a labelling of its resolutions, and conditional laws with specified path marginals. -/
structure Channel (S : Set X) (a : A) where
  history : List (Peel X)
  fixedPath : anchored S history
  r : ℕ
  labels : (Fin r → Bool) ≃ Bits (hybridCount history)
  emission : Mutation A → (Fin r → Bool) → FiniteLaw (X → A)
  path : ∀ μ b (i : ActivePair S),
    letterPair a i.val.1 i.val.2 (emission μ b).mass =
      pathChannel μ.val a a (lengthProfile S history i (labels b)) / Fintype.card A
  landmark : Fin r → ActivePair S
  near : Fin r → ℕ
  short : ∀ i b, b i = false → lengthProfile S history (landmark i) (labels b) = near i
  long : ∀ i b, b i = true → near i < lengthProfile S history (landmark i) (labels b)
  prior : ∀ i j, i < j → ∀ b, lengthProfile S history (landmark i) (labels (cubeFlip b j)) =
    lengthProfile S history (landmark i) (labels b)

variable {S : Set X} {a : A} {K : Type*}

def siteLaw (C : Channel S a) (μ : Mutation A) (s : X → A) : ℝ :=
  uniformWeight (Fin C.r → Bool) * ∑ b, (C.emission μ b).mass s

abbrev Parameters (D : K → Channel S a) :=
  Σ k, Mutation A × Switches (D k).r

def adjacentLaw (D : K → Channel S a) (θ : Parameters D) : (X → A) → (X → A) → ℝ :=
  twoSiteMass θ.2.2.val ((D θ.1).emission θ.2.1)

def familyValid (D : K → Channel S a) (pick : Set (X × X) → X × X) (n : ℕ) : Prop :=
  Function.Injective (fun k => (D k).history) ∧
    ∀ k, (D k).history.length ≤ n ∧ (D k).history ≠ [] ∧ orderedHistory pick S (D k).history

def familyModel (D : K → Channel S a) (θ : Parameters D) :
    Model (Fin (D θ.1).r → Bool) (X → A) where
  transition := fun b c => cubeTransition θ.2.2.val b c
  emission := fun b => ((D θ.1).emission θ.2.1 b).mass
  transition_nonneg := by
    intro b c
    apply Finset.prod_nonneg
    intro i _
    unfold bitTransition
    split
    · exact sub_nonneg.mpr (θ.2.2.property i).2
    · exact (θ.2.2.property i).1
  transition_sum := by
    intro b
    have h (i : Fin (D θ.1).r) : ∑ c, bitTransition (θ.2.2.val i) (b i) c = 1 := by
      cases b i <;> simp [bitTransition]
    unfold cubeTransition
    rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i c => bitTransition (θ.2.2.val i) (b i) c)]
    simp only [h, Finset.prod_const_one]
  transition_symm := by
    ext b c
    change cubeTransition θ.2.2.val c b = cubeTransition θ.2.2.val b c
    simp [cubeTransition, bitTransition, eq_comm]
  emission_nonneg := fun b => ((D θ.1).emission θ.2.1 b).nonneg
  emission_sum := fun b => ((D θ.1).emission θ.2.1 b).total

end IndependentSwitching
