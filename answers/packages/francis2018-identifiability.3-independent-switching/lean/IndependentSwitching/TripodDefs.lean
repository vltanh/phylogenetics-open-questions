module

public import IndependentSwitching.PersistentDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

structure Triple {X : Type*} (S : Set X) where
  x : X
  y : X
  z : X
  hx : x ∈ S
  hy : y ∈ S
  hz : z ∈ S
  hxy : x ≠ y
  hxz : x ≠ z
  hyz : y ≠ z

namespace Triple

variable {X : Type*} {S : Set X}

def xy (T : Triple S) : ActivePair S := ⟨(T.x,T.y),T.hx,T.hy,T.hxy⟩
def yz (T : Triple S) : ActivePair S := ⟨(T.y,T.z),T.hy,T.hz,T.hyz⟩
def xz (T : Triple S) : ActivePair S := ⟨(T.x,T.z),T.hx,T.hz,T.hxz⟩

end Triple

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {S : Set X} {a : A} {K : Type*}

def centered (a t : A) : ℝ := Fintype.card A * indicator t a - 1

def tripodScore (a : A) (T : Triple S) (row : (X → A) → ℝ) : ℝ :=
  ((Fintype.card A - 1 : ℝ) * (Fintype.card A - 2 : ℝ))⁻¹ *
    ∑ s, row s * (centered a (s T.x) * centered a (s T.y) * centered a (s T.z))

def armTest (μ : Mutation A) (n : ℕ) (g : A → ℝ) (c : A) : ℝ :=
  ∑ t, pathChannel μ.val c t n * g t

/-- The three leaves arise by independent path channels from a uniform median. -/
def tripodLaw (C : Channel S a) (μ : Mutation A) : Prop :=
  ∀ (b : Fin C.r → Bool) (T : Triple S), ∃ l m n : ℕ,
    distance C b T.xy = l+m ∧ distance C b T.yz = m+n ∧ distance C b T.xz = l+n ∧
    ∀ f g h : A → ℝ,
      ∑ s, (C.emission μ b).mass s * (f (s T.x) * g (s T.y) * h (s T.z)) =
        uniformMean (fun c => armTest μ l f c * armTest μ m g c * armTest μ n h c)

/-- Fixing earlier coordinates locates leaves on opposite sides of each parental path. -/
def oppositePaths (C : Channel S a) : Prop :=
  ∀ (i : Fin C.r) (b : Fin C.r → Bool), ∃ (T : Triple S) (l m n d : ℕ), 0 < d ∧
    ∀ t : Fin C.r → Bool, (∀ j, j < i → t j = b j) →
      distance C t T.xy = (if t i then l+d else l) ∧
      distance C t T.yz = (if t i then m else m+d) ∧
      distance C t T.xz = n

end IndependentSwitching
