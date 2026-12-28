module

public import DistanceMoments.Defs

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X H A I : Type}

def PositiveMass [Fintype A] (P : A → ℝ) := (∀ a, 0 < P a) ∧ ∑ a, P a = 1

def clean [Fintype H] [DecidableEq A] (record : Metric X → A) (p : H → ℝ)
    (Z : Switch H → Metric X) (a : A) :=
  expect p (fun s => if record (Z s) = a then 1 else 0)

def reports [Fintype H] [DecidableEq A] (η : ℝ) (base : A → ℝ)
    (record : Metric X → A) (p : H → ℝ) (Z : Switch H → Metric X) (a : A) :=
  (1 - η) * clean record p Z a + η * base a

def loss [Fintype A] [DecidableEq A] (Q : A → ℝ) (a : A) :=
  ∑ b, (Q b - if a = b then 1 else 0)^2

def risk [Fintype A] [DecidableEq A] (P Q : A → ℝ) := ∑ a, P a * loss Q a

def likelihood {n : ℕ} (P : A → ℝ) (data : Fin n → A) := ∏ i, P (data i)

def evidence [Fintype I] {n : ℕ} (π : I → ℝ) (P : I → A → ℝ) (data : Fin n → A) :=
  ∑ i, π i * likelihood (P i) data

def posterior [Fintype I] {n : ℕ} (π : I → ℝ) (P : I → A → ℝ)
    (data : Fin n → A) (i : I) :=
  π i * likelihood (P i) data / evidence π P data

def affinity [Fintype A] (P Q : A → ℝ) := ∑ a, Real.sqrt (P a) * Real.sqrt (Q a)

end
end DistanceMoments
