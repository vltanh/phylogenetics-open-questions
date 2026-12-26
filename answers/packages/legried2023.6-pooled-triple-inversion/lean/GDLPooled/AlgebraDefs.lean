module

public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section

namespace GDLPooled

def tripleDenom (_M1 M2 M3 τ : ℝ) : ℝ := M3 + τ * M2

def tripleDiscord (M1 M2 M3 τ : ℝ) : ℝ :=
  (M3 - M1) / (3 * tripleDenom M1 M2 M3 τ)

def tripleSignal (M1 M2 M3 τ : ℝ) : ℝ :=
  (M1 + τ * M2) / tripleDenom M1 M2 M3 τ

def tripleConcord (M1 M2 M3 τ : ℝ) : ℝ :=
  1 - 2 * tripleDiscord M1 M2 M3 τ

def recoverDispersion (M1 M2 M3 δ : ℝ) : ℝ :=
  (δ * M3 - M1) / (M2 * (1 - δ))

end GDLPooled
