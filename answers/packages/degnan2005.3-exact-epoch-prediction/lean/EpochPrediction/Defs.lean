import Mathlib

open scoped BigOperators
namespace EpochPrediction

/-- An epoch's restricted joint generator. The total rate includes killed events. -/
structure Coalescence (F : Type*) [Fintype F] where
  lineages : F → ℕ
  bound : ℕ
  bounded : ∀ f, lineages f ≤ bound
  total : F → ℝ
  total_nonneg : ∀ f, 0 ≤ total f
  allowed : F → F → ℝ
  allowed_nonneg : ∀ f h, 0 ≤ allowed f h
  rate_bound : ∀ f, ∑ h, allowed f h ≤ total f
  decreases : ∀ f h, 0 < allowed f h → lineages h < lineages f

structure Epoch (F : Type*) [Fintype F] extends Coalescence F where
  cutoff : ℝ
  cutoff_pos : 0 < cutoff

variable {F : Type*} [Fintype F]

noncomputable def Epoch.stop (e : Epoch F) (f : F) : ℝ :=
  e.cutoff / (e.cutoff + e.total f)

noncomputable def Epoch.jump (e : Epoch F) (f h : F) : ℝ :=
  e.allowed f h / (e.cutoff + e.total f)

noncomputable def Epoch.kill (e : Epoch F) (f : F) : ℝ :=
  (e.total f - ∑ h, e.allowed f h) / (e.cutoff + e.total f)

noncomputable def point [DecidableEq F] (f : F) (h : F) : ℝ :=
  if f = h then 1 else 0

/-- Live mass after exactly k accepted coalescences and before the next event. -/
noncomputable def wave (jump : F → F → ℝ) (input : F → ℝ) : ℕ → F → ℝ
  | 0 => input
  | k + 1 => fun h => ∑ f, wave jump input k f * jump f h

noncomputable def Epoch.output (e : Epoch F) (input : F → ℝ) (h : F) : ℝ :=
  ∑ k ∈ Finset.range (e.bound + 1), wave e.jump input k h * e.stop h

noncomputable def Epoch.lost (e : Epoch F) (input : F → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (e.bound + 1), ∑ h, wave e.jump input k h * e.kill h

noncomputable def Epoch.kernel [DecidableEq F] (e : Epoch F) (f h : F) : ℝ :=
  e.output (point f) h

/-- Above the species root there is no cutoff. Division at completed states is 0. -/
noncomputable def Coalescence.rootJump (r : Coalescence F) (f h : F) : ℝ :=
  r.allowed f h / r.total f

noncomputable def Coalescence.rootKernel [DecidableEq F]
    (r : Coalescence F) (complete : F → Bool) (f : F) : ℝ :=
  ∑ k ∈ Finset.range (r.bound + 1),
    ∑ h, if complete h then wave r.rootJump (point f) k h else 0

/-- Forest coordinates themselves persist when species populations merge.
    The next epoch supplies rates for the updated population assignments. -/
noncomputable def predict [DecidableEq F] (epochs : List (Epoch F))
    (r : Coalescence F) (complete : F → Bool) (f : F) : ℝ :=
  match epochs with
  | [] => r.rootKernel complete f
  | e :: rest =>
      ∑ h, e.kernel f h * predict rest r complete h

structure Law (A : Type*) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : (∑ a, mass a) = 1

variable {S T : Type*} [Fintype S] [Fintype T]

noncomputable def expectation (prior : Law S) (x : S → ℝ) : ℝ :=
  ∑ s, prior.mass s * x s

noncomputable def predMarginal (prior : Law S) (p : S → Law T) (g : T) : ℝ :=
  expectation prior (fun s => (p s).mass g)

noncomputable def predShared (prior : Law S) (p : S → Law T) (g h : T) : ℝ :=
  expectation prior (fun s => (p s).mass g * (p s).mass h)

noncomputable def predIndependent (prior : Law S) (p : S → Law T) (g h : T) : ℝ :=
  predMarginal prior p g * predMarginal prior p h

noncomputable def sharedMismatch (prior : Law S) (p : S → Law T) : ℝ :=
  1 - ∑ g, predShared prior p g g

noncomputable def independentMismatch (prior : Law S) (p : S → Law T) : ℝ :=
  1 - ∑ g, predIndependent prior p g g

noncomputable def variance (prior : Law S) (x : S → ℝ) : ℝ :=
  expectation prior (fun s => (x s - expectation prior x)^2)

noncomputable def posterior (prior : Law S) (likelihood : S → ℝ) (s : S) : ℝ :=
  prior.mass s * likelihood s / expectation prior likelihood

abbrev Mark := Fin 3

/-- A mark index represents one, two, or three ancestors of the chosen taxa. -/
def numMarked (z : Mark) : ℕ := z.val + 1

noncomputable def markMerge (k : ℕ) (z : Mark) : ℝ :=
  (Nat.choose (numMarked z) 2 : ℝ) / (Nat.choose k 2 : ℝ)

noncomputable def markJump (k : ℕ) (z y : Mark) : ℝ :=
  (if numMarked y + 1 = numMarked z then markMerge k z else 0) +
    (if z = y then 1 - markMerge k z else 0)

noncomputable def epochFactor (a : ℕ) (cutoff pairRate : ℝ) (z : Mark) : ℝ :=
  if numMarked z = 2 then cutoff / (cutoff + a * pairRate) else 1

structure RankedEpoch where
  populations : ℕ
  cutoff : ℝ
  pairRate : ℝ

noncomputable def tripletMoment (a : ℕ) (epochs : List RankedEpoch) (z : Mark) : ℝ :=
  match epochs with
  | [] => 1
  | e :: rest =>
    epochFactor a e.cutoff e.pairRate z *
      ∑ y, markJump e.populations z y * tripletMoment a rest y

/-- Mass of each topology given the species triplet's index and q = exp(-T). -/
noncomputable def tripletMass (preferred : Fin 3) (q : ℝ) (g : Fin 3) : ℝ :=
  if g = preferred then 1 - 2 * q / 3 else q / 3

end EpochPrediction
