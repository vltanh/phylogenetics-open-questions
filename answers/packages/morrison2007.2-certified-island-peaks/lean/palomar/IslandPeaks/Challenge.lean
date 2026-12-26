import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace IslandPeaksChallenge

noncomputable section

def island {V : Type*} (G : SimpleGraph V) (water : ℝ)
    (score : V → ℝ) (s : V) : Set V :=
  {v | ∃ path : List V, path.head? = some s ∧ path.getLast? = some v ∧
    List.IsChain G.Adj path ∧ ∀ x ∈ path, water ≤ score x}

noncomputable def peak {V : Type*} (G : SimpleGraph V) (water : ℝ)
    (score : V → ℝ) (s : V) : ℝ :=
  sSup (score '' island G water score s)

def admitted {V : Type*} (lo hi f : V → ℝ) : Prop :=
  ∀ x, lo x ≤ f x ∧ f x ≤ hi x

noncomputable def ratioBound {V : Type*} (G : SimpleGraph V) (water : ℝ)
    (lo hi : V → ℝ) (s p : V) : ℝ :=
  sSup (insert 1 ((fun x => hi x / lo p) '' (island G water hi s \ {p})))

def inBox {E : Type*} (a b x : E → ℝ) : Prop :=
  ∀ e, a e ≤ x e ∧ x e ≤ b e

def transition {S : Type*} [DecidableEq S] (pi : S → ℝ) (x : ℝ) (i j : S) : ℝ :=
  (if i = j then x else 0) + (1 - x) * pi j

def envelope {S : Type*} [DecidableEq S] (pi : S → ℝ)
    (a b : ℝ) (i j : S) : ℝ :=
  if i = j then transition pi b i j else transition pi a i j

def rho (m a b : ℝ) : ℝ :=
  1 + (1 - m) * (b - a)

def pilot (m a b : ℝ) : ℝ :=
  (a + (1 - m) * (b - a)) / rho m a b

noncomputable def siteLikelihood {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype S] [DecidableEq S] (pi : S → ℝ) (root : V) (src dst : E → V)
    (obs : V → Option S) (M : E → S → S → ℝ) : ℝ :=
  ∑ σ : V → S, pi (σ root) * (∏ e, M e (σ (src e)) (σ (dst e))) *
    ∏ v, if obs v = none ∨ obs v = some (σ v) then 1 else 0

noncomputable def alignmentLikelihood {V E S I : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype S] [DecidableEq S] [Fintype I] (pi : S → ℝ) (root : V)
    (src dst : E → V) (obs : I → V → Option S) (weights : I → ℕ)
    (M : E → S → S → ℝ) : ℝ :=
  ∏ i, siteLikelihood pi root src dst (obs i) M ^ weights i

def corner {E : Type*} (bits : E → Bool) (e : E) : ℝ :=
  if bits e then 0 else 1

/-- An oriented tree rooted at an existing vertex of an unrooted binary tree. -/
inductive ObsTree (S : Type*) where
  | terminal (obs : Option S)
  | unary (obs : Option S) (child : ObsTree S)
  | fork (obs : Option S) (left right : ObsTree S)
  | tripod (obs : Option S) (first second third : ObsTree S)

def closeWeight {S : Type*} (pi : S → ℝ) : Option S → ℝ
  | none => 1
  | some j => pi j

def compatible {S : Type*} (a b : Option S) : Prop :=
  a = none ∨ b = none ∨ a = b

def joinStatus {S : Type*} (a b : Option S) : Option S :=
  match a with
  | none => b
  | some i => some i

/-- Enumerated open-component status and the weight of all closed components. -/
def mergeChoices {S : Type*} (pi : S → ℝ)
    (A B : Set (Option S × ℝ)) : Set (Option S × ℝ) :=
  {r | ∃ a ∈ A, ∃ b ∈ B,
    r = (a.1, a.2 * b.2 * closeWeight pi b.1) ∨
      (compatible a.1 b.1 ∧ r = (joinStatus a.1 b.1, a.2 * b.2))}

def deletionChoices {S : Type*} (pi : S → ℝ) : ObsTree S → Set (Option S × ℝ)
  | .terminal obs => {(obs, 1)}
  | .unary obs child => mergeChoices pi {(obs, 1)} (deletionChoices pi child)
  | .fork obs left right =>
      mergeChoices pi (mergeChoices pi {(obs, 1)} (deletionChoices pi left))
        (deletionChoices pi right)
  | .tripod obs first second third =>
      mergeChoices pi (mergeChoices pi (mergeChoices pi {(obs, 1)}
        (deletionChoices pi first)) (deletionChoices pi second)) (deletionChoices pi third)

noncomputable def bestStatus {S : Type*} (choices : Set (Option S × ℝ))
    (s : Option S) : ℝ :=
  sSup (insert 0 {x | (s, x) ∈ choices})

noncomputable def combine {S : Type*} (pi : S → ℝ) (A B : Option S → ℝ)
    (s : Option S) : ℝ :=
  sSup (insert 0 {x | ∃ a b : Option S,
    (s = a ∧ x = A a * B b * closeWeight pi b) ∨
      (s = joinStatus a b ∧ compatible a b ∧ x = A a * B b)})

noncomputable def startStatus {S : Type*} [DecidableEq S] (obs s : Option S) : ℝ :=
  if obs = s then 1 else 0

noncomputable def openDP {S : Type*} [DecidableEq S] (pi : S → ℝ)
    (T : ObsTree S) : Option S → ℝ :=
  match T with
  | .terminal obs => startStatus obs
  | .unary obs child => combine pi (startStatus obs) (openDP pi child)
  | .fork obs left right =>
      combine pi (combine pi (startStatus obs) (openDP pi left)) (openDP pi right)
  | .tripod obs first second third =>
      combine pi (combine pi (combine pi (startStatus obs) (openDP pi first))
        (openDP pi second)) (openDP pi third)

end


noncomputable section

/-- Theorem 1, sharp component and peak bounds. -/
theorem peakBounds {V : Type*} [Fintype V] (G : SimpleGraph V) (s : V)
    (water : ℝ) (lo hi f : V → ℝ) (hs : water ≤ lo s)
    (h : admitted lo hi f) :
    island G water lo s ⊆ island G water f s ∧
    island G water f s ⊆ island G water hi s ∧
    peak G water lo s ≤ peak G water f s ∧ peak G water f s ≤ peak G water hi s := by
  sorry

/-- Theorem 1, the same interval completion attains the ratio bound. -/
theorem peakRatio {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s p : V) (water : ℝ) (lo hi : V → ℝ)
    (hw : 0 < water) (hlo : ∀ x, 0 ≤ lo x ∧ lo x ≤ hi x)
    (hp : p ∈ island G water lo s) :
    (∀ f : V → ℝ, admitted lo hi f →
      peak G water f s / f p ≤ ratioBound G water lo hi s p) ∧
    (let f := fun x => if x = p then lo p else hi x
     admitted lo hi f ∧ peak G water f s / f p = ratioBound G water lo hi s p) := by
  sorry

/-- Theorem 2, the envelope and smallest scalar domination of a common pilot. -/
theorem edgeEnvelope {S : Type*} [Fintype S] [DecidableEq S]
    (pi : S → ℝ) (a b m : ℝ)
    (hpi : ∀ i, 0 < pi i) (hsum : ∑ i, pi i = 1)
    (hm : (∀ i, m ≤ pi i) ∧ ∃ i, pi i = m)
    (hab : 0 ≤ a ∧ a ≤ b ∧ b ≤ 1) :
    a ≤ pilot m a b ∧ pilot m a b ≤ b ∧
    (∀ x ∈ Set.Icc a b, ∀ i j, transition pi x i j ≤ envelope pi a b i j) ∧
    (∀ i j, envelope pi a b i j ≤ rho m a b * transition pi (pilot m a b) i j) ∧
    (∀ z ∈ Set.Icc a b, ∀ c : ℝ,
      (∀ i j, envelope pi a b i j ≤ c * transition pi z i j) → rho m a b ≤ c) := by
  sorry

/-- Theorem 2, substitute nonnegative envelopes into the likelihood recurrence. -/
theorem boxLikelihood {V E S I : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype S] [DecidableEq S] [Fintype I]
    (pi : S → ℝ) (root : V) (src dst : E → V) (obs : I → V → Option S)
    (weights : I → ℕ) (a b x : E → ℝ) (m : ℝ)
    (hpi : ∀ i, 0 < pi i) (hsum : ∑ i, pi i = 1)
    (hm : (∀ i, m ≤ pi i) ∧ ∃ i, pi i = m)
    (hab : ∀ e, 0 ≤ a e ∧ a e ≤ b e ∧ b e ≤ 1)
    (hx : inBox a b x) :
    let L := alignmentLikelihood pi root src dst obs weights
    let U := L (fun e => envelope pi (a e) (b e))
    let low := L (fun e => transition pi (pilot m (a e) (b e)))
    L (fun e => transition pi (x e)) ≤ U ∧
      U ≤ low * (∏ e, rho m (a e) (b e)) ^ (∑ i, weights i) := by
  sorry

/-- Theorem 3, exact single-site branch-profile maximum occurs at a reset corner. -/
theorem singleSiteCorner {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype S] [DecidableEq S]
    (pi : S → ℝ) (root : V) (src dst : E → V) (obs : V → Option S)
    (hpi : ∀ i, 0 < pi i) (hsum : ∑ i, pi i = 1) :
    let L := fun x => siteLikelihood pi root src dst obs (fun e => transition pi (x e))
    ∃ bits : E → Bool, ∀ x, inBox (fun _ => 0) (fun _ => 1) x →
      L x ≤ L (corner bits) := by
  sorry

/-- Theorem 3, the dynamic program computes the exact closed weight at each status. -/
theorem openComponentDP {S : Type*} [Fintype S] [DecidableEq S]
    (pi : S → ℝ) (hpi : ∀ i, 0 < pi i) (T : ObsTree S) (state : Option S) :
    openDP pi T state = bestStatus (deletionChoices pi T) state := by
  sorry

end

end IslandPeaksChallenge
