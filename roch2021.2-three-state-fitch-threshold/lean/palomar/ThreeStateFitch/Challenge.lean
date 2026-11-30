import Mathlib

/-! Definitions shared verbatim with the independent Palomar challenge.
The seven values below are the actual nonempty subsets of a three-state alphabet.
`treeLaw` sums the independent edge channels and the literal Fitch merges.
No probabilistic conclusion is included as a field of a structure. -/
namespace ThreeStateFitch

open scoped BigOperators
noncomputable section

inductive StateSet
  | s0 | s1 | s2 | s01 | s02 | s12 | s012
  deriving DecidableEq, Fintype

def elements : StateSet → Finset (Fin 3)
  | .s0 => {0}
  | .s1 => {1}
  | .s2 => {2}
  | .s01 => {0, 1}
  | .s02 => {0, 2}
  | .s12 => {1, 2}
  | .s012 => {0, 1, 2}

def fitch : StateSet → StateSet → StateSet
  | .s0, .s0 => .s0
  | .s0, .s1 => .s01
  | .s0, .s2 => .s02
  | .s0, .s01 => .s0
  | .s0, .s02 => .s0
  | .s0, .s12 => .s012
  | .s0, .s012 => .s0
  | .s1, .s0 => .s01
  | .s1, .s1 => .s1
  | .s1, .s2 => .s12
  | .s1, .s01 => .s1
  | .s1, .s02 => .s012
  | .s1, .s12 => .s1
  | .s1, .s012 => .s1
  | .s2, .s0 => .s02
  | .s2, .s1 => .s12
  | .s2, .s2 => .s2
  | .s2, .s01 => .s012
  | .s2, .s02 => .s2
  | .s2, .s12 => .s2
  | .s2, .s012 => .s2
  | .s01, .s0 => .s0
  | .s01, .s1 => .s1
  | .s01, .s2 => .s012
  | .s01, .s01 => .s01
  | .s01, .s02 => .s0
  | .s01, .s12 => .s1
  | .s01, .s012 => .s01
  | .s02, .s0 => .s0
  | .s02, .s1 => .s012
  | .s02, .s2 => .s2
  | .s02, .s01 => .s0
  | .s02, .s02 => .s02
  | .s02, .s12 => .s2
  | .s02, .s012 => .s02
  | .s12, .s0 => .s012
  | .s12, .s1 => .s1
  | .s12, .s2 => .s2
  | .s12, .s01 => .s1
  | .s12, .s02 => .s2
  | .s12, .s12 => .s12
  | .s12, .s012 => .s12
  | .s012, .s0 => .s0
  | .s012, .s1 => .s1
  | .s012, .s2 => .s2
  | .s012, .s01 => .s01
  | .s012, .s02 => .s02
  | .s012, .s12 => .s12
  | .s012, .s012 => .s012

abbrev Law := Fin 3 → StateSet → ℝ

def channel (θ : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then (1 + 2 * θ) / 3 else (1 - θ) / 3

def transport (θ : ℝ) (p : Law) (i : Fin 3) (a : StateSet) : ℝ :=
  ∑ j, channel θ i j * p j a

def mergeLaw (θ : ℝ) (p : Law) (i : Fin 3) (a : StateSet) : ℝ :=
  ∑ b, ∑ c, if fitch b c = a then transport θ p i b * transport θ p i c else 0

def leafLaw (i : Fin 3) (a : StateSet) : ℝ :=
  if elements a = {i} then 1 else 0

def treeLaw (θ : ℝ) : ℕ → Law
  | 0 => leafLaw
  | n + 1 => mergeLaw θ (treeLaw θ n)

def probabilityLaw (p : Law) : Prop :=
  (∀ i a, 0 ≤ p i a) ∧ ∀ i, ∑ a, p i a = 1

def accuracy (p : Law) : ℝ :=
  ∑ a, if (0 : Fin 3) ∈ elements a then p 0 a / (elements a).card else 0

abbrev Message := Fin 5 → ℝ

def x (m : Message) : ℝ := m 0
def y (m : Message) : ℝ := m 1
def z (m : Message) : ℝ := m 2
def d (m : Message) : ℝ := m 3
def e (m : Message) : ℝ := m 4

def symmetricLaw (m : Message) (i : Fin 3) (a : StateSet) : ℝ :=
  if (elements a).card = 1 then
    if i ∈ elements a then x m + 2 * d m / 3 else x m - d m / 3
  else if (elements a).card = 2 then
    if i ∈ elements a then y m + e m / 3 else y m - 2 * e m / 3
  else z m

def next (θ : ℝ) (m : Message) : Message := ![
  (x m)^2 + 4*x m*y m + 2*x m*z m + 2*(y m)^2 +
    2*θ^2*((d m)^2 + 2*d m*e m - (e m)^2)/9,
  2*(x m)^2 + (y m)^2 + 2*y m*z m + 2*θ^2*((e m)^2-(d m)^2)/9,
  6*x m*y m + (z m)^2 - 4*θ^2*d m*e m/3,
  2*θ*((x m+2*y m+z m)*d m + (x m+y m)*e m) +
    θ^2*((d m)^2+2*d m*e m+2*(e m)^2)/3,
  2*θ*(x m*d m+(y m+z m)*e m) - θ^2*(2*(d m)^2+(e m)^2)/3]

def initial : Message := ![1/3, 0, 0, 1, 0]

def trajectory (θ : ℝ) : ℕ → Message
  | 0 => initial
  | n+1 => next θ (trajectory θ n)

def physical (m : Message) : Prop :=
  0 ≤ x m + 2*d m/3 ∧ 0 ≤ x m-d m/3 ∧
  0 ≤ y m+e m/3 ∧ 0 ≤ y m-2*e m/3 ∧
  0 ≤ z m ∧ 3*x m+3*y m+z m=1

def good (m : Message) : Prop :=
  physical m ∧ 0 ≤ e m ∧ e m ≤ d m ∧ y m ≤ 2*x m ∧ 1/4 ≤ x m+y m

def blind (m : Message) : Message := ![x m, y m, z m, 0, 0]

def ratio (m : Message) : ℝ := y m / x m

def total (m : Message) : ℝ := x m + y m

def cubic (r : ℝ) : ℝ := 2*r^3+3*r^2+r-2

def denominator (r : ℝ) : ℝ := 5+2*r-2*r^2

def equilibrium (r : ℝ) : Message :=
  ![1 / denominator r, r / denominator r,
    (2-r-2*r^2) / denominator r, 0, 0]

def equilibriumData (r w : ℝ) : Prop :=
  29/50 ≤ r ∧ r ≤ 7/12 ∧ cubic r=0 ∧
  1/2 ≤ w ∧ w ≤ 1 ∧ w^2+(1+r)*w-(1+r)=0

def multiplier (r w : ℝ) : ℝ :=
  2*(x (equilibrium r)+2*y (equilibrium r)+z (equilibrium r)+x (equilibrium r)*w)

def signal (w : ℝ) (m : Message) : ℝ := d m+w*e m

def baseDistance (r : ℝ) (m : Message) : ℝ :=
  max (|x m-x (equilibrium r)|)
    (max (|y m-y (equilibrium r)|) (|z m-z (equilibrium r)|))


def iterate (θ : ℝ) : ℕ → Message → Message
  | 0, m => m
  | n+1, m => next θ (iterate θ n m)

def close (ε : ℝ) (m n : Message) : Prop := ∀ i, |m i-n i| ≤ ε

end
end ThreeStateFitch

namespace ThreeStateFitchChallenge
open ThreeStateFitch
noncomputable section

/-- Proposition 2: literal set operation. Intentional standalone challenge placeholder. -/
theorem fitch_is_literal (a b : StateSet) :
    elements (fitch a b) =
      if (elements a ∩ elements b).Nonempty then elements a ∩ elements b
      else elements a ∪ elements b := by
  sorry

/-- Proposition 2: exact finite-law recurrence. Intentional standalone challenge placeholder. -/
theorem merge_reduction (θ : ℝ) (m : Message) :
    mergeLaw θ (symmetricLaw m) = symmetricLaw (next θ m) := by
  sorry

/-- Proposition 2: complete exact-leaf experiment. Intentional standalone challenge placeholder. -/
theorem treeLaw_eq (θ : ℝ) (n : ℕ) :
    treeLaw θ n = symmetricLaw (trajectory θ n) := by
  sorry

/-- Proposition 2: uniform-tie accuracy. Intentional standalone challenge placeholder. -/
theorem accuracy_formula {m : Message} (hn : 3*x m+3*y m+z m=1) :
    accuracy (symmetricLaw m) = 1/3+(2*d m+e m)/3 := by
  sorry

/-- Lemma 3: exact-leaf initial region. Intentional standalone challenge placeholder. -/
theorem initial_good : good initial := by
  sorry

/-- Lemma 3: invariant region. Intentional standalone challenge placeholder. -/
theorem good_next {θ : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hm : good m) : good (next θ m) := by
  sorry

/-- Lemma 3: all complete-tree depths. Intentional standalone challenge placeholder. -/
theorem trajectory_good {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (n : ℕ) :
    good (trajectory θ n) := by
  sorry

/-- Lemma 3: global signal lower bound. Intentional standalone challenge placeholder. -/
theorem signal_next_lower {θ w : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1) (hm : good m) :
    θ/12*signal w m ≤ signal w (next θ m) := by
  sorry

/-- Definition of constants and Proposition 4. Intentional standalone challenge placeholder. -/
theorem equilibriumData_exists : ∃ r w, equilibriumData r w := by
  sorry

/-- Proposition 4: algebraic blind equilibrium. Intentional standalone challenge placeholder. -/
theorem equilibrium_fixed {r : ℝ} (hr : 29/50 ≤ r) (hr' : r ≤ 7/12)
    (hroot : cubic r=0) (θ : ℝ) : next θ (equilibrium r)=equilibrium r := by
  sorry

/-- Proposition 4: positive weighted multiplier. Intentional standalone challenge placeholder. -/
theorem perron_identities {r w : ℝ} (h : equilibriumData r w) :
    let s := equilibrium r
    let k := multiplier r w
    2*(x s+2*y s+z s)+w*(2*x s)=k ∧
    2*(x s+y s)+w*(2*(y s+z s))=k*w ∧ 1<k ∧ k≤2 := by
  sorry

/-- Lemma 5: neutral entry after one step. Intentional standalone challenge placeholder. -/
theorem neutral_entry {θ : ℝ} {m : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hm : good m)
    (hd : d m=0) (he : e m=0) : 1/3 ≤ ratio (next θ m) := by
  sorry

/-- Lemma 5: uniform blind attraction. Intentional standalone challenge placeholder. -/
theorem blind_uniform_bound {r θ : ℝ}
    (hr : 29/50 ≤ r) (hr' : r ≤ 7/12) (hroot : cubic r=0)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) {m : Message} (hm : good m) (n : ℕ) :
    baseDistance r (iterate θ (n+1) (blind m)) ≤ 200*(99/100:ℝ)^n := by
  sorry

/-- Lemma 6: one-step Lipschitz bound. Intentional standalone challenge placeholder. -/
theorem next_close {θ ε : ℝ} {m n : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hε : 0 ≤ ε)
    (hm : good m) (hn : good n) (hclose : close ε m n) :
    close (32*ε) (next θ m) (next θ n) := by
  sorry

/-- Lemma 6: finite-step perturbation bound. Intentional standalone challenge placeholder. -/
theorem iterate_close {θ ε : ℝ} {m n : Message}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hε : 0 ≤ ε)
    (hm : good m) (hn : good n) (hclose : close ε m n) (k : ℕ) :
    close ((32:ℝ)^k*ε) (iterate θ k m) (iterate θ k n) := by
  sorry

/-- Lemma 6: initial shadow error. Intentional standalone challenge placeholder. -/
theorem blind_close {w : ℝ} {m : Message} (hw : 0 ≤ w) (hm : good m) :
    close (signal w m) m (blind m) := by
  sorry

/-- Lemma 7: local signal growth. Intentional standalone challenge placeholder. -/
theorem local_signal_growth {r w θ ε : ℝ} {m : Message}
    (hs : equilibriumData r w) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hε : 0 ≤ ε) (hm : good m) (hbase : baseDistance r m ≤ ε)
    (hsmall : signal w m ≤ ε) :
    (θ*multiplier r w-20*ε)*signal w m ≤ signal w (next θ m) := by
  sorry

/-- Lemma 7: local barrier. Intentional standalone challenge placeholder. -/
theorem local_signal_nondecrease {r w θ ε : ℝ} {m : Message}
    (hs : equilibriumData r w) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hε : 0 ≤ ε) (hm : good m) (hbase : baseDistance r m ≤ ε)
    (hsmall : signal w m ≤ ε) (hgap : 100*ε ≤ θ*multiplier r w-1) :
    signal w m ≤ signal w (next θ m) := by
  sorry

/-- Lemma 8: scalar persistence. Intentional standalone challenge placeholder. -/
theorem scalar_persistence_explicit (L : ℕ → ℝ) (K : ℕ) (m δ : ℝ)
    (hm : 0 < m) (hm1 : m ≤ 1) (hδ : 0 < δ) (hzero : 0 < L 0)
    (hstep : ∀ n, m * L n ≤ L (n + 1))
    (hsmall : ∀ n, K ≤ n → L n ≤ δ → L n ≤ L (n + 1)) :
    0 < min (m ^ K * L 0) (m * δ) ∧
      ∀ n, min (m ^ K * L 0) (m * δ) ≤ L n := by
  sorry

/-- Theorem 1 proof: uniform signal. Intentional standalone challenge placeholder. -/
theorem uniform_signal {r w θ : ℝ} (hs : equilibriumData r w)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hcritical : 1 < θ*multiplier r w) :
    ∃ c > 0, ∀ n, c ≤ signal w (trajectory θ n) := by
  sorry

/-- Theorem 1: actual exact-leaf reconstruction. Intentional standalone challenge placeholder. -/
theorem three_state_reconstruction {r w θ : ℝ} (hs : equilibriumData r w)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hcritical : 1 < θ*multiplier r w) :
    ∃ η > 0, ∀ n, 1/3+η ≤ accuracy (treeLaw θ n) := by
  sorry

end
end ThreeStateFitchChallenge
