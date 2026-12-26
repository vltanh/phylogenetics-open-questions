import Mathlib

namespace GeneWeights
open scoped BigOperators
noncomputable section

/-- The three resolutions ab|cd, ac|bd, ad|bc of an unrooted quartet. -/
abbrev Topology := Fin 3

/-- u=1-exp(-d), the quartet MSC signal at the branch. -/
def mscProb (u : ℝ) (t g : Topology) : ℝ :=
  (1-u)/3 + if g=t then u else 0

/-- A symmetric gene-topology error channel: reliability r, otherwise uniform. -/
def errorProb (r : ℝ) (g j : Topology) : ℝ :=
  (1-r)/3 + if j=g then r else 0

def observedProb (r u : ℝ) (t j : Topology) : ℝ :=
  ∑ g : Topology, mscProb u t g * errorProb r g j

def factor (r u : ℝ) (t j : Topology) : ℝ :=
  if j=t then 1+2*u*r else 1-u*r

/-- Exact model weight; not asserted to be a new likelihood formula. -/
def logWeight (r u : ℝ) : ℝ :=
  Real.log (1+2*u*r) - Real.log (1-u*r)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A locus class may occur any finite number of times with each observed call. -/
abbrev Panel (ι : Type*) := ι → Topology → ℕ

def Qualities (r : ι → ℝ) : Prop := ∀ i, 0 ≤ r i ∧ r i ≤ 1

def likelihood (r : ι → ℝ) (u : ℝ) (n : Panel ι) (t : Topology) : ℝ :=
  ∏ i, ∏ j : Topology, observedProb (r i) u t j ^ n i j

def evidence (r : ι → ℝ) (u : ℝ) (n : Panel ι) (t : Topology) : ℝ :=
  ∏ i, ∏ j : Topology, factor (r i) u t j ^ n i j

def normalizer (n : Panel ι) : ℝ :=
  ∏ i, ∏ j : Topology, (3 : ℝ) ^ n i j

def score (w : ι → ℝ) (n : Panel ι) (t : Topology) : ℝ :=
  ∑ i, w i * n i t

/-- Finite expectation of the weighted count for s, given true topology t and
m_i independent loci of each class. Linearity uses only these one-locus marginals. -/
def expectedScore (w r : ι → ℝ) (u : ℝ) (m : ι → ℕ) (t s : Topology) : ℝ :=
  ∑ i, (m i : ℝ) * ∑ j : Topology,
    observedProb (r i) u t j * (if j=s then w i else 0)

def baseline (r : ι → ℝ) (u : ℝ) (n : Panel ι) : ℝ :=
  ∑ i, ∑ j : Topology, (n i j : ℝ) * Real.log (1-u*r i)

def Winner (v : Topology → ℝ) (t : Topology) : Prop := ∀ j, v j ≤ v t

/-- Equality of maximizing sets, including ties, for every ILS level and every
finite repeated-class panel. This is NOT a claim about one fixed finite panel. -/
def Portable (w r : ι → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u < 1 → ∀ n : Panel ι, ∀ t : Topology,
    Winner (score w n) t ↔ Winner (likelihood r u n) t

/-- The same portability requirement restricted to a nonempty open signal interval. -/
def PortableOn (w r : ι → ℝ) (lo hi : ℝ) : Prop :=
  ∀ u : ℝ, lo < u → u < hi → ∀ n : Panel ι, ∀ t : Topology,
    Winner (score w n) t ↔ Winner (likelihood r u n) t

/-- Exactly the class characterized by the main theorem, including uninformative loci. -/
def UniformInformative (w r : ι → ℝ) : Prop :=
  (∀ i, r i = 0 ↔ w i = 0) ∧
  (∀ i j, 0 < r i → 0 < r j → r i = r j ∧ w i = w j)

def pairPanel (i j : ι) (m n : ℕ) : Panel ι :=
  fun k t => if t=0 then (if k=i then m else 0)
    else if t=1 then (if k=j then n else 0) else 0

/-- Fixed positive-reliability three-gene witness. -/
def witnessReliability : Fin 3 → ℝ := ![3/4, 2/5, 2/5]
def returningReliability : Fin 3 → ℝ := ![81/100, 2/5, 2/5]
def witnessCall : Fin 3 → Topology := ![0,1,1]
def witnessPanel (k : ℕ) : Panel (Fin 3) :=
  fun i t => if t = witnessCall i then k else 0

def posterior (r : ι → ℝ) (u : ℝ) (n : Panel ι) (t : Topology) : ℝ :=
  likelihood r u n t / ∑ j : Topology, likelihood r u n j

end
end GeneWeights
