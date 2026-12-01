module
public import Mathlib
public section

namespace MomentSweep

inductive Tree where
  | leaf (label : ℕ)
  | fork (left right : Tree)
  deriving DecidableEq

def Tree.labels : Tree → List ℕ
  | .leaf a => [a]
  | .fork l r => l.labels ++ r.labels

def Tree.least : Tree → ℕ
  | .leaf a => a
  | .fork l r => min l.least r.least

def Tree.orderedClades : Tree → Prop
  | .leaf _ => True
  | .fork l r => l.orderedClades ∧ r.orderedClades ∧ l.least < r.least

def Tree.score : Tree → ℕ
  | .leaf _ => 0
  | .fork l r => l.score + r.score + Nat.dist l.labels.length r.labels.length

/-- In plane shapes the symbol on every leaf is identical. In PDA each taxon
appears once; sorting the two children by least label picks a representative. -/
def PlaneAt (N : ℕ) (t : Tree) : Prop :=
  t.labels = List.replicate (N+1) 0

def LabelledAt (N : ℕ) (t : Tree) : Prop :=
  t.orderedClades ∧ t.labels.Perm (List.range (N+1))

noncomputable def frequency (family : ℕ → Tree → Prop) (N s : ℕ) : ℕ :=
  Nat.card {t : Tree // family N t ∧ t.score = s}

noncomputable def total (family : ℕ → Tree → Prop) (r N : ℕ) : ℕ :=
  ∑ s ∈ Finset.range ((N+1)^2+1), frequency family N s * s^r

noncomputable def raw (r N : ℕ) : ℚ :=
  (total LabelledAt r N : ℚ) / total LabelledAt 0 N

def central (N : ℕ) := (2*N).choose N
def cat (N : ℕ) := central N / (N+1)

def weighted (p : ℕ) (U V : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k+1), Nat.dist i (k-i)^p * U i * V (k-i)

noncomputable def source (r k : ℕ) : ℕ :=
  ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range r,
    if u+v ≤ r then r.choose u * (r-u).choose v *
      weighted (r-u-v) (total PlaneAt u) (total PlaneAt v) k else 0

def resolve (X : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, central (N-1-k) * X k

def firstTotal : ℕ → ℕ := resolve (weighted 1 cat cat)

def secondTotal : ℕ → ℕ := resolve (fun k => 2*weighted 0 firstTotal firstTotal k +
  4*weighted 1 firstTotal cat k + weighted 2 cat cat k)

def scale (N : ℕ) : ℚ :=
  if N < 2 then 0 else 2 / ((N : ℚ) * (N-1 : ℕ))

noncomputable def correctedRaw (r N : ℕ) : ℚ :=
  (∑ s ∈ Finset.range ((N+1)^2+1),
      (frequency LabelledAt N s : ℚ) * (scale N * s)^r) / total LabelledAt 0 N

/-- Product coefficient of polynomial blocks with consecutive index ranges. -/
def rect (U V : ℕ → ℤ) (lo mid hi k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico lo mid, if i ≤ k ∧ mid ≤ k-i ∧ k-i < hi then U i * V (k-i) else 0

def cross (U V : ℕ → ℤ) (p lo mid hi k : ℕ) : ℤ :=
  ∑ e ∈ Finset.range (p+1), (-1 : ℤ)^e * (p.choose e : ℤ) *
    (rect (fun i => (i : ℤ)^e * U i) (fun j => (j : ℤ)^(p-e) * V j) lo mid hi k +
     rect (fun i => (i : ℤ)^e * V i) (fun j => (j : ℤ)^(p-e) * U j) lo mid hi k)

def blocks (U V : ℕ → ℤ) (p : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, lo, k => if p = 0 ∧ k = 2*lo then U lo * V lo else 0
  | h+1, lo, k =>
    let mid := lo+2^h
    cross U V p lo mid (mid+2^h) k + blocks U V p h lo k + blocks U V p h mid k

def layerCost (M : ℕ → ℕ) (h : ℕ) : ℕ :=
  ∑ j ∈ Finset.range h, 2^j * M (2^(h-j))

end MomentSweep

namespace MomentSweepChallenge
open MomentSweep

theorem plane_count (N : ℕ) : total PlaneAt 0 N = cat N := by
  sorry

theorem transfer (r N : ℕ) : raw r N = (total PlaneAt r N : ℚ) / cat N := by
  sorry

theorem moment_formula (r N : ℕ) (hr : 0 < r) :
    total PlaneAt r N = resolve (source r) N := by
  sorry

theorem mean_formula (N : ℕ) : raw 1 N = (firstTotal N : ℚ) / cat N := by
  sorry

theorem second_formula (N : ℕ) : raw 2 N = (secondTotal N : ℚ) / cat N := by
  sorry

theorem variance_formula (N : ℕ) : raw 2 N - (raw 1 N)^2 =
    (secondTotal N : ℚ) / cat N - ((firstTotal N : ℚ) / cat N)^2 := by
  sorry

theorem corrected (r N : ℕ) : correctedRaw r N = (scale N)^r * raw r N := by
  sorry

theorem corrected_variance (N : ℕ) : correctedRaw 2 N - (correctedRaw 1 N)^2 =
    (scale N)^2 * (raw 2 N - (raw 1 N)^2) := by
  sorry

theorem triangular (p h k : ℕ) (U V : ℕ → ℕ) (hk : k < 2^h) :
    blocks (fun i => (U i : ℤ)) (fun i => (V i : ℤ)) p h 0 k = (weighted p U V k : ℤ) := by
  sorry

theorem layer_bound (M : ℕ → ℕ) (h : ℕ)
    (hM : ∀ a b : ℕ, 0 < a → 0 < b → a * M b ≤ M (a*b)) :
    layerCost M h ≤ h * M (2^h) := by
  sorry

end MomentSweepChallenge
