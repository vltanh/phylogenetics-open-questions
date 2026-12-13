import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace MultipleBlocks

open Classical
open scoped BigOperators

noncomputable section

abbrev Vertex (n : ℕ) := Fin (n + 1)
abbrev Mass := ℕ → ℝ
abbrev Words (σ : Type) (k : ℕ) := Fin k → List σ

structure Guide (n k : ℕ) where
  parent : Vertex n → Vertex n
  rootParent : parent 0 = 0
  earlier : ∀ v, v ≠ 0 → parent v < v
  leaf : Fin k ↪ Vertex n
  leaves : ∀ v, (∃ i, leaf i = v) ↔ ¬ ∃ u, u ≠ 0 ∧ parent u = v

def lineage {n k : ℕ} (t : Guide n k) (v : Vertex n) : List (Vertex n) :=
  List.ofFn (fun i : Vertex n => (t.parent^[i.val]) v)

def path {n k : ℕ} (t : Guide n k) (v : Vertex n) : Finset (Vertex n) :=
  (lineage t v).toFinset.erase 0

def below {n k : ℕ} (t : Guide n k) (v w : Vertex n) : Prop :=
  v ∈ lineage t w

def leafSet {n k : ℕ} (t : Guide n k) (v : Vertex n) : Finset (Fin k) :=
  Finset.univ.filter (fun i => below t v (t.leaf i))

def childSet {n k : ℕ} (t : Guide n k) (v : Vertex n) : Finset (Vertex n) :=
  Finset.univ.filter (fun w => w ≠ 0 ∧ t.parent w = v)

def leavesSurviving {n k : ℕ} (t : Guide n k) (v : Vertex n) (m : Vertex n → Bool) :
    Finset (Fin k) :=
  (leafSet t v).filter (fun i =>
    ∀ w ∈ path t (t.leaf i), w ≠ v → below t v w → m w = true)

def profile {n k : ℕ} (t : Guide n k) (p : Vertex n → ℝ)
    (v : Vertex n) (S : Finset (Fin k)) : ℝ :=
  ∑ m : Vertex n → Bool, if leavesSurviving t v m = S then
    ∏ w ∈ (Finset.univ : Finset (Vertex n)).erase 0, if m w then p w else 1 - p w
  else 0

def probabilityMass (d : Mass) : Prop :=
  (∀ j, 0 ≤ d j) ∧ Summable d ∧ (∑' j, d j) = 1

def positiveMass (d : Mass) : Prop :=
  probabilityMass d ∧ d 0 = 0

def pgf (d : Mass) (z : ℝ) : ℝ :=
  ∑' j : ℕ, d j * z ^ j

def minSupport (d : Mass) (m : ℕ) : Prop :=
  0 < m ∧ 0 < d m ∧ ∀ j < m, d j = 0

def nonGeometric (d : Mass) (m : ℕ) : Prop :=
  ¬ ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∀ z ∈ Set.Ioo (0 : ℝ) 1,
    pgf d z = (1 - β) * z ^ m / (1 - β * z ^ m)

inductive Mode where
  | bernoulli
  | poisson

structure Parameters where
  deletionRate : ℝ
  insertionRate : ℝ
  deletionMass : Mass
  insertionMass : Mass

def valid (θ : Parameters) : Prop :=
  0 < θ.deletionRate ∧ 0 < θ.insertionRate ∧
  positiveMass θ.deletionMass ∧ positiveMass θ.insertionMass

def survival (δ t : ℝ) : ℝ := Real.exp (-δ * t)

def insertionMean (δ «λ» t : ℝ) : ℝ := «λ» / δ * (1 - survival δ t)

def rootTime {n k : ℕ} (t : Guide n k) (time : Vertex n → ℝ) (i : Fin k) : ℝ :=
  ∑ v ∈ path t (t.leaf i), time v

def crossRoot {n k : ℕ} (t : Guide n k) (i j : Fin k) : Prop :=
  Disjoint (path t (t.leaf i)) (path t (t.leaf j))

def singleBlockPgf {n k : ℕ} (t : Guide n k) (p : Vertex n → ℝ)
    (v : Vertex n) (d : Mass) (z : Fin k → ℝ) : ℝ :=
  ∑ S : Finset (Fin k), profile t p v S * pgf d (∏ i ∈ S, z i)

def insertionFactor (mode : Mode) (δ «λ» time J : ℝ) : ℝ :=
  match mode with
  | .bernoulli => survival «λ» time + (1 - survival «λ» time) * J
  | .poisson => Real.exp (insertionMean δ «λ» time * (J - 1))

def cyclePgf {n k : ℕ} (t : Guide n k) (time : Vertex n → ℝ) (mode : Mode)
    (θ : Parameters) (z : Fin k → ℝ) : ℝ :=
  let p := fun v => survival θ.deletionRate (time v)
  singleBlockPgf t p 0 θ.deletionMass z *
    ∏ v ∈ (Finset.univ : Finset (Vertex n)).erase 0,
      insertionFactor mode θ.deletionRate θ.insertionRate (time v)
        (singleBlockPgf t p v θ.insertionMass z)

def onPair {k : ℕ} (i j : Fin k) (z w : ℝ) (h : Fin k) : ℝ :=
  if h = i then z else if h = j then w else 1

def onLeaf {k : ℕ} (i : Fin k) (z : ℝ) (h : Fin k) : ℝ :=
  if h = i then z else 1

def cyclePair {n k : ℕ} (t : Guide n k) (time : Vertex n → ℝ) (mode : Mode)
    (θ : Parameters) (i j : Fin k) (z w : ℝ) : ℝ :=
  cyclePgf t time mode θ (onPair i j z w)

def ratio (K : ℝ → ℝ → ℝ) (z w : ℝ) : ℝ :=
  K z w * K 0 0 / (K z 0 * K 0 w)

def odds (p : ℝ) : ℝ := p / (1 - p)

def residueSeparate (θ : Parameters) (g c : ℕ) : Prop :=
  (∀ j, θ.insertionMass j ≠ 0 → j % g = 0) ∧
  (∀ j, θ.deletionMass j ≠ 0 → j % g = c)

def boundSeparate (θ : Parameters) (J h : ℕ) : Prop :=
  (∀ j > J, θ.insertionMass j = 0) ∧
  (∀ j ≤ h * J, θ.deletionMass j = 0)

def totalSize {σ : Type} {k : ℕ} (w : Words σ k) : ℕ :=
  ∑ i, (w i).length

def emptyWeight {σ : Type} {k : ℕ} (w : Words σ k) : ℝ :=
  if totalSize w = 0 then 1 else 0

def convolve {σ : Type} {k : ℕ} (F K : Words σ k → ℝ) (w : Words σ k) : ℝ :=
  ∑ pos : (∀ i : Fin k, Fin ((w i).length + 1)),
    F (fun i => (w i).take (pos i).val) * K (fun i => (w i).drop (pos i).val)

def cyclePower {σ : Type} {k : ℕ} (K : Words σ k → ℝ) : ℕ → Words σ k → ℝ
  | 0 => emptyWeight
  | j + 1 => convolve (cyclePower K j) K

def positivePart {σ : Type} {k : ℕ} (K : Words σ k → ℝ) (w : Words σ k) : ℝ :=
  if totalSize w = 0 then 0 else K w

def poissonPhase {σ : Type} {k : ℕ} (b : ℝ) (K : Words σ k → ℝ)
    (w : Words σ k) : ℝ :=
  Real.exp (-b * (1 - K (fun _ => []))) *
    (∑ j ∈ Finset.range (totalSize w + 1),
      b ^ j / (Nat.factorial j : ℝ) * cyclePower (positivePart K) j w)

def foldPhases {σ : Type} {k : ℕ} (phase : ℕ → Words σ k → ℝ) :
    ℕ → Words σ k → ℝ
  | 0 => emptyWeight
  | h + 1 => convolve (foldPhases phase h) (phase h)

def geometricWords {σ : Type} {k : ℕ} (q : ℝ) (cycle : Words σ k → ℝ)
    (w : Words σ k) : ℝ :=
  ∑' j : ℕ, (1 - q) * q ^ j * cyclePower cycle j w

def phased {σ : Type} {k : ℕ} (M : ℕ) (q : ℝ) (phase A : ℕ → Words σ k → ℝ) : Prop :=
  (∀ h < M, ∀ w, A (h+1) w =
    phase h (fun _ => []) * A h w + convolve (A h) (positivePart (phase h)) w) ∧
  ∀ w, A 0 w =
    (emptyWeight w +
      q * (∑ h ∈ Finset.range M,
        convolve (A h) (positivePart (phase h)) w *
          ∏ j ∈ (Finset.range M).filter (fun j => h < j), phase j (fun _ => []))) /
      (1 - q * ∏ h ∈ Finset.range M, phase h (fun _ => []))

end
end MultipleBlocks
-- END SHARED DEFINITIONS
