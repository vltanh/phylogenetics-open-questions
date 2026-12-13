import Mathlib

namespace PottsAlphabet

noncomputable section

open scoped BigOperators

abbrev Channel (q : ℕ) := Fin q → Fin q → ℝ
abbrev Recoder (Q q : ℕ) := Fin Q → Fin q → ℝ
abbrev Boundary (q : ℕ) := List (Fin q)

def admissible (q : ℕ) (eigenvalue : ℝ) : Prop :=
  2 ≤ q ∧ -1 / ((q : ℝ) - 1) ≤ eigenvalue ∧ eigenvalue ≤ 1

def potts (q : ℕ) (eigenvalue : ℝ) : Channel q :=
  fun i j => (if i = j then eigenvalue else 0) + (1 - eigenvalue) / (q : ℝ)

def boundarySet (b q n : ℕ) : Finset (Boundary q) :=
  Finset.univ.image (fun x : Fin (b ^ n) → Fin q => List.ofFn x)

def boundaryMass {q : ℕ} (b : ℕ) (M : Channel q) :
    ℕ → Fin q → Boundary q → ℝ
  | 0, i, data => if data = [i] then 1 else 0
  | n + 1, i, data =>
    if data.length = b ^ (n + 1) then
      ∏ child ∈ Finset.range b, ∑ j,
        M i j * boundaryMass b M n j ((data.drop (child * b ^ n)).take (b ^ n))
    else 0

def boundaryTV (b q n : ℕ) (eigenvalue : ℝ) (i j : Fin q) : ℝ :=
  (∑ z ∈ boundarySet b q n,
    |boundaryMass b (potts q eigenvalue) n i z -
      boundaryMass b (potts q eigenvalue) n j z|) / 2

def BoundaryKernel (b Q q n : ℕ) :=
  Boundary Q → Boundary q → ℝ

def isBoundaryKernel {b Q q n : ℕ} (K : BoundaryKernel b Q q n) : Prop :=
  ∀ x ∈ boundarySet b Q n,
    (∀ y ∈ boundarySet b q n, 0 ≤ K x y) ∧
      ∑ y ∈ boundarySet b q n, K x y = 1

def boundaryPush {b Q q n : ℕ} (K : BoundaryKernel b Q q n)
    (law : Boundary Q → ℝ) (y : Boundary q) : ℝ :=
  ∑ x ∈ boundarySet b Q n, law x * K x y

def blockFraction {Q q : ℕ} (f : Fin Q → Fin q) (j : Fin q) : ℝ :=
  ((Finset.univ.filter fun i => f i = j).card : ℝ) / (Q : ℝ)

def lumped {Q q : ℕ} (f : Fin Q → Fin q) (η : ℝ) : Channel q :=
  fun i j => (if i = j then η else 0) + (1 - η) * blockFraction f j

def resetLaw {q : ℕ} (r : Fin q → ℝ) : Prop :=
  (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1

def resetMixture {q : ℕ} (M : Channel q) (r : Fin q → ℝ) (t : ℝ) : Channel q :=
  fun i j => t * M i j + (1 - t) * r j

def maxBalancedFraction (q Q : ℕ) : ℝ :=
  (⌈(Q : ℝ) / (q : ℝ)⌉₊ : ℝ) / (Q : ℝ)

def imbalanceFactor (q Q : ℕ) : ℝ :=
  (q : ℝ) * maxBalancedFraction q Q

def admissibleReset (q Q : ℕ) («λ» η : ℝ) : Prop :=
  0 ≤ «λ» / η ∧ «λ» / η ≤ 1 ∧
  («λ» / η) * (1 - η) * maxBalancedFraction q Q ≤ (1 - «λ») / (q : ℝ)

def recoderLaw {Q q : ℕ} (B : Recoder Q q) : Prop :=
  ∀ x, (∀ j, 0 ≤ B x j) ∧ ∑ j, B x j = 1

def childPush {Q q : ℕ} (B : Recoder Q q) (η : ℝ) (x : Fin Q) (j : Fin q) : ℝ :=
  ∑ z, potts Q η x z * B z j

def forkMass {Q q : ℕ} (B : Recoder Q q) (η : ℝ) (i j k : Fin q) : ℝ :=
  (∑ x : Fin Q, B x i * childPush B η x j * childPush B η x k) / (Q : ℝ)

def natConvolution (left right : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (s + 1), left k * right (s - k)

def natConvolutionPower (law : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => natConvolution law (natConvolutionPower law n) k

def bernoulliMass (p : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 - p else if k = 1 then p else 0

def indicatorTransition («λ» p : ℝ) (i : Bool) : ℝ :=
  (if i then «λ» else 0) + (1 - «λ») * p

def blockFlagMass (b : ℕ) («λ» p a c : ℝ) : ℕ → Bool → ℕ → ℝ
  | 0, i, k => bernoulliMass (if i then a else c) k
  | n + 1, i, k =>
      let childOne := indicatorTransition «λ» p i
      let childMass := fun j =>
        (1 - childOne) * blockFlagMass b «λ» p a c n false j +
          childOne * blockFlagMass b «λ» p a c n true j
      natConvolutionPower childMass b k

def positiveFlag (b L s : ℕ) («λ» p a c : ℝ) (i : Bool) : ℝ :=
  ∑ k ∈ Finset.Icc s (b ^ L), blockFlagMass b «λ» p a c L i k

def verifiesCertificate (b Q L s : ℕ) («λ» a c : ℝ) : Prop :=
  a ≤ positiveFlag b L s «λ» 0 a 0 true ∧
  positiveFlag b L s «λ» (1 / (Q : ℝ)) 1 c false ≤ c

def openMomentBound (b : ℕ) («λ» : ℝ) : ℝ :=
  let m := (b : ℝ) * «λ»
  1 + ((b : ℝ) * «λ» * (1 - «λ»)) / (m * (m - 1))

def cutoffTrueRate (b : ℕ) («λ» : ℝ) : ℝ :=
  1 / (8 * openMomentBound b «λ»)

def cutoffFalseRate (b L : ℕ) («λ» : ℝ) : ℝ :=
  min (cutoffTrueRate b «λ» / 2) (1 / (2 * (Nat.choose (b ^ L) 2 : ℝ)))

def blockEdges (b L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, b ^ (j + 1)

end

end PottsAlphabet
