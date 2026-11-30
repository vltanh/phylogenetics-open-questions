import Mathlib

noncomputable section
open scoped BigOperators Classical

/- Independent specification: no proof-library imports. -/

-- BEGIN SHARED DEFINITIONS
namespace SequenceRebirth

open scoped BigOperators Classical

/-- Sum over every word of exactly `m` letters. -/
noncomputable def wordSum {β : Type*} [Fintype β]
    (m : ℕ) (f : List β → ℝ) : ℝ :=
  match m with
  | 0 => f []
  | m + 1 => ∑ b : β, wordSum m (fun y => f (b :: y))

/-- Every selection of `m` ordered ancestral positions, retaining multiplicities. -/
def subselections {α : Type*} : List α → ℕ → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | a :: x, m + 1 => subselections x (m + 1) ++ (subselections x m).map (List.cons a)

/-- Independent emissions from one specified ordered selection. -/
def alignedEmission {α β : Type*} (P : α → β → ℝ) : List α → List β → ℝ
  | [], [] => 1
  | a :: x, b :: y => P a b * alignedEmission P x y
  | _, _ => 0

/-- The ordinary subsequence dynamic program; no inferred alignment is supplied. -/
def subseqScore {α β : Type*} (P : α → β → ℝ) : List α → List β → ℝ
  | _, [] => 1
  | [], _ :: _ => 0
  | a :: x, b :: y => subseqScore P x (b :: y) + P a b * subseqScore P x y

/-- Choose a uniform set of `m` surviving ancestral positions, then emit letters. -/
noncomputable def subseqLaw {α β : Type*} (P : α → β → ℝ)
    (x : List α) (m : ℕ) (y : List β) : ℝ :=
  ((x.length.choose m : ℝ)⁻¹) * subseqScore P x y

/-- All single-position deletions, with multiplicity if letters repeat. -/
def singleDeletions {α : Type*} : List α → List (List α)
  | [] => []
  | a :: x => x :: (singleDeletions x).map (List.cons a)

/-- A finite length experiment followed by its concrete conditional word law. -/
noncomputable def killedWordKernel {α β : Type*} (P : α → β → ℝ)
    (R : ℕ → ℝ) (x : List α) (y : List β) : ℝ :=
  R y.length * subseqLaw P x y.length y

/-- Stationary independent letters, including the unique empty word. -/
def iidWordWeight {β : Type*} (π : β → ℝ) : List β → ℝ
  | [] => 1
  | b :: y => π b * iidWordWeight π y

def equilibriumWordMass {β : Type*} (p : ℕ → ℝ) (π : β → ℝ) (y : List β) : ℝ :=
  p y.length * iidWordWeight π y

/-- Inserting a letter in each ancestral gap enumerates the inverse of a tagged
single deletion. Multiplicities distinguish deletion positions in repeated words. -/
def insertionPreimages {β : Type*} (b : β) : List β → List (List β)
  | [] => [[b]]
  | c :: y => (b :: c :: y) :: (insertionPreimages b y).map (List.cons c)

noncomputable def iidDeletionIncoming {β : Type*} [Fintype β]
    (death : ℝ) (p : ℕ → ℝ) (π : β → ℝ) (y : List β) : ℝ :=
  death * p (y.length + 1) *
    ∑ b : β, ((insertionPreimages b y).map (iidWordWeight π)).sum

end SequenceRebirth

namespace SequenceRebirth

/-- Stationary length probabilities on 0,...,L. -/
def binomialLength (L : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  (L.choose n : ℝ) * p ^ n * (1 - p) ^ (L - n)

/-- Forward length balance from independent single-residue deletions. -/
def deletionDrift (death : ℝ) (mass : ℕ → ℝ) (n : ℕ) : ℝ :=
  death * (n + 1) * mass (n + 1) - death * n * mass n

/-- Exact equilibrium-redraw hazard on the positive support of a target law. -/
def prescribedHazard (death kappa : ℝ) (mass : ℕ → ℝ) (n : ℕ) : ℝ :=
  kappa - death * n + death * (n + 1) * mass (n + 1) / mass n

def binomialHazard (L : ℕ) (death p : ℝ) (n : ℕ) : ℝ :=
  death * ((L : ℝ) - n) / (1 - p)

/-- Off-diagonal length-event rates; used only for distinct states. -/
def lengthEventRate (L : ℕ) (death p : ℝ) (i j : ℕ) : ℝ :=
  (if i = j + 1 then death * i else 0) +
    binomialHazard L death p i * binomialLength L p j

def growthExponent (death p : ℝ) : ℝ := death * p / (1 - p)
def globalExponent (L : ℕ) (death p : ℝ) : ℝ := death * L / (1 - p)

def surviveWeight (death p t : ℝ) : ℝ := Real.exp (growthExponent death p * t)
def eraseWeight (death p t : ℝ) : ℝ :=
  (1 - p) * (surviveWeight death p t - 1) / p
def globalWeight (L : ℕ) (death p t : ℝ) : ℝ :=
  Real.exp (-globalExponent L death p * t)

/-- Unnormalized weight of one specified subset of m survivors from n residues. -/
def subsetWeight (C A D : ℝ) (n m : ℕ) : ℝ :=
  if m ≤ n then C * A ^ m * D ^ (n - m) else 0

/-- Exact killed word kernel. -/
def noRebirthKernel {α β : Type*} (P : α → β → ℝ)
    (C A D : ℝ) (x : List α) (y : List β) : ℝ :=
  subsetWeight C A D x.length y.length * subseqScore P x y

def noRebirthSurvival (C A D : ℝ) (n : ℕ) : ℝ := C * (A + D) ^ n

/-- Explicit completed kernel, with newborns drawn from the equilibrium word law eta. -/
def rebirthKernel {α β : Type*} (P : α → β → ℝ)
    (C A D : ℝ) (eta : List β → ℝ) (x : List α) (y : List β) : ℝ :=
  noRebirthKernel P C A D x y + eta y * (1 - noRebirthSurvival C A D x.length)

def finiteWordAverage {α : Type*} [Fintype α]
    (L : ℕ) (mass f : List α → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (L + 1), wordSum n (fun x => mass x * f x)

end SequenceRebirth
-- END SHARED DEFINITIONS

namespace SequenceRebirthChallenge

open SequenceRebirth

variable {α β : Type*}

theorem wordSum_zero [Fintype β] (m : ℕ) :
    wordSum m (fun _ : List β => (0 : ℝ)) = 0 := by
  sorry

theorem wordSum_add [Fintype β] (m : ℕ) (f g : List β → ℝ) :
    wordSum m (fun y => f y + g y) = wordSum m f + wordSum m g := by
  sorry

theorem wordSum_scale [Fintype β] (m : ℕ) (c : ℝ) (f : List β → ℝ) :
    wordSum m (fun y => c * f y) = c * wordSum m f := by
  sorry

theorem wordSum_congr [Fintype β] (m : ℕ) (f g : List β → ℝ)
    (h : ∀ y, y.length = m → f y = g y) : wordSum m f = wordSum m g := by
  sorry

theorem wordSum_nonneg [Fintype β] (m : ℕ) (f : List β → ℝ)
    (h : ∀ y, y.length = m → 0 ≤ f y) : 0 ≤ wordSum m f := by
  sorry

theorem wordSum_term_le [Fintype β] (m : ℕ) (f : List β → ℝ)
    (h : ∀ z, z.length = m → 0 ≤ f z) (y : List β) (hy : y.length = m) :
    f y ≤ wordSum m f := by
  sorry

theorem subselections_length (x : List α) (m : ℕ) :
    (subselections x m).length = x.length.choose m := by
  sorry

theorem subselections_member_length (x : List α) (m : ℕ) (z : List α)
    (hz : z ∈ subselections x m) : z.length = m := by
  sorry

theorem subselections_self (x : List α) : subselections x x.length = [x] := by
  sorry

theorem subseqScore_nonneg (P : α → β → ℝ) (hP : ∀ a b, 0 ≤ P a b)
    (x : List α) (y : List β) : 0 ≤ subseqScore P x y := by
  sorry

theorem subseqScore_eq_selection_sum (P : α → β → ℝ)
    (x : List α) (y : List β) :
    subseqScore P x y =
      ((subselections x y.length).map (fun z => alignedEmission P z y)).sum := by
  sorry

theorem subseqScore_zero_of_longer (P : α → β → ℝ)
    (x : List α) (y : List β) (h : x.length < y.length) : subseqScore P x y = 0 := by
  sorry

theorem subseqScore_full_length (P : α → β → ℝ)
    (x : List α) (y : List β) (h : x.length = y.length) :
    subseqScore P x y = alignedEmission P x y := by
  sorry

theorem alignedEmission_identity [DecidableEq α] (x y : List α) :
    alignedEmission (fun a b : α => if a = b then (1 : ℝ) else 0) x y =
      if x = y then 1 else 0 := by
  sorry

theorem subseqScore_identity_full [DecidableEq α] (x y : List α)
    (h : x.length = y.length) :
    subseqScore (fun a b : α => if a = b then (1 : ℝ) else 0) x y =
      if x = y then 1 else 0 := by
  sorry

theorem subseqScore_word_mass [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a, ∑ b : β, P a b = 1) (x : List α) (m : ℕ) :
    wordSum m (subseqScore P x) = (x.length.choose m : ℝ) := by
  sorry

theorem subseqLaw_nonneg (P : α → β → ℝ) (hP : ∀ a b, 0 ≤ P a b)
    (x : List α) (m : ℕ) (y : List β) : 0 ≤ subseqLaw P x m y := by
  sorry

theorem subseqLaw_word_mass [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a, ∑ b : β, P a b = 1) (x : List α) (m : ℕ) (hm : m ≤ x.length) :
    wordSum m (subseqLaw P x m) = 1 := by
  sorry

theorem subseqLaw_le_one [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b : β, P a b = 1)
    (x : List α) (m : ℕ) (hm : m ≤ x.length) (y : List β) (hy : y.length = m) :
    subseqLaw P x m y ≤ 1 := by
  sorry

theorem singleDeletions_length (x : List α) : (singleDeletions x).length = x.length := by
  sorry

theorem list_sum_ones (x : List α) : (x.map (fun _ => (1 : ℝ))).sum = (x.length : ℝ) := by
  sorry

theorem singleDeletion_score_sum (P : α → β → ℝ) (x : List α) (y : List β) :
    ((singleDeletions x).map (fun z => subseqScore P z y)).sum =
      ((x.length : ℝ) - (y.length : ℝ)) * subseqScore P x y := by
  sorry

theorem killedWordKernel_length_mass [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a, ∑ b : β, P a b = 1) (R : ℕ → ℝ)
    (x : List α) (m : ℕ) (hm : m ≤ x.length) :
    wordSum m (killedWordKernel P R x) = R m := by
  sorry

theorem killedWordKernel_total_mass [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a, ∑ b : β, P a b = 1) (R : ℕ → ℝ) (x : List α) :
    (∑ m ∈ Finset.range (x.length + 1), wordSum m (killedWordKernel P R x)) =
      ∑ m ∈ Finset.range (x.length + 1), R m := by
  sorry

theorem killedWordKernel_nonneg (P : α → β → ℝ) (hP : ∀ a b, 0 ≤ P a b)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (x : List α) (y : List β) :
    0 ≤ killedWordKernel P R x y := by
  sorry

theorem killedWordKernel_le_length [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b : β, P a b = 1)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (x : List α) (y : List β)
    (hy : y.length ≤ x.length) : killedWordKernel P R x y ≤ R y.length := by
  sorry

theorem iidWordWeight_nonneg (π : β → ℝ) (hπ : ∀ b, 0 ≤ π b) (y : List β) :
    0 ≤ iidWordWeight π y := by
  sorry

theorem iidWordWeight_mass [Fintype β] (π : β → ℝ) (hπ : ∑ b : β, π b = 1)
    (m : ℕ) : wordSum m (iidWordWeight π) = 1 := by
  sorry

theorem iidWordWeight_le_one [Fintype β] (π : β → ℝ)
    (hπ : ∀ b, 0 ≤ π b) (hrow : ∑ b : β, π b = 1) (y : List β) :
    iidWordWeight π y ≤ 1 := by
  sorry

theorem iid_input_subseqScore [Fintype α] (π : α → ℝ) (ν : β → ℝ)
    (P : α → β → ℝ) (hπ : ∑ a : α, π a = 1)
    (hmap : ∀ b, ∑ a : α, π a * P a b = ν b) (n : ℕ) (y : List β) :
    wordSum n (fun x => iidWordWeight π x * subseqScore P x y) =
      (n.choose y.length : ℝ) * iidWordWeight ν y := by
  sorry

theorem equilibriumWordMass_length_mass [Fintype β] (p : ℕ → ℝ)
    (π : β → ℝ) (hπ : ∑ b : β, π b = 1) (m : ℕ) :
    wordSum m (equilibriumWordMass p π) = p m := by
  sorry

theorem equilibriumWordMass_hasSum [Fintype β] (p : ℕ → ℝ) (hp : HasSum p 1)
    (π : β → ℝ) (hπ : ∑ b : β, π b = 1) :
    HasSum (fun m => wordSum m (equilibriumWordMass p π)) 1 := by
  sorry

theorem insertionPreimages_length (b : β) (y : List β) :
    (insertionPreimages b y).length = y.length + 1 := by
  sorry

theorem insertionPreimages_iid_weight (π : β → ℝ) (b : β) (y : List β) :
    ((insertionPreimages b y).map (iidWordWeight π)).sum =
      (y.length + 1 : ℝ) * π b * iidWordWeight π y := by
  sorry

theorem iidDeletionIncoming_eq [Fintype β] (death : ℝ) (p : ℕ → ℝ)
    (π : β → ℝ) (hπ : ∑ b : β, π b = 1) (y : List β) :
    iidDeletionIncoming death p π y =
      death * (y.length + 1) * p (y.length + 1) * iidWordWeight π y := by
  sorry

theorem iid_word_balance [Fintype β] (death kappa : ℝ) (p q : ℕ → ℝ)
    (π : β → ℝ) (hπ : ∑ b : β, π b = 1)
    (hbalance : ∀ n, death * (n + 1) * p (n + 1) - death * n * p n +
      kappa * p n - q n * p n = 0) (y : List β) :
    iidDeletionIncoming death p π y - death * y.length * equilibriumWordMass p π y +
      kappa * equilibriumWordMass p π y - q y.length * equilibriumWordMass p π y = 0 := by
  sorry

theorem deletionDrift_partial_sum (death : ℝ) (mass : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, deletionDrift death mass n) = death * N * mass N := by
  sorry

theorem prescribedHazard_balance {mass : ℕ → ℝ} {n : ℕ} (hm : mass n ≠ 0)
    (death kappa : ℝ) :
    deletionDrift death mass n + kappa * mass n -
      mass n * prescribedHazard death kappa mass n = 0 := by
  sorry

theorem prescribedHazard_unique {mass : ℕ → ℝ} {n : ℕ} (hm : mass n ≠ 0)
    (death kappa q : ℝ) :
    deletionDrift death mass n + kappa * mass n - mass n * q = 0 ↔
      q = prescribedHazard death kappa mass n := by
  sorry

theorem zero_mass_forces_successor_zero {death : ℝ} (hd : 0 < death)
    (mass : ℕ → ℝ) (kappa q : ℝ) (n : ℕ)
    (hzero : mass n = 0)
    (hbalance : deletionDrift death mass n + kappa * mass n - mass n * q = 0) :
    mass (n + 1) = 0 := by
  sorry

theorem terminal_rate_lower_bound {death kappa : ℝ} (mass q : ℕ → ℝ) (M : ℕ)
    (hpos : 0 < mass M) (htop : mass (M + 1) = 0) (hq : 0 ≤ q M)
    (hbalance : deletionDrift death mass M + kappa * mass M - mass M * q M = 0) :
    death * M ≤ kappa := by
  sorry

theorem prescribedHazard_nonneg {death kappa : ℝ} (hd : 0 ≤ death)
    (mass : ℕ → ℝ) (hm : ∀ n, 0 ≤ mass n) (M n : ℕ)
    (hn : n ≤ M) (hk : death * M ≤ kappa) :
    0 ≤ prescribedHazard death kappa mass n := by
  sorry

theorem finite_target_feasibility {death : ℝ} (hd : 0 < death)
    (mass : ℕ → ℝ) (hm : ∀ n, 0 ≤ mass n) (L : ℕ)
    (htop : mass (L + 1) = 0) :
    (∃ kappa : ℝ, ∃ q : ℕ → ℝ, 0 ≤ kappa ∧
      (∀ n ≤ L, 0 ≤ q n) ∧
      (∀ n ≤ L, deletionDrift death mass n + kappa * mass n - mass n * q n = 0)) ↔
    (∀ n < L, mass n = 0 → mass (n + 1) = 0) := by
  sorry

theorem finite_rate_fibre {death kappa : ℝ} (hd : 0 < death)
    (mass : ℕ → ℝ) (hm : ∀ n, 0 ≤ mass n) (M : ℕ)
    (hpos : ∀ n ≤ M, 0 < mass n) (htop : mass (M + 1) = 0) :
    (∃ q : ℕ → ℝ, (∀ n ≤ M, 0 ≤ q n) ∧
      (∀ n ≤ M, deletionDrift death mass n + kappa * mass n - mass n * q n = 0)) ↔
      death * M ≤ kappa := by
  sorry

theorem mean_rebirth_rate (death kappa : ℝ) (mass q : ℕ → ℝ) (L : ℕ)
    (htop : mass (L + 1) = 0)
    (hnorm : ∑ n ∈ Finset.range (L + 1), mass n = 1)
    (hbalance : ∀ n ≤ L,
      deletionDrift death mass n + kappa * mass n - mass n * q n = 0) :
    (∑ n ∈ Finset.range (L + 1), mass n * q n) = kappa := by
  sorry

theorem constant_clock_obstruction {death : ℝ} (hd : 0 < death)
    (mass : ℕ → ℝ) (kappa : ℝ) (L : ℕ)
    (hbalance : ∀ n ≤ L,
      deletionDrift death mass n + kappa * mass n - mass n * kappa = 0) :
    ∀ n ≤ L, 0 < n → mass n = 0 := by
  sorry

theorem binomialLength_nonneg (L n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialLength L p n := by
  sorry

theorem binomialLength_pos (L n : ℕ) (hn : n ≤ L) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : 0 < binomialLength L p n := by
  sorry

theorem binomialLength_zero_above (L n : ℕ) (hn : L < n) (p : ℝ) :
    binomialLength L p n = 0 := by
  sorry

theorem binomialLength_sum (L : ℕ) (p : ℝ) :
    (∑ n ∈ Finset.range (L + 1), binomialLength L p n) = 1 := by
  sorry

theorem binomialLength_successor (L n : ℕ) (hn : n ≤ L) (p : ℝ) :
    ((n : ℝ) + 1) * (1 - p) * binomialLength L p (n + 1) =
      ((L : ℝ) - n) * p * binomialLength L p n := by
  sorry

theorem binomialHazard_nonneg (L n : ℕ) (hn : n ≤ L)
    {death p : ℝ} (hd : 0 ≤ death) (hp1 : p < 1) :
    0 ≤ binomialHazard L death p n := by
  sorry

theorem binomial_stationary_balance (L n : ℕ) (hn : n ≤ L)
    (death : ℝ) {p : ℝ} (hp1 : p < 1) :
    deletionDrift death (binomialLength L p) n + death * L * binomialLength L p n -
      binomialLength L p n * binomialHazard L death p n = 0 := by
  sorry

theorem binomial_mean_hazard (L : ℕ) (death : ℝ) {p : ℝ} (hp1 : p < 1) :
    (∑ n ∈ Finset.range (L + 1),
      binomialLength L p n * binomialHazard L death p n) = death * L := by
  sorry

theorem exponent_hazard_identity (L n : ℕ) (death : ℝ) {p : ℝ} (hp : p ≠ 1) :
    death * n + binomialHazard L death p n =
      globalExponent L death p - growthExponent death p * n := by
  sorry

theorem weights_initial (L : ℕ) (death p : ℝ) :
    surviveWeight death p 0 = 1 ∧ eraseWeight death p 0 = 0 ∧
      globalWeight L death p 0 = 1 := by
  sorry

theorem weights_nonneg (L : ℕ) {death p t : ℝ}
    (hd : 0 ≤ death) (hp : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    0 < globalWeight L death p t ∧ 0 < surviveWeight death p t ∧
      0 ≤ eraseWeight death p t := by
  sorry

theorem erase_survive_relation {death p t : ℝ} (hp : p ≠ 0) :
    p * eraseWeight death p t = (1 - p) * (surviveWeight death p t - 1) := by
  sorry

theorem newborn_transform {death p t z : ℝ} (hp : p ≠ 0) :
    (1 - p) + p * (eraseWeight death p t + surviveWeight death p t * z) =
      surviveWeight death p t * ((1 - p) + p * z) := by
  sorry

theorem surviveWeight_add (death p s t : ℝ) :
    surviveWeight death p (s + t) = surviveWeight death p s * surviveWeight death p t := by
  sorry

theorem eraseWeight_add {death p s t : ℝ} (hp : p ≠ 0) :
    eraseWeight death p (s + t) = eraseWeight death p s +
      surviveWeight death p s * eraseWeight death p t := by
  sorry

theorem globalWeight_add (L : ℕ) (death p s t : ℝ) :
    globalWeight L death p (s + t) = globalWeight L death p s * globalWeight L death p t := by
  sorry

theorem equilibrium_decay (L : ℕ) (death t : ℝ) {p : ℝ} (hp1 : p < 1) :
    globalWeight L death p t * surviveWeight death p t ^ L =
      Real.exp (-death * L * t) := by
  sorry

theorem per_site_weight_bound {death p t : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    surviveWeight death p t + eraseWeight death p t ≤
      Real.exp (death * t / (1 - p)) := by
  sorry

theorem noRebirthSurvival_le_one (L n : ℕ) (hn : n ≤ L)
    {death p t : ℝ} (hd : 0 ≤ death) (hp : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    noRebirthSurvival (globalWeight L death p t) (surviveWeight death p t)
      (eraseWeight death p t) n ≤ 1 := by
  sorry

theorem binomialLength_pgf (L : ℕ) (p z : ℝ) :
    (∑ n ∈ Finset.range (L + 1), binomialLength L p n * z ^ n) =
      ((1 - p) + p * z) ^ L := by
  sorry

theorem positive_length_flow_asymmetry (L : ℕ) (hL : 2 ≤ L)
    {death p : ℝ} (hd : 0 < death) (hp : 0 < p) (hp1 : p < 1) :
    binomialLength L p L * lengthEventRate L death p L 0 <
      binomialLength L p 0 * lengthEventRate L death p 0 L := by
  sorry

theorem surviveWeight_derivative (death p t : ℝ) :
    HasDerivAt (surviveWeight death p)
      (growthExponent death p * surviveWeight death p t) t := by
  sorry

theorem globalWeight_derivative (L : ℕ) (death p t : ℝ) :
    HasDerivAt (globalWeight L death p)
      (-globalExponent L death p * globalWeight L death p t) t := by
  sorry

theorem eraseWeight_derivative {death p t : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) :
    HasDerivAt (eraseWeight death p) (death * surviveWeight death p t) t := by
  sorry

theorem single_site_generator_identity {death p t : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) :
    death * surviveWeight death p t =
      death + growthExponent death p * eraseWeight death p t := by
  sorry

theorem surviving_prefactor (L m : ℕ) (death p t : ℝ) :
    globalWeight L death p t * surviveWeight death p t ^ m =
      Real.exp ((-globalExponent L death p + growthExponent death p * m) * t) := by
  sorry

theorem surviving_prefactor_derivative (L m : ℕ) (death p t : ℝ) :
    HasDerivAt (fun s => globalWeight L death p s * surviveWeight death p s ^ m)
      ((-globalExponent L death p + growthExponent death p * m) *
        (globalWeight L death p t * surviveWeight death p t ^ m)) t := by
  sorry

theorem deleted_coefficient_derivative (L m k : ℕ) {death p t : ℝ}
    (hp : p ≠ 0) (hp1 : p ≠ 1) :
    HasDerivAt (fun s => globalWeight L death p s * surviveWeight death p s ^ m *
      eraseWeight death p s ^ (k + 1))
      ((-globalExponent L death p + growthExponent death p * (m + k + 1)) *
        (globalWeight L death p t * surviveWeight death p t ^ m *
          eraseWeight death p t ^ (k + 1)) +
       death * (k + 1) *
        (globalWeight L death p t * surviveWeight death p t ^ m * eraseWeight death p t ^ k)) t := by
  sorry

theorem subsetWeight_initial (n m : ℕ) :
    subsetWeight 1 1 0 n m = if n = m then 1 else 0 := by
  sorry

theorem noRebirthKernel_initial {α : Type*} [DecidableEq α] (x y : List α) :
    noRebirthKernel (fun a b : α => if a = b then (1 : ℝ) else 0) 1 1 0 x y =
      if x = y then 1 else 0 := by
  sorry

theorem rebirthKernel_initial {α : Type*} [DecidableEq α]
    (eta : List α → ℝ) (x y : List α) :
    rebirthKernel (fun a b : α => if a = b then (1 : ℝ) else 0) 1 1 0 eta x y =
      if x = y then 1 else 0 := by
  sorry

theorem concrete_rebirthKernel_initial {α : Type*} [DecidableEq α]
    (L : ℕ) (death p : ℝ) (eta : List α → ℝ) (x y : List α) :
    rebirthKernel (fun a b : α => if a = b then (1 : ℝ) else 0)
      (globalWeight L death p 0) (surviveWeight death p 0)
      (eraseWeight death p 0) eta x y = if x = y then 1 else 0 := by
  sorry

theorem subsetWeight_nonneg {C A D : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (n m : ℕ) : 0 ≤ subsetWeight C A D n m := by
  sorry

theorem subsetWeight_total (C A D : ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), subsetWeight C A D n m * (n.choose m : ℝ)) =
      noRebirthSurvival C A D n := by
  sorry

theorem noRebirthKernel_length_mass {α β : Type*} [Fintype β]
    (P : α → β → ℝ) (hP : ∀ a, ∑ b : β, P a b = 1)
    (C A D : ℝ) (x : List α) (m : ℕ) :
    wordSum m (noRebirthKernel P C A D x) =
      subsetWeight C A D x.length m * (x.length.choose m : ℝ) := by
  sorry

theorem noRebirthKernel_total {α β : Type*} [Fintype β]
    (P : α → β → ℝ) (hP : ∀ a, ∑ b : β, P a b = 1)
    (C A D : ℝ) (x : List α) (L : ℕ) (hx : x.length ≤ L) :
    (∑ m ∈ Finset.range (L + 1), wordSum m (noRebirthKernel P C A D x)) =
      noRebirthSurvival C A D x.length := by
  sorry

theorem noRebirthKernel_nonneg {α β : Type*} (P : α → β → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) {C A D : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (x : List α) (y : List β) :
    0 ≤ noRebirthKernel P C A D x y := by
  sorry

theorem rebirthKernel_nonneg {α β : Type*} (P : α → β → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) {C A D : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (eta : List β → ℝ) (heta : ∀ y, 0 ≤ eta y) (x : List α)
    (hsurvive : noRebirthSurvival C A D x.length ≤ 1) (y : List β) :
    0 ≤ rebirthKernel P C A D eta x y := by
  sorry

theorem rebirthKernel_total {α β : Type*} [Fintype β]
    (P : α → β → ℝ) (hP : ∀ a, ∑ b : β, P a b = 1)
    (C A D : ℝ) (eta : List β → ℝ) (L : ℕ)
    (heta : (∑ m ∈ Finset.range (L + 1), wordSum m eta) = 1)
    (x : List α) (hx : x.length ≤ L) :
    (∑ m ∈ Finset.range (L + 1), wordSum m (rebirthKernel P C A D eta x)) = 1 := by
  sorry

theorem binomialWordMass_total {α : Type*} [Fintype α]
    (L : ℕ) (p : ℝ) (pi : α → ℝ) (hpi : ∑ a, pi a = 1) :
    (∑ m ∈ Finset.range (L + 1),
      wordSum m (equilibriumWordMass (binomialLength L p) pi)) = 1 := by
  sorry

theorem concrete_rebirthKernel_nonneg {α : Type*} [Fintype α]
    (L : ℕ) {death p t : ℝ} (hd : 0 ≤ death) (hp : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t)
    (pi : α → ℝ) (hpi : ∀ a, 0 ≤ pi a)
    (P : α → α → ℝ) (hP : ∀ a b, 0 ≤ P a b) (x y : List α) (hx : x.length ≤ L) :
    0 ≤ rebirthKernel P (globalWeight L death p t) (surviveWeight death p t)
      (eraseWeight death p t) (equilibriumWordMass (binomialLength L p) pi) x y := by
  sorry

theorem concrete_rebirthKernel_total {α : Type*} [Fintype α]
    (L : ℕ) (death p t : ℝ) (pi : α → ℝ) (hpi : ∑ a, pi a = 1)
    (P : α → α → ℝ) (hP : ∀ a, ∑ b, P a b = 1) (x : List α) (hx : x.length ≤ L) :
    (∑ m ∈ Finset.range (L + 1), wordSum m
      (rebirthKernel P (globalWeight L death p t) (surviveWeight death p t)
        (eraseWeight death p t) (equilibriumWordMass (binomialLength L p) pi) x)) = 1 := by
  sorry

theorem thinning_shifted (L m : ℕ) (p q A D : ℝ) :
    (∑ k ∈ Finset.range (L - m + 1),
      (L.choose (m + k) : ℝ) * ((m + k).choose m : ℝ) *
        p ^ (m + k) * q ^ (L - (m + k)) * A ^ m * D ^ k) =
      (L.choose m : ℝ) * (p * A) ^ m * (q + p * D) ^ (L - m) := by
  sorry

theorem binomial_thinning (L m : ℕ) (hm : m ≤ L) (p A D : ℝ) :
    (∑ n ∈ Finset.range (L + 1),
      binomialLength L p n * (n.choose m : ℝ) * A ^ m * D ^ (n - m)) =
      (L.choose m : ℝ) * (p * A) ^ m * (1 - p + p * D) ^ (L - m) := by
  sorry

theorem binomial_thinning_eigen (L m : ℕ) (hm : m ≤ L) (p C A D : ℝ)
    (hAD : 1 - p + p * D = A * (1 - p)) :
    (∑ n ∈ Finset.range (L + 1),
      binomialLength L p n * (n.choose m : ℝ) * (C * A ^ m * D ^ (n - m))) =
      (C * A ^ L) * binomialLength L p m := by
  sorry

theorem iid_input_noRebirth_length {α β : Type*} [Fintype α]
    (π : α → ℝ) (ν : β → ℝ) (P : α → β → ℝ)
    (hπ : ∑ a : α, π a = 1) (hmap : ∀ b, ∑ a : α, π a * P a b = ν b)
    (C A D : ℝ) (n : ℕ) (y : List β) :
    wordSum n (fun x => iidWordWeight π x * noRebirthKernel P C A D x y) =
      (C * A ^ y.length * D ^ (n - y.length)) *
        (n.choose y.length : ℝ) * iidWordWeight ν y := by
  sorry

theorem iid_binomial_noRebirth_eigen {α β : Type*} [Fintype α]
    (π : α → ℝ) (ν : β → ℝ) (P : α → β → ℝ)
    (hπ : ∑ a : α, π a = 1) (hmap : ∀ b, ∑ a : α, π a * P a b = ν b)
    (L : ℕ) (p C A D : ℝ) (hAD : 1 - p + p * D = A * (1 - p))
    (y : List β) (hy : y.length ≤ L) :
    (∑ n ∈ Finset.range (L + 1), wordSum n (fun x =>
      equilibriumWordMass (binomialLength L p) π x * noRebirthKernel P C A D x y)) =
      (C * A ^ L) * equilibriumWordMass (binomialLength L p) ν y := by
  sorry

theorem wordSum_sub {α : Type*} [Fintype α] (n : ℕ) (f g : List α → ℝ) :
    wordSum n (fun x => f x - g x) = wordSum n f - wordSum n g := by
  sorry

theorem average_completion {α β : Type*} [Fintype α]
    (L : ℕ) (mass : List α → ℝ) (P : α → β → ℝ) (C A D : ℝ)
    (eta : List β → ℝ) (y : List β)
    (hnorm : (∑ n ∈ Finset.range (L + 1), wordSum n mass) = 1) :
    finiteWordAverage L mass (fun x => rebirthKernel P C A D eta x y) =
      finiteWordAverage L mass (fun x => noRebirthKernel P C A D x y) +
        eta y * (1 - finiteWordAverage L mass
          (fun x => noRebirthSurvival C A D x.length)) := by
  sorry

theorem binomial_average_survival {α : Type*} [Fintype α]
    (L : ℕ) (p C A D : ℝ) (pi : α → ℝ) (hpi : ∑ a, pi a = 1)
    (hAD : 1 - p + p * D = A * (1 - p)) :
    finiteWordAverage L (equilibriumWordMass (binomialLength L p) pi)
      (fun x => noRebirthSurvival C A D x.length) = C * A ^ L := by
  sorry

theorem newborn_cohort_survival {α : Type*} [Fintype α]
    (L : ℕ) (death t : ℝ) {p : ℝ} (hp : p ≠ 0) (hp1 : p < 1)
    (pi : α → ℝ) (hpi : ∑ a, pi a = 1) :
    finiteWordAverage L (equilibriumWordMass (binomialLength L p) pi)
      (fun x => noRebirthSurvival (globalWeight L death p t)
        (surviveWeight death p t) (eraseWeight death p t) x.length) =
      Real.exp (-death * L * t) := by
  sorry

theorem concrete_noRebirth_eigen {α : Type*} [Fintype α]
    (L : ℕ) (death t : ℝ) {p : ℝ} (hp : p ≠ 0) (hp1 : p < 1)
    (pi : α → ℝ) (hpi : ∑ a, pi a = 1)
    (P : α → α → ℝ) (hmap : ∀ b, ∑ a, pi a * P a b = pi b)
    (y : List α) (hy : y.length ≤ L) :
    finiteWordAverage L (equilibriumWordMass (binomialLength L p) pi)
      (fun x => noRebirthKernel P (globalWeight L death p t)
        (surviveWeight death p t) (eraseWeight death p t) x y) =
      Real.exp (-death * L * t) * equilibriumWordMass (binomialLength L p) pi y := by
  sorry

theorem concrete_rebirth_stationary {α : Type*} [Fintype α]
    (L : ℕ) (death t : ℝ) {p : ℝ} (hp : p ≠ 0) (hp1 : p < 1)
    (pi : α → ℝ) (hpi : ∑ a, pi a = 1)
    (P : α → α → ℝ) (hmap : ∀ b, ∑ a, pi a * P a b = pi b)
    (y : List α) (hy : y.length ≤ L) :
    finiteWordAverage L (equilibriumWordMass (binomialLength L p) pi)
      (fun x => rebirthKernel P (globalWeight L death p t)
        (surviveWeight death p t) (eraseWeight death p t)
        (equilibriumWordMass (binomialLength L p) pi) x y) =
      equilibriumWordMass (binomialLength L p) pi y := by
  sorry

end SequenceRebirthChallenge
