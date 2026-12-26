import SequenceRebirth.Main

noncomputable section
open scoped BigOperators Classical

namespace SequenceRebirthChallenge

open SequenceRebirth

variable {α β : Type*}

theorem wordSum_zero [Fintype β] (m : ℕ) :
    wordSum m (fun _ : List β => (0 : ℝ)) = 0 := by
  exact SequenceRebirth.wordSum_zero (m := m)

theorem wordSum_add [Fintype β] (m : ℕ) (f g : List β → ℝ) :
    wordSum m (fun y => f y + g y) = wordSum m f + wordSum m g := by
  exact SequenceRebirth.wordSum_add (m := m) (f := f) (g := g)

theorem wordSum_scale [Fintype β] (m : ℕ) (c : ℝ) (f : List β → ℝ) :
    wordSum m (fun y => c * f y) = c * wordSum m f := by
  exact SequenceRebirth.wordSum_scale (m := m) (c := c) (f := f)

theorem wordSum_congr [Fintype β] (m : ℕ) (f g : List β → ℝ)
    (h : ∀ y, y.length = m → f y = g y) : wordSum m f = wordSum m g := by
  exact SequenceRebirth.wordSum_congr (m := m) (f := f) (g := g) (h := h)

theorem wordSum_nonneg [Fintype β] (m : ℕ) (f : List β → ℝ)
    (h : ∀ y, y.length = m → 0 ≤ f y) : 0 ≤ wordSum m f := by
  exact SequenceRebirth.wordSum_nonneg (m := m) (f := f) (h := h)

theorem wordSum_term_le [Fintype β] (m : ℕ) (f : List β → ℝ)
    (h : ∀ z, z.length = m → 0 ≤ f z) (y : List β) (hy : y.length = m) :
    f y ≤ wordSum m f := by
  exact SequenceRebirth.wordSum_term_le (m := m) (f := f) (h := h) (y := y) (hy := hy)

theorem subselections_length (x : List α) (m : ℕ) :
    (subselections x m).length = x.length.choose m := by
  exact SequenceRebirth.subselections_length (x := x) (m := m)

theorem subselections_member_length (x : List α) (m : ℕ) (z : List α)
    (hz : z ∈ subselections x m) : z.length = m := by
  exact SequenceRebirth.subselections_member_length (x := x) (m := m) (z := z) (hz := hz)

theorem subselections_self (x : List α) : subselections x x.length = [x] := by
  exact SequenceRebirth.subselections_self (x := x)

theorem subseqScore_nonneg (P : α → β → ℝ) (hP : ∀ a b, 0 ≤ P a b)
    (x : List α) (y : List β) : 0 ≤ subseqScore P x y := by
  exact SequenceRebirth.subseqScore_nonneg (P := P) (hP := hP) (x := x) (y := y)

theorem subseqScore_eq_selection_sum (P : α → β → ℝ)
    (x : List α) (y : List β) :
    subseqScore P x y =
      ((subselections x y.length).map (fun z => alignedEmission P z y)).sum := by
  exact SequenceRebirth.subseqScore_eq_selection_sum (P := P) (x := x) (y := y)

theorem subseqScore_zero_of_longer (P : α → β → ℝ)
    (x : List α) (y : List β) (h : x.length < y.length) : subseqScore P x y = 0 := by
  exact SequenceRebirth.subseqScore_zero_of_longer (P := P) (x := x) (y := y) (h := h)

theorem subseqScore_full_length (P : α → β → ℝ)
    (x : List α) (y : List β) (h : x.length = y.length) :
    subseqScore P x y = alignedEmission P x y := by
  exact SequenceRebirth.subseqScore_full_length (P := P) (x := x) (y := y) (h := h)

theorem alignedEmission_identity [DecidableEq α] (x y : List α) :
    alignedEmission (fun a b : α => if a = b then (1 : ℝ) else 0) x y =
      if x = y then 1 else 0 := by
  exact SequenceRebirth.alignedEmission_identity (x := x) (y := y)

theorem subseqScore_identity_full [DecidableEq α] (x y : List α)
    (h : x.length = y.length) :
    subseqScore (fun a b : α => if a = b then (1 : ℝ) else 0) x y =
      if x = y then 1 else 0 := by
  exact SequenceRebirth.subseqScore_identity_full (x := x) (y := y) (h := h)

theorem subseqScore_word_mass [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a, ∑ b : β, P a b = 1) (x : List α) (m : ℕ) :
    wordSum m (subseqScore P x) = (x.length.choose m : ℝ) := by
  exact SequenceRebirth.subseqScore_word_mass (P := P) (hP := hP) (x := x) (m := m)

theorem subseqLaw_nonneg (P : α → β → ℝ) (hP : ∀ a b, 0 ≤ P a b)
    (x : List α) (m : ℕ) (y : List β) : 0 ≤ subseqLaw P x m y := by
  exact SequenceRebirth.subseqLaw_nonneg (P := P) (hP := hP) (x := x) (m := m) (y := y)

theorem subseqLaw_word_mass [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a, ∑ b : β, P a b = 1) (x : List α) (m : ℕ) (hm : m ≤ x.length) :
    wordSum m (subseqLaw P x m) = 1 := by
  exact SequenceRebirth.subseqLaw_word_mass (P := P) (hP := hP) (x := x) (m := m) (hm := hm)

theorem subseqLaw_le_one [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b : β, P a b = 1)
    (x : List α) (m : ℕ) (hm : m ≤ x.length) (y : List β) (hy : y.length = m) :
    subseqLaw P x m y ≤ 1 := by
  exact SequenceRebirth.subseqLaw_le_one (P := P) (hP := hP) (hrow := hrow) (x := x) (m := m) (hm := hm) (y := y) (hy := hy)

theorem singleDeletions_length (x : List α) : (singleDeletions x).length = x.length := by
  exact SequenceRebirth.singleDeletions_length (x := x)

theorem list_sum_ones (x : List α) : (x.map (fun _ => (1 : ℝ))).sum = (x.length : ℝ) := by
  exact SequenceRebirth.list_sum_ones (x := x)

theorem singleDeletion_score_sum (P : α → β → ℝ) (x : List α) (y : List β) :
    ((singleDeletions x).map (fun z => subseqScore P z y)).sum =
      ((x.length : ℝ) - (y.length : ℝ)) * subseqScore P x y := by
  exact SequenceRebirth.singleDeletion_score_sum (P := P) (x := x) (y := y)

theorem killedWordKernel_length_mass [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a, ∑ b : β, P a b = 1) (R : ℕ → ℝ)
    (x : List α) (m : ℕ) (hm : m ≤ x.length) :
    wordSum m (killedWordKernel P R x) = R m := by
  exact SequenceRebirth.killedWordKernel_length_mass (P := P) (hP := hP) (R := R) (x := x) (m := m) (hm := hm)

theorem killedWordKernel_total_mass [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a, ∑ b : β, P a b = 1) (R : ℕ → ℝ) (x : List α) :
    (∑ m ∈ Finset.range (x.length + 1), wordSum m (killedWordKernel P R x)) =
      ∑ m ∈ Finset.range (x.length + 1), R m := by
  exact SequenceRebirth.killedWordKernel_total_mass (P := P) (hP := hP) (R := R) (x := x)

theorem killedWordKernel_nonneg (P : α → β → ℝ) (hP : ∀ a b, 0 ≤ P a b)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (x : List α) (y : List β) :
    0 ≤ killedWordKernel P R x y := by
  exact SequenceRebirth.killedWordKernel_nonneg (P := P) (hP := hP) (R := R) (hR := hR) (x := x) (y := y)

theorem killedWordKernel_le_length [Fintype β] (P : α → β → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) (hrow : ∀ a, ∑ b : β, P a b = 1)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (x : List α) (y : List β)
    (hy : y.length ≤ x.length) : killedWordKernel P R x y ≤ R y.length := by
  exact SequenceRebirth.killedWordKernel_le_length (P := P) (hP := hP) (hrow := hrow) (R := R) (hR := hR) (x := x) (y := y) (hy := hy)

theorem iidWordWeight_nonneg (π : β → ℝ) (hπ : ∀ b, 0 ≤ π b) (y : List β) :
    0 ≤ iidWordWeight π y := by
  exact SequenceRebirth.iidWordWeight_nonneg (π := π) (hπ := hπ) (y := y)

theorem iidWordWeight_mass [Fintype β] (π : β → ℝ) (hπ : ∑ b : β, π b = 1)
    (m : ℕ) : wordSum m (iidWordWeight π) = 1 := by
  exact SequenceRebirth.iidWordWeight_mass (π := π) (hπ := hπ) (m := m)

theorem iidWordWeight_le_one [Fintype β] (π : β → ℝ)
    (hπ : ∀ b, 0 ≤ π b) (hrow : ∑ b : β, π b = 1) (y : List β) :
    iidWordWeight π y ≤ 1 := by
  exact SequenceRebirth.iidWordWeight_le_one (π := π) (hπ := hπ) (hrow := hrow) (y := y)

theorem iid_input_subseqScore [Fintype α] (π : α → ℝ) (ν : β → ℝ)
    (P : α → β → ℝ) (hπ : ∑ a : α, π a = 1)
    (hmap : ∀ b, ∑ a : α, π a * P a b = ν b) (n : ℕ) (y : List β) :
    wordSum n (fun x => iidWordWeight π x * subseqScore P x y) =
      (n.choose y.length : ℝ) * iidWordWeight ν y := by
  exact SequenceRebirth.iid_input_subseqScore (π := π) (ν := ν) (P := P) (hπ := hπ) (hmap := hmap) (n := n) (y := y)

theorem equilibriumWordMass_length_mass [Fintype β] (p : ℕ → ℝ)
    (π : β → ℝ) (hπ : ∑ b : β, π b = 1) (m : ℕ) :
    wordSum m (equilibriumWordMass p π) = p m := by
  exact SequenceRebirth.equilibriumWordMass_length_mass (p := p) (π := π) (hπ := hπ) (m := m)

theorem equilibriumWordMass_hasSum [Fintype β] (p : ℕ → ℝ) (hp : HasSum p 1)
    (π : β → ℝ) (hπ : ∑ b : β, π b = 1) :
    HasSum (fun m => wordSum m (equilibriumWordMass p π)) 1 := by
  exact SequenceRebirth.equilibriumWordMass_hasSum (p := p) (hp := hp) (π := π) (hπ := hπ)

theorem insertionPreimages_length (b : β) (y : List β) :
    (insertionPreimages b y).length = y.length + 1 := by
  exact SequenceRebirth.insertionPreimages_length (b := b) (y := y)

theorem insertionPreimages_iid_weight (π : β → ℝ) (b : β) (y : List β) :
    ((insertionPreimages b y).map (iidWordWeight π)).sum =
      (y.length + 1 : ℝ) * π b * iidWordWeight π y := by
  exact SequenceRebirth.insertionPreimages_iid_weight (π := π) (b := b) (y := y)

theorem iidDeletionIncoming_eq [Fintype β] (death : ℝ) (p : ℕ → ℝ)
    (π : β → ℝ) (hπ : ∑ b : β, π b = 1) (y : List β) :
    iidDeletionIncoming death p π y =
      death * (y.length + 1) * p (y.length + 1) * iidWordWeight π y := by
  exact SequenceRebirth.iidDeletionIncoming_eq (death := death) (p := p) (π := π) (hπ := hπ) (y := y)

theorem iid_word_balance [Fintype β] (death kappa : ℝ) (p q : ℕ → ℝ)
    (π : β → ℝ) (hπ : ∑ b : β, π b = 1)
    (hbalance : ∀ n, death * (n + 1) * p (n + 1) - death * n * p n +
      kappa * p n - q n * p n = 0) (y : List β) :
    iidDeletionIncoming death p π y - death * y.length * equilibriumWordMass p π y +
      kappa * equilibriumWordMass p π y - q y.length * equilibriumWordMass p π y = 0 := by
  exact SequenceRebirth.iid_word_balance (death := death) (kappa := kappa) (p := p) (q := q) (π := π) (hπ := hπ) (hbalance := hbalance) (y := y)

theorem deletionDrift_partial_sum (death : ℝ) (mass : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, deletionDrift death mass n) = death * N * mass N := by
  exact SequenceRebirth.deletionDrift_partial_sum (death := death) (mass := mass) (N := N)

theorem prescribedHazard_balance {mass : ℕ → ℝ} {n : ℕ} (hm : mass n ≠ 0)
    (death kappa : ℝ) :
    deletionDrift death mass n + kappa * mass n -
      mass n * prescribedHazard death kappa mass n = 0 := by
  exact SequenceRebirth.prescribedHazard_balance (mass := mass) (n := n) (hm := hm) (death := death) (kappa := kappa)

theorem prescribedHazard_unique {mass : ℕ → ℝ} {n : ℕ} (hm : mass n ≠ 0)
    (death kappa q : ℝ) :
    deletionDrift death mass n + kappa * mass n - mass n * q = 0 ↔
      q = prescribedHazard death kappa mass n := by
  exact SequenceRebirth.prescribedHazard_unique (mass := mass) (n := n) (hm := hm) (death := death) (kappa := kappa) (q := q)

theorem zero_mass_forces_successor_zero {death : ℝ} (hd : 0 < death)
    (mass : ℕ → ℝ) (kappa q : ℝ) (n : ℕ)
    (hzero : mass n = 0)
    (hbalance : deletionDrift death mass n + kappa * mass n - mass n * q = 0) :
    mass (n + 1) = 0 := by
  exact SequenceRebirth.zero_mass_forces_successor_zero (death := death) (hd := hd) (mass := mass) (kappa := kappa) (q := q) (n := n) (hzero := hzero) (hbalance := hbalance)

theorem terminal_rate_lower_bound {death kappa : ℝ} (mass q : ℕ → ℝ) (M : ℕ)
    (hpos : 0 < mass M) (htop : mass (M + 1) = 0) (hq : 0 ≤ q M)
    (hbalance : deletionDrift death mass M + kappa * mass M - mass M * q M = 0) :
    death * M ≤ kappa := by
  exact SequenceRebirth.terminal_rate_lower_bound (death := death) (kappa := kappa) (mass := mass) (q := q) (M := M) (hpos := hpos) (htop := htop) (hq := hq) (hbalance := hbalance)

theorem prescribedHazard_nonneg {death kappa : ℝ} (hd : 0 ≤ death)
    (mass : ℕ → ℝ) (hm : ∀ n, 0 ≤ mass n) (M n : ℕ)
    (hn : n ≤ M) (hk : death * M ≤ kappa) :
    0 ≤ prescribedHazard death kappa mass n := by
  exact SequenceRebirth.prescribedHazard_nonneg (death := death) (kappa := kappa) (hd := hd) (mass := mass) (hm := hm) (M := M) (n := n) (hn := hn) (hk := hk)

theorem finite_target_feasibility {death : ℝ} (hd : 0 < death)
    (mass : ℕ → ℝ) (hm : ∀ n, 0 ≤ mass n) (L : ℕ)
    (htop : mass (L + 1) = 0) :
    (∃ kappa : ℝ, ∃ q : ℕ → ℝ, 0 ≤ kappa ∧
      (∀ n ≤ L, 0 ≤ q n) ∧
      (∀ n ≤ L, deletionDrift death mass n + kappa * mass n - mass n * q n = 0)) ↔
    (∀ n < L, mass n = 0 → mass (n + 1) = 0) := by
  exact SequenceRebirth.finite_target_feasibility (death := death) (hd := hd) (mass := mass) (hm := hm) (L := L) (htop := htop)

theorem finite_rate_fibre {death kappa : ℝ} (hd : 0 < death)
    (mass : ℕ → ℝ) (hm : ∀ n, 0 ≤ mass n) (M : ℕ)
    (hpos : ∀ n ≤ M, 0 < mass n) (htop : mass (M + 1) = 0) :
    (∃ q : ℕ → ℝ, (∀ n ≤ M, 0 ≤ q n) ∧
      (∀ n ≤ M, deletionDrift death mass n + kappa * mass n - mass n * q n = 0)) ↔
      death * M ≤ kappa := by
  exact SequenceRebirth.finite_rate_fibre (death := death) (kappa := kappa) (hd := hd) (mass := mass) (hm := hm) (M := M) (hpos := hpos) (htop := htop)

theorem mean_rebirth_rate (death kappa : ℝ) (mass q : ℕ → ℝ) (L : ℕ)
    (htop : mass (L + 1) = 0)
    (hnorm : ∑ n ∈ Finset.range (L + 1), mass n = 1)
    (hbalance : ∀ n ≤ L,
      deletionDrift death mass n + kappa * mass n - mass n * q n = 0) :
    (∑ n ∈ Finset.range (L + 1), mass n * q n) = kappa := by
  exact SequenceRebirth.mean_rebirth_rate (death := death) (kappa := kappa) (mass := mass) (q := q) (L := L) (htop := htop) (hnorm := hnorm) (hbalance := hbalance)

theorem constant_clock_obstruction {death : ℝ} (hd : 0 < death)
    (mass : ℕ → ℝ) (kappa : ℝ) (L : ℕ)
    (hbalance : ∀ n ≤ L,
      deletionDrift death mass n + kappa * mass n - mass n * kappa = 0) :
    ∀ n ≤ L, 0 < n → mass n = 0 := by
  exact SequenceRebirth.constant_clock_obstruction (death := death) (hd := hd) (mass := mass) (kappa := kappa) (L := L) (hbalance := hbalance)

theorem binomialLength_nonneg (L n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomialLength L p n := by
  exact SequenceRebirth.binomialLength_nonneg (L := L) (n := n) (p := p) (hp := hp) (hp1 := hp1)

theorem binomialLength_pos (L n : ℕ) (hn : n ≤ L) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : 0 < binomialLength L p n := by
  exact SequenceRebirth.binomialLength_pos (L := L) (n := n) (hn := hn) (p := p) (hp := hp) (hp1 := hp1)

theorem binomialLength_zero_above (L n : ℕ) (hn : L < n) (p : ℝ) :
    binomialLength L p n = 0 := by
  exact SequenceRebirth.binomialLength_zero_above (L := L) (n := n) (hn := hn) (p := p)

theorem binomialLength_sum (L : ℕ) (p : ℝ) :
    (∑ n ∈ Finset.range (L + 1), binomialLength L p n) = 1 := by
  exact SequenceRebirth.binomialLength_sum (L := L) (p := p)

theorem binomialLength_successor (L n : ℕ) (hn : n ≤ L) (p : ℝ) :
    ((n : ℝ) + 1) * (1 - p) * binomialLength L p (n + 1) =
      ((L : ℝ) - n) * p * binomialLength L p n := by
  exact SequenceRebirth.binomialLength_successor (L := L) (n := n) (hn := hn) (p := p)

theorem binomialHazard_nonneg (L n : ℕ) (hn : n ≤ L)
    {death p : ℝ} (hd : 0 ≤ death) (hp1 : p < 1) :
    0 ≤ binomialHazard L death p n := by
  exact SequenceRebirth.binomialHazard_nonneg (L := L) (n := n) (hn := hn) (death := death) (p := p) (hd := hd) (hp1 := hp1)

theorem binomial_stationary_balance (L n : ℕ) (hn : n ≤ L)
    (death : ℝ) {p : ℝ} (hp1 : p < 1) :
    deletionDrift death (binomialLength L p) n + death * L * binomialLength L p n -
      binomialLength L p n * binomialHazard L death p n = 0 := by
  exact SequenceRebirth.binomial_stationary_balance (L := L) (n := n) (hn := hn) (death := death) (p := p) (hp1 := hp1)

theorem binomial_mean_hazard (L : ℕ) (death : ℝ) {p : ℝ} (hp1 : p < 1) :
    (∑ n ∈ Finset.range (L + 1),
      binomialLength L p n * binomialHazard L death p n) = death * L := by
  exact SequenceRebirth.binomial_mean_hazard (L := L) (death := death) (p := p) (hp1 := hp1)

theorem exponent_hazard_identity (L n : ℕ) (death : ℝ) {p : ℝ} (hp : p ≠ 1) :
    death * n + binomialHazard L death p n =
      globalExponent L death p - growthExponent death p * n := by
  exact SequenceRebirth.exponent_hazard_identity (L := L) (n := n) (death := death) (p := p) (hp := hp)

theorem weights_initial (L : ℕ) (death p : ℝ) :
    surviveWeight death p 0 = 1 ∧ eraseWeight death p 0 = 0 ∧
      globalWeight L death p 0 = 1 := by
  exact SequenceRebirth.weights_initial (L := L) (death := death) (p := p)

theorem weights_nonneg (L : ℕ) {death p t : ℝ}
    (hd : 0 ≤ death) (hp : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    0 < globalWeight L death p t ∧ 0 < surviveWeight death p t ∧
      0 ≤ eraseWeight death p t := by
  exact SequenceRebirth.weights_nonneg (L := L) (death := death) (p := p) (t := t) (hd := hd) (hp := hp) (hp1 := hp1) (ht := ht)

theorem erase_survive_relation {death p t : ℝ} (hp : p ≠ 0) :
    p * eraseWeight death p t = (1 - p) * (surviveWeight death p t - 1) := by
  exact SequenceRebirth.erase_survive_relation (death := death) (p := p) (t := t) (hp := hp)

theorem newborn_transform {death p t z : ℝ} (hp : p ≠ 0) :
    (1 - p) + p * (eraseWeight death p t + surviveWeight death p t * z) =
      surviveWeight death p t * ((1 - p) + p * z) := by
  exact SequenceRebirth.newborn_transform (death := death) (p := p) (t := t) (z := z) (hp := hp)

theorem surviveWeight_add (death p s t : ℝ) :
    surviveWeight death p (s + t) = surviveWeight death p s * surviveWeight death p t := by
  exact SequenceRebirth.surviveWeight_add (death := death) (p := p) (s := s) (t := t)

theorem eraseWeight_add {death p s t : ℝ} (hp : p ≠ 0) :
    eraseWeight death p (s + t) = eraseWeight death p s +
      surviveWeight death p s * eraseWeight death p t := by
  exact SequenceRebirth.eraseWeight_add (death := death) (p := p) (s := s) (t := t) (hp := hp)

theorem globalWeight_add (L : ℕ) (death p s t : ℝ) :
    globalWeight L death p (s + t) = globalWeight L death p s * globalWeight L death p t := by
  exact SequenceRebirth.globalWeight_add (L := L) (death := death) (p := p) (s := s) (t := t)

theorem equilibrium_decay (L : ℕ) (death t : ℝ) {p : ℝ} (hp1 : p < 1) :
    globalWeight L death p t * surviveWeight death p t ^ L =
      Real.exp (-death * L * t) := by
  exact SequenceRebirth.equilibrium_decay (L := L) (death := death) (t := t) (p := p) (hp1 := hp1)

theorem per_site_weight_bound {death p t : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    surviveWeight death p t + eraseWeight death p t ≤
      Real.exp (death * t / (1 - p)) := by
  exact SequenceRebirth.per_site_weight_bound (death := death) (p := p) (t := t) (hp := hp) (hp1 := hp1)

theorem noRebirthSurvival_le_one (L n : ℕ) (hn : n ≤ L)
    {death p t : ℝ} (hd : 0 ≤ death) (hp : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    noRebirthSurvival (globalWeight L death p t) (surviveWeight death p t)
      (eraseWeight death p t) n ≤ 1 := by
  exact SequenceRebirth.noRebirthSurvival_le_one (L := L) (n := n) (hn := hn) (death := death) (p := p) (t := t) (hd := hd) (hp := hp) (hp1 := hp1) (ht := ht)

theorem binomialLength_pgf (L : ℕ) (p z : ℝ) :
    (∑ n ∈ Finset.range (L + 1), binomialLength L p n * z ^ n) =
      ((1 - p) + p * z) ^ L := by
  exact SequenceRebirth.binomialLength_pgf (L := L) (p := p) (z := z)

theorem positive_length_flow_asymmetry (L : ℕ) (hL : 2 ≤ L)
    {death p : ℝ} (hd : 0 < death) (hp : 0 < p) (hp1 : p < 1) :
    binomialLength L p L * lengthEventRate L death p L 0 <
      binomialLength L p 0 * lengthEventRate L death p 0 L := by
  exact SequenceRebirth.positive_length_flow_asymmetry (L := L) (hL := hL) (death := death) (p := p) (hd := hd) (hp := hp) (hp1 := hp1)

theorem surviveWeight_derivative (death p t : ℝ) :
    HasDerivAt (surviveWeight death p)
      (growthExponent death p * surviveWeight death p t) t := by
  exact SequenceRebirth.surviveWeight_derivative (death := death) (p := p) (t := t)

theorem globalWeight_derivative (L : ℕ) (death p t : ℝ) :
    HasDerivAt (globalWeight L death p)
      (-globalExponent L death p * globalWeight L death p t) t := by
  exact SequenceRebirth.globalWeight_derivative (L := L) (death := death) (p := p) (t := t)

theorem eraseWeight_derivative {death p t : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) :
    HasDerivAt (eraseWeight death p) (death * surviveWeight death p t) t := by
  exact SequenceRebirth.eraseWeight_derivative (death := death) (p := p) (t := t) (hp := hp) (hp1 := hp1)

theorem single_site_generator_identity {death p t : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) :
    death * surviveWeight death p t =
      death + growthExponent death p * eraseWeight death p t := by
  exact SequenceRebirth.single_site_generator_identity (death := death) (p := p) (t := t) (hp := hp) (hp1 := hp1)

theorem surviving_prefactor (L m : ℕ) (death p t : ℝ) :
    globalWeight L death p t * surviveWeight death p t ^ m =
      Real.exp ((-globalExponent L death p + growthExponent death p * m) * t) := by
  exact SequenceRebirth.surviving_prefactor (L := L) (m := m) (death := death) (p := p) (t := t)

theorem surviving_prefactor_derivative (L m : ℕ) (death p t : ℝ) :
    HasDerivAt (fun s => globalWeight L death p s * surviveWeight death p s ^ m)
      ((-globalExponent L death p + growthExponent death p * m) *
        (globalWeight L death p t * surviveWeight death p t ^ m)) t := by
  exact SequenceRebirth.surviving_prefactor_derivative (L := L) (m := m) (death := death) (p := p) (t := t)

theorem deleted_coefficient_derivative (L m k : ℕ) {death p t : ℝ}
    (hp : p ≠ 0) (hp1 : p ≠ 1) :
    HasDerivAt (fun s => globalWeight L death p s * surviveWeight death p s ^ m *
      eraseWeight death p s ^ (k + 1))
      ((-globalExponent L death p + growthExponent death p * (m + k + 1)) *
        (globalWeight L death p t * surviveWeight death p t ^ m *
          eraseWeight death p t ^ (k + 1)) +
       death * (k + 1) *
        (globalWeight L death p t * surviveWeight death p t ^ m * eraseWeight death p t ^ k)) t := by
  exact SequenceRebirth.deleted_coefficient_derivative (L := L) (m := m) (k := k) (death := death) (p := p) (t := t) (hp := hp) (hp1 := hp1)

theorem subsetWeight_initial (n m : ℕ) :
    subsetWeight 1 1 0 n m = if n = m then 1 else 0 := by
  exact SequenceRebirth.subsetWeight_initial (n := n) (m := m)

theorem noRebirthKernel_initial {α : Type*} [DecidableEq α] (x y : List α) :
    noRebirthKernel (fun a b : α => if a = b then (1 : ℝ) else 0) 1 1 0 x y =
      if x = y then 1 else 0 := by
  exact SequenceRebirth.noRebirthKernel_initial (α := α) (x := x) (y := y)

theorem rebirthKernel_initial {α : Type*} [DecidableEq α]
    (eta : List α → ℝ) (x y : List α) :
    rebirthKernel (fun a b : α => if a = b then (1 : ℝ) else 0) 1 1 0 eta x y =
      if x = y then 1 else 0 := by
  exact SequenceRebirth.rebirthKernel_initial (α := α) (eta := eta) (x := x) (y := y)

theorem concrete_rebirthKernel_initial {α : Type*} [DecidableEq α]
    (L : ℕ) (death p : ℝ) (eta : List α → ℝ) (x y : List α) :
    rebirthKernel (fun a b : α => if a = b then (1 : ℝ) else 0)
      (globalWeight L death p 0) (surviveWeight death p 0)
      (eraseWeight death p 0) eta x y = if x = y then 1 else 0 := by
  exact SequenceRebirth.concrete_rebirthKernel_initial (α := α) (L := L) (death := death) (p := p) (eta := eta) (x := x) (y := y)

theorem subsetWeight_nonneg {C A D : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (n m : ℕ) : 0 ≤ subsetWeight C A D n m := by
  exact SequenceRebirth.subsetWeight_nonneg (C := C) (A := A) (D := D) (hC := hC) (hA := hA) (hD := hD) (n := n) (m := m)

theorem subsetWeight_total (C A D : ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), subsetWeight C A D n m * (n.choose m : ℝ)) =
      noRebirthSurvival C A D n := by
  exact SequenceRebirth.subsetWeight_total (C := C) (A := A) (D := D) (n := n)

theorem noRebirthKernel_length_mass {α β : Type*} [Fintype β]
    (P : α → β → ℝ) (hP : ∀ a, ∑ b : β, P a b = 1)
    (C A D : ℝ) (x : List α) (m : ℕ) :
    wordSum m (noRebirthKernel P C A D x) =
      subsetWeight C A D x.length m * (x.length.choose m : ℝ) := by
  exact SequenceRebirth.noRebirthKernel_length_mass (α := α) (β := β) (P := P) (hP := hP) (C := C) (A := A) (D := D) (x := x) (m := m)

theorem noRebirthKernel_total {α β : Type*} [Fintype β]
    (P : α → β → ℝ) (hP : ∀ a, ∑ b : β, P a b = 1)
    (C A D : ℝ) (x : List α) (L : ℕ) (hx : x.length ≤ L) :
    (∑ m ∈ Finset.range (L + 1), wordSum m (noRebirthKernel P C A D x)) =
      noRebirthSurvival C A D x.length := by
  exact SequenceRebirth.noRebirthKernel_total (α := α) (β := β) (P := P) (hP := hP) (C := C) (A := A) (D := D) (x := x) (L := L) (hx := hx)

theorem noRebirthKernel_nonneg {α β : Type*} (P : α → β → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) {C A D : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (x : List α) (y : List β) :
    0 ≤ noRebirthKernel P C A D x y := by
  exact SequenceRebirth.noRebirthKernel_nonneg (α := α) (β := β) (P := P) (hP := hP) (C := C) (A := A) (D := D) (hC := hC) (hA := hA) (hD := hD) (x := x) (y := y)

theorem rebirthKernel_nonneg {α β : Type*} (P : α → β → ℝ)
    (hP : ∀ a b, 0 ≤ P a b) {C A D : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (eta : List β → ℝ) (heta : ∀ y, 0 ≤ eta y) (x : List α)
    (hsurvive : noRebirthSurvival C A D x.length ≤ 1) (y : List β) :
    0 ≤ rebirthKernel P C A D eta x y := by
  exact SequenceRebirth.rebirthKernel_nonneg (α := α) (β := β) (P := P) (hP := hP) (C := C) (A := A) (D := D) (hC := hC) (hA := hA) (hD := hD) (eta := eta) (heta := heta) (x := x) (hsurvive := hsurvive) (y := y)

theorem rebirthKernel_total {α β : Type*} [Fintype β]
    (P : α → β → ℝ) (hP : ∀ a, ∑ b : β, P a b = 1)
    (C A D : ℝ) (eta : List β → ℝ) (L : ℕ)
    (heta : (∑ m ∈ Finset.range (L + 1), wordSum m eta) = 1)
    (x : List α) (hx : x.length ≤ L) :
    (∑ m ∈ Finset.range (L + 1), wordSum m (rebirthKernel P C A D eta x)) = 1 := by
  exact SequenceRebirth.rebirthKernel_total (α := α) (β := β) (P := P) (hP := hP) (C := C) (A := A) (D := D) (eta := eta) (L := L) (heta := heta) (x := x) (hx := hx)

theorem binomialWordMass_total {α : Type*} [Fintype α]
    (L : ℕ) (p : ℝ) (pi : α → ℝ) (hpi : ∑ a, pi a = 1) :
    (∑ m ∈ Finset.range (L + 1),
      wordSum m (equilibriumWordMass (binomialLength L p) pi)) = 1 := by
  exact SequenceRebirth.binomialWordMass_total (α := α) (L := L) (p := p) (pi := pi) (hpi := hpi)

theorem concrete_rebirthKernel_nonneg {α : Type*} [Fintype α]
    (L : ℕ) {death p t : ℝ} (hd : 0 ≤ death) (hp : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t)
    (pi : α → ℝ) (hpi : ∀ a, 0 ≤ pi a)
    (P : α → α → ℝ) (hP : ∀ a b, 0 ≤ P a b) (x y : List α) (hx : x.length ≤ L) :
    0 ≤ rebirthKernel P (globalWeight L death p t) (surviveWeight death p t)
      (eraseWeight death p t) (equilibriumWordMass (binomialLength L p) pi) x y := by
  exact SequenceRebirth.concrete_rebirthKernel_nonneg (α := α) (L := L) (death := death) (p := p) (t := t) (hd := hd) (hp := hp) (hp1 := hp1) (ht := ht) (pi := pi) (hpi := hpi) (P := P) (hP := hP) (x := x) (y := y) (hx := hx)

theorem concrete_rebirthKernel_total {α : Type*} [Fintype α]
    (L : ℕ) (death p t : ℝ) (pi : α → ℝ) (hpi : ∑ a, pi a = 1)
    (P : α → α → ℝ) (hP : ∀ a, ∑ b, P a b = 1) (x : List α) (hx : x.length ≤ L) :
    (∑ m ∈ Finset.range (L + 1), wordSum m
      (rebirthKernel P (globalWeight L death p t) (surviveWeight death p t)
        (eraseWeight death p t) (equilibriumWordMass (binomialLength L p) pi) x)) = 1 := by
  exact SequenceRebirth.concrete_rebirthKernel_total (α := α) (L := L) (death := death) (p := p) (t := t) (pi := pi) (hpi := hpi) (P := P) (hP := hP) (x := x) (hx := hx)

theorem thinning_shifted (L m : ℕ) (p q A D : ℝ) :
    (∑ k ∈ Finset.range (L - m + 1),
      (L.choose (m + k) : ℝ) * ((m + k).choose m : ℝ) *
        p ^ (m + k) * q ^ (L - (m + k)) * A ^ m * D ^ k) =
      (L.choose m : ℝ) * (p * A) ^ m * (q + p * D) ^ (L - m) := by
  exact SequenceRebirth.thinning_shifted (L := L) (m := m) (p := p) (q := q) (A := A) (D := D)

theorem binomial_thinning (L m : ℕ) (hm : m ≤ L) (p A D : ℝ) :
    (∑ n ∈ Finset.range (L + 1),
      binomialLength L p n * (n.choose m : ℝ) * A ^ m * D ^ (n - m)) =
      (L.choose m : ℝ) * (p * A) ^ m * (1 - p + p * D) ^ (L - m) := by
  exact SequenceRebirth.binomial_thinning (L := L) (m := m) (hm := hm) (p := p) (A := A) (D := D)

theorem binomial_thinning_eigen (L m : ℕ) (hm : m ≤ L) (p C A D : ℝ)
    (hAD : 1 - p + p * D = A * (1 - p)) :
    (∑ n ∈ Finset.range (L + 1),
      binomialLength L p n * (n.choose m : ℝ) * (C * A ^ m * D ^ (n - m))) =
      (C * A ^ L) * binomialLength L p m := by
  exact SequenceRebirth.binomial_thinning_eigen (L := L) (m := m) (hm := hm) (p := p) (C := C) (A := A) (D := D) (hAD := hAD)

theorem iid_input_noRebirth_length {α β : Type*} [Fintype α]
    (π : α → ℝ) (ν : β → ℝ) (P : α → β → ℝ)
    (hπ : ∑ a : α, π a = 1) (hmap : ∀ b, ∑ a : α, π a * P a b = ν b)
    (C A D : ℝ) (n : ℕ) (y : List β) :
    wordSum n (fun x => iidWordWeight π x * noRebirthKernel P C A D x y) =
      (C * A ^ y.length * D ^ (n - y.length)) *
        (n.choose y.length : ℝ) * iidWordWeight ν y := by
  exact SequenceRebirth.iid_input_noRebirth_length (α := α) (β := β) (π := π) (ν := ν) (P := P) (hπ := hπ) (hmap := hmap) (C := C) (A := A) (D := D) (n := n) (y := y)

theorem iid_binomial_noRebirth_eigen {α β : Type*} [Fintype α]
    (π : α → ℝ) (ν : β → ℝ) (P : α → β → ℝ)
    (hπ : ∑ a : α, π a = 1) (hmap : ∀ b, ∑ a : α, π a * P a b = ν b)
    (L : ℕ) (p C A D : ℝ) (hAD : 1 - p + p * D = A * (1 - p))
    (y : List β) (hy : y.length ≤ L) :
    (∑ n ∈ Finset.range (L + 1), wordSum n (fun x =>
      equilibriumWordMass (binomialLength L p) π x * noRebirthKernel P C A D x y)) =
      (C * A ^ L) * equilibriumWordMass (binomialLength L p) ν y := by
  exact SequenceRebirth.iid_binomial_noRebirth_eigen (α := α) (β := β) (π := π) (ν := ν) (P := P) (hπ := hπ) (hmap := hmap) (L := L) (p := p) (C := C) (A := A) (D := D) (hAD := hAD) (y := y) (hy := hy)

theorem wordSum_sub {α : Type*} [Fintype α] (n : ℕ) (f g : List α → ℝ) :
    wordSum n (fun x => f x - g x) = wordSum n f - wordSum n g := by
  exact SequenceRebirth.wordSum_sub (α := α) (n := n) (f := f) (g := g)

theorem average_completion {α β : Type*} [Fintype α]
    (L : ℕ) (mass : List α → ℝ) (P : α → β → ℝ) (C A D : ℝ)
    (eta : List β → ℝ) (y : List β)
    (hnorm : (∑ n ∈ Finset.range (L + 1), wordSum n mass) = 1) :
    finiteWordAverage L mass (fun x => rebirthKernel P C A D eta x y) =
      finiteWordAverage L mass (fun x => noRebirthKernel P C A D x y) +
        eta y * (1 - finiteWordAverage L mass
          (fun x => noRebirthSurvival C A D x.length)) := by
  exact SequenceRebirth.average_completion (α := α) (β := β) (L := L) (mass := mass) (P := P) (C := C) (A := A) (D := D) (eta := eta) (y := y) (hnorm := hnorm)

theorem binomial_average_survival {α : Type*} [Fintype α]
    (L : ℕ) (p C A D : ℝ) (pi : α → ℝ) (hpi : ∑ a, pi a = 1)
    (hAD : 1 - p + p * D = A * (1 - p)) :
    finiteWordAverage L (equilibriumWordMass (binomialLength L p) pi)
      (fun x => noRebirthSurvival C A D x.length) = C * A ^ L := by
  exact SequenceRebirth.binomial_average_survival (α := α) (L := L) (p := p) (C := C) (A := A) (D := D) (pi := pi) (hpi := hpi) (hAD := hAD)

theorem newborn_cohort_survival {α : Type*} [Fintype α]
    (L : ℕ) (death t : ℝ) {p : ℝ} (hp : p ≠ 0) (hp1 : p < 1)
    (pi : α → ℝ) (hpi : ∑ a, pi a = 1) :
    finiteWordAverage L (equilibriumWordMass (binomialLength L p) pi)
      (fun x => noRebirthSurvival (globalWeight L death p t)
        (surviveWeight death p t) (eraseWeight death p t) x.length) =
      Real.exp (-death * L * t) := by
  exact SequenceRebirth.newborn_cohort_survival (α := α) (L := L) (death := death) (t := t) (p := p) (hp := hp) (hp1 := hp1) (pi := pi) (hpi := hpi)

theorem concrete_noRebirth_eigen {α : Type*} [Fintype α]
    (L : ℕ) (death t : ℝ) {p : ℝ} (hp : p ≠ 0) (hp1 : p < 1)
    (pi : α → ℝ) (hpi : ∑ a, pi a = 1)
    (P : α → α → ℝ) (hmap : ∀ b, ∑ a, pi a * P a b = pi b)
    (y : List α) (hy : y.length ≤ L) :
    finiteWordAverage L (equilibriumWordMass (binomialLength L p) pi)
      (fun x => noRebirthKernel P (globalWeight L death p t)
        (surviveWeight death p t) (eraseWeight death p t) x y) =
      Real.exp (-death * L * t) * equilibriumWordMass (binomialLength L p) pi y := by
  exact SequenceRebirth.concrete_noRebirth_eigen (α := α) (L := L) (death := death) (t := t) (p := p) (hp := hp) (hp1 := hp1) (pi := pi) (hpi := hpi) (P := P) (hmap := hmap) (y := y) (hy := hy)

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
  exact SequenceRebirth.concrete_rebirth_stationary (α := α) (L := L) (death := death) (t := t) (p := p) (hp := hp) (hp1 := hp1) (pi := pi) (hpi := hpi) (P := P) (hmap := hmap) (y := y) (hy := hy)

end SequenceRebirthChallenge
