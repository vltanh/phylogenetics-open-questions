import TkfComposition.Main

open scoped BigOperators

namespace TkfCompositionChallenge

open TkfComposition

theorem family_backward_identity (birth μ ν β c d r z : ℝ)
    (hden : 1 - c * (r - 1) ≠ 0) :
    familyDerivative birth μ ν β c d r z =
      μ * (1 - familyPgf β c d r z) +
      ν * (meanFamilyPgf β c r - familyPgf β c d r z) +
      birth * familyPgf β c d r z * (meanFamilyPgf β c r - 1) := by
  exact TkfComposition.family_backward_identity birth μ ν β c d r z hden

theorem family_initial (r z : ℝ) : familyPgf 1 0 1 r z = z := by
  exact TkfComposition.family_initial r z

theorem family_mean {α : Type*} [Fintype α] (p z : α → ℝ)
    (hp : ∑ i, p i = 1) (β c d : ℝ)
    (hden : 1 - c * ((∑ i, p i * z i) - 1) ≠ 0) :
    (∑ i, p i * familyPgf β c d (∑ j, p j * z j) (z i)) =
      meanFamilyPgf β c (∑ j, p j * z j) := by
  exact TkfComposition.family_mean p z hp β c d hden

theorem geometric_inverse_jet (c p : ℝ) :
    Jet.mul (Jet.affine (-c) (-c * p)) (Jet.geometric c p) = Jet.unit := by
  exact TkfComposition.geometric_inverse_jet c p

theorem jet_cumulants_add (u v : Jet) :
    (Jet.mul u v).knn = u.knn + v.knn ∧
    (Jet.mul u v).knx = u.knx + v.knx ∧
    (Jet.mul u v).kxx = u.kxx + v.kxx := by
  exact TkfComposition.jet_cumulants_add u v

theorem family_jet (β c p u : ℝ) :
    (Jet.family β c p u).n = β ∧
    (Jet.family β c p u).x = u + c * p ∧
    (Jet.family β c p u).knn = c ^ 2 - h β c ^ 2 ∧
    (Jet.family β c p u).knx = c ^ 2 * p - h β c * u ∧
    (Jet.family β c p u).kxx = c ^ 2 * p ^ 2 - u ^ 2 := by
  exact TkfComposition.family_jet β c p u

theorem root_jet_moments {α : Type*} [DecidableEq α]
    (i : α) (β c p d : ℝ) (root : List α) :
    (rootJet i β c p d root).n = meanLength root.length β ∧
    (rootJet i β c p d root).x =
      meanCount root.length (countSymbol i root) β c p d ∧
    (rootJet i β c p d root).knn = secondLength root.length β c ∧
    (rootJet i β c p d root).knx =
      crossLength root.length (countSymbol i root) β c p d ∧
    (rootJet i β c p d root).kxx =
      secondCount root.length (countSymbol i root) β c p d := by
  exact TkfComposition.root_jet_moments i β c p d root

theorem mean_formula (M a β c p d : ℝ) :
    meanCount M a β c p d = M * β * p + d * (a - M * p) := by
  exact TkfComposition.mean_formula M a β c p d

theorem composition_identity (M a β c p d : ℝ) :
    crossLength M a β c p d + h β c * meanCount M a β c p d =
      M * β * c * p := by
  exact TkfComposition.composition_identity M a β c p d

theorem composition_inverse {M β c : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hc : 0 < c) (a p d : ℝ) :
    recoverComposition M β c (meanCount M a β c p d)
      (crossLength M a β c p d) = p := by
  exact TkfComposition.composition_inverse hM hβ hc a p d

theorem contrast_mean_formula (M a β c p d : ℝ) :
    contrastMean M a β c p d = d * (a - M * p) := by
  exact TkfComposition.contrast_mean_formula M a β c p d

theorem contrast_square_formula (M a β c p d : ℝ) :
    contrastSquare M a β c p d =
      d ^ 2 * (a * (1 - p) ^ 2 + (M - a) * p ^ 2) := by
  exact TkfComposition.contrast_square_formula M a β c p d

theorem contrast_quadratic (M a β c p d : ℝ) :
    M * p * (1 - p) * d ^ 2 +
      (1 - 2 * p) * contrastMean M a β c p d * d =
        contrastSquare M a β c p d := by
  exact TkfComposition.contrast_quadratic M a β c p d

theorem count_inverse {d : ℝ} (hd : 0 < d) (M a β c p : ℝ) :
    recoverCount M p (contrastMean M a β c p d) d = a := by
  exact TkfComposition.count_inverse hd M a β c p

theorem contrast_zero_iff {M a p d β c : ℝ}
    (hM : 0 < M) (had : admissible M a p d) :
    contrastSquare M a β c p d = 0 ↔ silent M a p := by
  exact TkfComposition.contrast_zero_iff hM had

theorem rate_inverse_interior {M a p d β c : ℝ}
    (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M)
    (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d) :
    positiveRoot (M * p * (1 - p))
      ((1 - 2 * p) * contrastMean M a β c p d)
      (contrastSquare M a β c p d) = d := by
  exact TkfComposition.rate_inverse_interior hM ha haM hp hp1 hd

theorem rate_inverse_zero {M a d β c : ℝ} (ha : 0 < a) (hd : 0 < d) :
    contrastSquare M a β c 0 d / contrastMean M a β c 0 d = d := by
  exact TkfComposition.rate_inverse_zero ha hd

theorem rate_inverse_one {M a d β c : ℝ} (haM : a < M) (hd : 0 < d) :
    -contrastSquare M a β c 1 d / contrastMean M a β c 1 d = d := by
  exact TkfComposition.rate_inverse_one haM hd

theorem scalar_fibres {M β c a b p q d e : ℝ}
    (hM : 0 < M) (hβ : 0 < β) (hc : 0 < c)
    (ha : admissible M a p d) (hb : admissible M b q e) :
    observable M a β c p d = observable M b β c q e ↔
      p = q ∧ a = b ∧ (d = e ∨ silent M a p) := by
  exact TkfComposition.scalar_fibres hM hβ hc ha hb

theorem alphabet_point_fibres {α : Type*} [Fintype α] [DecidableEq α]
    {M β c d e : ℝ} {p q a b : α → ℝ}
    (hM : 0 < M) (hβ : 0 < β) (hc : 0 < c)
    (ha : ∀ i, admissible M (a i) (p i) d)
    (hb : ∀ i, admissible M (b i) (q i) e)
    (hsum : ∑ i, p i = 1) :
    (∀ i, observable M (a i) β c (p i) d = observable M (b i) β c (q i) e) ↔
      p = q ∧ a = b ∧ (d = e ∨ pointMass M p a) := by
  exact TkfComposition.alphabet_point_fibres hM hβ hc ha hb hsum

theorem root_composition_inverse {α : Type*} [DecidableEq α]
    (i : α) (root : List α) {β c : ℝ}
    (hroot : 0 < root.length) (hβ : 0 < β) (hc : 0 < c) (p d : ℝ) :
    recoverComposition root.length β c
      (rootJet i β c p d root).x (rootJet i β c p d root).knx = p := by
  exact TkfComposition.root_composition_inverse i root hroot hβ hc p d

theorem root_fibres {α : Type*} [Fintype α] [DecidableEq α]
    (root root' : List α) {β c d e : ℝ} {p q : α → ℝ}
    (hlen : root.length = root'.length) (hroot : 0 < root.length)
    (hβ : 0 < β) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hsum : ∑ i, p i = 1) :
    (∀ i, rootObservable i β c (p i) d root = rootObservable i β c (q i) e root') ↔
      p = q ∧
      (fun i => (countSymbol i root : ℝ)) = (fun i => (countSymbol i root' : ℝ)) ∧
      (d = e ∨ pointMass root.length p (fun i => (countSymbol i root : ℝ))) := by
  exact TkfComposition.root_fibres root root' hlen hroot hβ hc hd he hp hq hsum

theorem substitution_inverse (μt νt : ℝ) :
    -Real.log (Real.exp (-(μt + νt))) - μt = νt := by
  exact TkfComposition.substitution_inverse μt νt

theorem silent_pgf (M : ℕ) (β c d e s w : ℝ) :
    projectedPgf 0 M β c 0 d s w = projectedPgf 0 M β c 0 e s w ∧
    projectedPgf M 0 β c 1 d s w = projectedPgf M 0 β c 1 e s w := by
  exact TkfComposition.silent_pgf M β c d e s w

theorem silent_family_pgf (β c d e r : ℝ) :
    familyPgf β c d r r = familyPgf β c e r r := by
  exact TkfComposition.silent_family_pgf β c d e r

theorem first_moment_collision (M β c : ℝ) :
    meanCount M 0 β c (1 / 2) (β / 4) =
      meanCount M 0 β c (3 / 7) (β / 8) := by
  exact TkfComposition.first_moment_collision M β c

theorem no_insertion_collision (M : ℕ) (β s w : ℝ) :
    projectedPgf 0 M β 0 (1 / 2) (β / 2) s w =
      projectedPgf 0 M β 0 (1 / 3) (β / 4) s w := by
  exact TkfComposition.no_insertion_collision M β s w

theorem empty_pgf (β c p d s w : ℝ) : projectedPgf 0 0 β c p d s w = 1 := by
  exact TkfComposition.empty_pgf β c p d s w

theorem composition_error_bound {M β c : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hc : 0 < c) (mean cross mean' cross' : ℝ) :
    |recoverComposition M β c mean' cross' -
      recoverComposition M β c mean cross| ≤
      (|cross' - cross| + |h β c| * |mean' - mean|) / (M * β * c) := by
  exact TkfComposition.composition_error_bound hM hβ hc mean cross mean' cross'

theorem length_geometric_inverse_jet (c : ℝ) :
    LengthJet.mul (LengthJet.affine (-c)) (LengthJet.geometric c) = LengthJet.unit := by
  exact TkfComposition.length_geometric_inverse_jet c

theorem length_cumulants_add (u v : LengthJet) :
    (LengthJet.mul u v).second = u.second + v.second ∧
    (LengthJet.mul u v).third = u.third + v.third := by
  exact TkfComposition.length_cumulants_add u v

theorem length_family_jet (β c : ℝ) :
    (LengthJet.family β c).n = β ∧
    (LengthJet.family β c).second = c ^ 2 - h β c ^ 2 ∧
    (LengthJet.family β c).third = 2 * (c ^ 3 + h β c ^ 3) := by
  exact TkfComposition.length_family_jet β c

theorem root_length_jet_moments (M : ℕ) (β c : ℝ) :
    (rootLengthJet β c M).n = meanLength M β ∧
    (rootLengthJet β c M).second = secondLength M β c ∧
    (rootLengthJet β c M).third = thirdLength M β c := by
  exact TkfComposition.root_length_jet_moments M β c

theorem length_discriminant {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (c : ℝ) :
    2 * thirdLength M β c / meanLength M β -
      3 * (secondLength M β c / meanLength M β) ^ 2 = β ^ 2 := by
  exact TkfComposition.length_discriminant hM hβ c

theorem length_beta_inverse {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (c : ℝ) :
    recoverLengthBeta (meanLength M β) (secondLength M β c) (thirdLength M β c) = β := by
  exact TkfComposition.length_beta_inverse hM hβ c

theorem length_c_inverse {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (c : ℝ) :
    recoverLengthC (meanLength M β) (secondLength M β c) (thirdLength M β c) = c := by
  exact TkfComposition.length_c_inverse hM hβ c

theorem ancestor_length_inverse {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (c : ℝ) :
    recoverAncestorLength (meanLength M β) (secondLength M β c) (thirdLength M β c) = M := by
  exact TkfComposition.ancestor_length_inverse hM hβ c

theorem length_fibres {M L β γ c k : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hβ : 0 < β) (hγ : 0 < γ) :
    lengthObservable M β c = lengthObservable L γ k ↔ M = L ∧ β = γ ∧ c = k := by
  exact TkfComposition.length_fibres hM hL hβ hγ

theorem indel_c_pos {birth death : ℝ} (hb : 0 < birth) : 0 < indelC birth death := by
  exact TkfComposition.indel_c_pos hb

theorem scaled_indel_inverse (birth death : ℝ) :
    recoverBirth (indelBeta birth death) (indelC birth death) = birth ∧
    recoverDeath (indelBeta birth death) (indelC birth death) = death := by
  exact TkfComposition.scaled_indel_inverse birth death

theorem critical_indel_inverse (rate : ℝ) :
    indelBeta rate rate = 1 ∧ indelC rate rate = rate ∧
    recoverBirth 1 rate = rate ∧ recoverDeath 1 rate = rate := by
  exact TkfComposition.critical_indel_inverse rate

theorem joint_root_fibres {α : Type*} [Fintype α] [DecidableEq α]
    (root root' : List α) {β γ c k d e : ℝ} {p q : α → ℝ}
    (hroot : 0 < root.length) (hroot' : 0 < root'.length)
    (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < c) (hk : 0 < k)
    (hd : 0 < d) (he : 0 < e)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hsum : ∑ i, p i = 1) :
    jointRootObservable root β c p d = jointRootObservable root' γ k q e ↔
      root.length = root'.length ∧ β = γ ∧ c = k ∧ p = q ∧
      (fun i => (countSymbol i root : ℝ)) = (fun i => (countSymbol i root' : ℝ)) ∧
      (d = e ∨ pointMass root.length p (fun i => (countSymbol i root : ℝ))) := by
  exact TkfComposition.joint_root_fibres root root' hroot hroot' hβ hγ hc hk hd he hp hq hsum

theorem all_root_fibres {α : Type*} [Fintype α] [DecidableEq α]
    (root root' : List α) {β γ c k d e : ℝ} {p q : α → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < c) (hk : 0 < k)
    (hd : 0 < d) (he : 0 < e)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hsum : ∑ i, p i = 1) :
    jointRootObservable root β c p d = jointRootObservable root' γ k q e ↔
      (root = [] ∧ root' = []) ∨
      (0 < root.length ∧ root.length = root'.length ∧ β = γ ∧ c = k ∧ p = q ∧
        (fun i => (countSymbol i root : ℝ)) = (fun i => (countSymbol i root' : ℝ)) ∧
        (d = e ∨ pointMass root.length p (fun i => (countSymbol i root : ℝ)))) := by
  exact TkfComposition.all_root_fibres root root' hβ hγ hc hk hd he hp hq hsum

theorem joint_scaled_root_fibres {α : Type*} [Fintype α] [DecidableEq α]
    (root root' : List α) (birth death substitution birth' death' substitution' : ℝ)
    (p q : α → ℝ) (hroot : 0 < root.length) (hroot' : 0 < root'.length)
    (hb : 0 < birth) (hb' : 0 < birth')
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hsum : ∑ i, p i = 1) :
    jointRootObservable root (indelBeta birth death) (indelC birth death) p
        (Real.exp (-(death + substitution))) =
      jointRootObservable root' (indelBeta birth' death') (indelC birth' death') q
        (Real.exp (-(death' + substitution'))) ↔
      root.length = root'.length ∧ birth = birth' ∧ death = death' ∧ p = q ∧
      (fun i => (countSymbol i root : ℝ)) = (fun i => (countSymbol i root' : ℝ)) ∧
      (substitution = substitution' ∨ pointMass root.length p (fun i => (countSymbol i root : ℝ))) := by
  exact TkfComposition.joint_scaled_root_fibres root root' birth death substitution birth' death' substitution' p q hroot hroot' hb hb' hp hq hsum

theorem count_family_jet (c p u : ℝ) :
    (countFamilyJet c p u).n = u + c * p ∧
    (countFamilyJet c p u).second = (c * p) ^ 2 - u ^ 2 ∧
    (countFamilyJet c p u).third = 2 * (u ^ 3 + (c * p) ^ 3) := by
  exact TkfComposition.count_family_jet c p u

theorem root_count_jet_moments {α : Type*} [DecidableEq α]
    (i : α) (β c p d : ℝ) (root : List α) :
    (rootCountJet i β c p d root).n =
      meanCount root.length (countSymbol i root) β c p d ∧
    (rootCountJet i β c p d root).second =
      secondCount root.length (countSymbol i root) β c p d ∧
    (rootCountJet i β c p d root).third =
      thirdCount root.length (countSymbol i root) β c p d := by
  exact TkfComposition.root_count_jet_moments i β c p d root

theorem no_birth_root_observable {α : Type*} [DecidableEq α]
    (i : α) (β p d : ℝ) (root : List α) :
    noBirthRootObservable i β p d root =
      noBirthObservable root.length (countSymbol i root) β p d := by
  exact TkfComposition.no_birth_root_observable i β p d root

theorem no_birth_mean (M a β p d : ℝ) :
    meanCount M a β 0 p d = M * (β - d) * p + a * d := by
  exact TkfComposition.no_birth_mean M a β p d

theorem no_birth_spread (M a β p d : ℝ) :
    noBirthSpread M (noBirthObservable M a β p d) = a * (M - a) * d ^ 2 := by
  exact TkfComposition.no_birth_spread M a β p d

theorem no_birth_skew (M a β p d : ℝ) :
    noBirthSkew M (noBirthObservable M a β p d) =
      noBirthSpread M (noBirthObservable M a β p d) * (M - 2 * a) * d := by
  exact TkfComposition.no_birth_skew M a β p d

theorem no_birth_discriminant (M a β p d : ℝ) :
    noBirthSkew M (noBirthObservable M a β p d) ^ 2 +
      4 * noBirthSpread M (noBirthObservable M a β p d) ^ 3 =
    (M * noBirthSpread M (noBirthObservable M a β p d) * d) ^ 2 := by
  exact TkfComposition.no_birth_discriminant M a β p d

theorem no_birth_spread_zero_iff {M a β p d : ℝ} (hd : 0 < d) :
    noBirthSpread M (noBirthObservable M a β p d) = 0 ↔ a = 0 ∨ a = M := by
  exact TkfComposition.no_birth_spread_zero_iff hd

theorem no_birth_spread_pos_iff {M a β p d : ℝ}
    (ha : 0 ≤ a) (haM : a ≤ M) (hd : 0 < d) :
    0 < noBirthSpread M (noBirthObservable M a β p d) ↔ 0 < a ∧ a < M := by
  exact TkfComposition.no_birth_spread_pos_iff ha haM hd

theorem no_birth_decay_inverse {M a d : ℝ}
    (hM : 0 < M) (ha : 0 < a) (haM : a < M) (hd : 0 < d) (β p : ℝ) :
    recoverNoBirthDecay M (noBirthObservable M a β p d) = d := by
  exact TkfComposition.no_birth_decay_inverse hM ha haM hd β p

theorem no_birth_count_inverse {M a d : ℝ}
    (hM : 0 < M) (ha : 0 < a) (haM : a < M) (hd : 0 < d) (β p : ℝ) :
    recoverNoBirthCount M (noBirthObservable M a β p d) = a := by
  exact TkfComposition.no_birth_count_inverse hM ha haM hd β p

theorem no_birth_composition_inverse {M a β d : ℝ}
    (hM : 0 < M) (ha : 0 < a) (haM : a < M) (hd : 0 < d)
    (hβd : β ≠ d) (p : ℝ) :
    recoverNoBirthComposition M β (noBirthObservable M a β p d) = p := by
  exact TkfComposition.no_birth_composition_inverse hM ha haM hd hβd p

theorem no_birth_no_reset (M a β p : ℝ) :
    noBirthObservable M a β p β = (a * β, -a * β ^ 2, 2 * a * β ^ 3) := by
  exact TkfComposition.no_birth_no_reset M a β p

theorem no_birth_family_pgf (β d r z : ℝ) :
    familyPgf β 0 d r z = 1 - β + (β - d) * r + d * z := by
  exact TkfComposition.no_birth_family_pgf β d r z

theorem no_birth_no_reset_pgf (a b : ℕ) (β p q s w : ℝ) :
    projectedPgf a b β 0 p β s w = projectedPgf a b β 0 q β s w := by
  exact TkfComposition.no_birth_no_reset_pgf a b β p q s w

theorem no_birth_endpoint_pgf (M : ℕ) (β p d s w : ℝ) :
    projectedPgf 0 M β 0 p d s w =
      (1 + β * s + ((β - d) * p) * w) ^ M ∧
    projectedPgf M 0 β 0 p d s w =
      (1 + β * s + ((β - d) * p + d) * w) ^ M := by
  exact TkfComposition.no_birth_endpoint_pgf M β p d s w

theorem no_birth_endpoint_cumulants {M a : ℝ} (ha : a = 0 ∨ a = M) (β p d : ℝ) :
    M * secondCount M a β 0 p d + meanCount M a β 0 p d ^ 2 = 0 ∧
    M ^ 2 * thirdCount M a β 0 p d - 2 * meanCount M a β 0 p d ^ 3 = 0 := by
  exact TkfComposition.no_birth_endpoint_cumulants ha β p d

theorem no_birth_endpoint_equal {M a b β p q d e : ℝ} (hM : 0 < M)
    (ha : a = 0 ∨ a = M) (hb : b = 0 ∨ b = M)
    (hu : meanCount M a β 0 p d = meanCount M b β 0 q e) :
    noBirthObservable M a β p d = noBirthObservable M b β q e := by
  exact TkfComposition.no_birth_endpoint_equal hM ha hb hu

theorem no_birth_fibres {M a b β p q d e : ℝ}
    (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) (hb : 0 ≤ b) (hbM : b ≤ M)
    (hd : 0 < d) (he : 0 < e) :
    noBirthObservable M a β p d = noBirthObservable M b β q e ↔
      (0 < a ∧ a < M ∧ d = e ∧ a = b ∧ (p = q ∨ d = β)) ∨
      ((a = 0 ∨ a = M) ∧ (b = 0 ∨ b = M) ∧
        meanCount M a β 0 p d = meanCount M b β 0 q e) := by
  exact TkfComposition.no_birth_fibres hM ha haM hb hbM hd he

theorem no_birth_mixed_alphabet_fibres {α : Type*} {M β d e : ℝ}
    (a b p q : α → ℝ) (hM : 0 < M)
    (ha : ∀ i, 0 ≤ a i) (haM : ∀ i, a i < M)
    (hb : ∀ i, 0 ≤ b i) (hbM : ∀ i, b i < M)
    (hinterior : ∃ i, 0 < a i) (hd : 0 < d) (he : 0 < e) :
    (∀ i, noBirthObservable M (a i) β (p i) d =
      noBirthObservable M (b i) β (q i) e) ↔
    d = e ∧ a = b ∧ (p = q ∨ d = β) := by
  exact TkfComposition.no_birth_mixed_alphabet_fibres a b p q hM ha haM hb hbM hinterior hd he

end TkfCompositionChallenge
