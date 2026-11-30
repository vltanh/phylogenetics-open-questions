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

end TkfCompositionChallenge
