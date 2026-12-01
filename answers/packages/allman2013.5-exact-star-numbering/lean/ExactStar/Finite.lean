module

public import ExactStar.RationalCertificates

/-! Finite UPGMA computation and continuous-numbering cell proof.
No probability/risk formula is assumed as a theorem: the coefficient tables are
reduced from the literal tree definitions and two uniform choices.
-/

@[expose] public section
noncomputable section
namespace ExactStar
open scoped BigOperators

-- Refine the seven output cells at every possible root of a comparison.
def InFineCell (r : Fin 13) (a : ℝ) : Prop :=
  ![a = 0, 0 < a ∧ a < 1/4, a = 1/4, 1/4 < a ∧ a < 1/3,
    a = 1/3, 1/3 < a ∧ a < 1/2, a = 1/2, 1/2 < a ∧ a < 2/3,
    a = 2/3, 2/3 < a ∧ a < 3/4, a = 3/4, 3/4 < a ∧ a < 1, a = 1] r

def fineRepresentative : Fin 13 → ℝ :=
  ![0, 1/8, 1/4, 7/24, 1/3, 5/12, 1/2, 7/12, 2/3, 17/24, 3/4, 7/8, 1]

def coarseCell : Fin 13 → Fin 7 := ![0, 1, 1, 1, 1, 1, 2, 3, 4, 5, 5, 5, 6]

set_option maxHeartbeats 0 in
/-- Every comparison has integer coefficients in [-4,4]. There are no omitted roots. -/
theorem bounded_affine_sign (r : Fin 13) (a : ℝ) (ha : InFineCell r a)
    (c s : ℤ) (hc0 : -4 ≤ c) (hc1 : c ≤ 4) (hs0 : -4 ≤ s) (hs1 : s ≤ 4) :
    ((c : ℝ) + (s : ℝ)*a ≤ 0 ↔
      (c : ℝ) + (s : ℝ)*fineRepresentative r ≤ 0) := by
  fin_cases r <;> norm_num [InFineCell, fineRepresentative] at ha ⊢
  all_goals try rcases ha with ⟨hl, hu⟩
  all_goals interval_cases c <;> interval_cases s <;> norm_num at *
  all_goals first | (constructor <;> intro h <;> linarith) | linarith

/-- Minimum probabilities depend only on the pairwise weak-order relations. -/
theorem minimumMass_order {n : ℕ} (d e : Fin n → ℝ)
    (h : ∀ i j, d i ≤ d j ↔ e i ≤ e j) (i : Fin n) :
    minimumMass d i = minimumMass e i := by
  have heq : ∀ j k, d j = d k ↔ e j = e k := by
    intro j k
    constructor
    · intro he
      exact le_antisymm ((h j k).mp (le_of_eq he))
        ((h k j).mp (le_of_eq he.symm))
    · intro he
      exact le_antisymm ((h j k).mpr (le_of_eq he))
        ((h k j).mpr (le_of_eq he.symm))
  have hmin : (∀ j, d i ≤ d j) ↔ (∀ j, e i ≤ e j) := by
    exact forall_congr' (fun j => h i j)
  unfold minimumMass
  simp_rw [hmin, heq]

theorem affine_minimum_stable {n : ℕ} (r : Fin 13) (a : ℝ)
    (ha : InFineCell r a) (c s : Fin n → ℤ)
    (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 4) (hs : ∀ j, 0 ≤ s j ∧ s j ≤ 4)
    (i : Fin n) :
    minimumMass (fun j => (c j : ℝ) + (s j : ℝ)*a) i =
      minimumMass (fun j => (c j : ℝ) + (s j : ℝ)*fineRepresentative r) i := by
  apply minimumMass_order
  intro j k
  obtain ⟨hcj0, hcj1⟩ := hc j
  obtain ⟨hck0, hck1⟩ := hc k
  obtain ⟨hsj0, hsj1⟩ := hs j
  obtain ⟨hsk0, hsk1⟩ := hs k
  have hsign := bounded_affine_sign r a ha (c j-c k) (s j-s k)
    (by omega) (by omega) (by omega) (by omega)
  push_cast at hsign
  constructor
  · intro h
    have hz : (c j : ℝ) - c k + ((s j : ℝ)-s k)*a ≤ 0 := by nlinarith
    have := hsign.mp hz
    nlinarith
  · intro h
    have hz : (c j : ℝ) - c k + ((s j : ℝ)-s k)*fineRepresentative r ≤ 0 := by
      nlinarith
    have := hsign.mpr hz
    nlinarith

def rootCoefficient (t : Fin 15) (p : Fin 6) : ℤ :=
  if mrcaDepth (quartet t) (leafPair p).1 (leafPair p).2 = 0 then 1 else 0

def shallowCoefficient (t : Fin 15) (p : Fin 6) : ℤ :=
  if mrcaDepth (quartet t) (leafPair p).1 (leafPair p).2 = 1 then 1 else 0

theorem coefficient_bounds (t : Fin 15) (p : Fin 6) :
    (0 ≤ rootCoefficient t p ∧ rootCoefficient t p ≤ 1) ∧
    (0 ≤ shallowCoefficient t p ∧ shallowCoefficient t p ≤ 1) := by
  simp only [rootCoefficient, shallowCoefficient]
  split_ifs <;> norm_num

theorem rankDistance_affine (a : ℝ) (t : Fin 15) (p : Fin 6) :
    rankDistance a t p = (rootCoefficient t p : ℝ) + (shallowCoefficient t p : ℝ)*a := by
  unfold rankDistance rootCoefficient shallowCoefficient
  generalize mrcaDepth (quartet t) (leafPair p).1 (leafPair p).2 = k
  cases k with
  | zero => norm_num
  | succ k =>
    cases k with
    | zero => norm_num
    | succ k => norm_num

def profileConstant (i j : Fin 15) (p : Fin 6) : ℤ :=
  rootCoefficient i p + rootCoefficient j p

def profileSlope (i j : Fin 15) (p : Fin 6) : ℤ :=
  shallowCoefficient i p + shallowCoefficient j p

theorem profile_bounds (i j : Fin 15) (p : Fin 6) :
    (0 ≤ profileConstant i j p ∧ profileConstant i j p ≤ 2) ∧
    (0 ≤ profileSlope i j p ∧ profileSlope i j p ≤ 2) := by
  have hi := coefficient_bounds i p
  have hj := coefficient_bounds j p
  dsimp [profileConstant, profileSlope]
  omega

theorem profile_affine (a : ℝ) (i j : Fin 15) (p : Fin 6) :
    profileTwo a i j p = (profileConstant i j p : ℝ) + (profileSlope i j p : ℝ)*a := by
  simp only [profileTwo, rankDistance_affine, profileConstant, profileSlope, Int.cast_add]
  ring

/-- Integer coefficient maps for the cluster distances after first merging 01 or 23. -/
def afterABZ (v : Fin 6 → ℤ) : Fin 3 → ℤ := ![v 1 + v 3, v 2 + v 4, 2*v 5]
def afterCDZ (v : Fin 6 → ℤ) : Fin 3 → ℤ := ![v 1 + v 2, v 3 + v 4, 2*v 0]

def afterAB (d : Fin 6 → ℝ) : Fin 3 → ℝ := ![d 1 + d 3, d 2 + d 4, 2*d 5]
def afterCD (d : Fin 6 → ℝ) : Fin 3 → ℝ := ![d 1 + d 2, d 3 + d 4, 2*d 0]

theorem after_bounds (v : Fin 6 → ℤ) (h : ∀ p, 0 ≤ v p ∧ v p ≤ 2) (q : Fin 3) :
    (0 ≤ afterABZ v q ∧ afterABZ v q ≤ 4) ∧
    (0 ≤ afterCDZ v q ∧ afterCDZ v q ≤ 4) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  fin_cases q <;> norm_num [afterABZ, afterCDZ] <;> omega

theorem afterAB_affine (a : ℝ) (i j : Fin 15) (q : Fin 3) :
    afterAB (profileTwo a i j) q =
      (afterABZ (profileConstant i j) q : ℝ) +
        (afterABZ (profileSlope i j) q : ℝ)*a := by
  fin_cases q <;> simp [afterAB, afterABZ, profile_affine] <;> ring

theorem afterCD_affine (a : ℝ) (i j : Fin 15) (q : Fin 3) :
    afterCD (profileTwo a i j) q =
      (afterCDZ (profileConstant i j) q : ℝ) +
        (afterCDZ (profileSlope i j) q : ℝ)*a := by
  fin_cases q <;> simp [afterCD, afterCDZ, profile_affine] <;> ring

theorem first_stable (r : Fin 13) (a : ℝ) (ha : InFineCell r a)
    (i j : Fin 15) (p : Fin 6) :
    minimumMass (profileTwo a i j) p =
      minimumMass (profileTwo (fineRepresentative r) i j) p := by
  have hd (b : ℝ) : profileTwo b i j =
      (fun q => (profileConstant i j q : ℝ) + (profileSlope i j q : ℝ)*b) :=
    funext (profile_affine b i j)
  rw [hd a, hd (fineRepresentative r)]
  exact affine_minimum_stable r a ha
    (profileConstant i j) (profileSlope i j)
    (fun q => ⟨(profile_bounds i j q).1.1, le_trans (profile_bounds i j q).1.2 (by norm_num)⟩)
    (fun q => ⟨(profile_bounds i j q).2.1, le_trans (profile_bounds i j q).2.2 (by norm_num)⟩) p

theorem afterAB_stable (r : Fin 13) (a : ℝ) (ha : InFineCell r a)
    (i j : Fin 15) (p : Fin 3) :
    minimumMass (afterAB (profileTwo a i j)) p =
      minimumMass (afterAB (profileTwo (fineRepresentative r) i j)) p := by
  have hd (b : ℝ) : afterAB (profileTwo b i j) =
      (fun q => (afterABZ (profileConstant i j) q : ℝ) +
        (afterABZ (profileSlope i j) q : ℝ)*b) := funext (afterAB_affine b i j)
  rw [hd a, hd (fineRepresentative r)]
  exact affine_minimum_stable r a ha
    (afterABZ (profileConstant i j)) (afterABZ (profileSlope i j))
    (fun q => (after_bounds _ (fun k => (profile_bounds i j k).1) q).1)
    (fun q => (after_bounds _ (fun k => (profile_bounds i j k).2) q).1) p

theorem afterCD_stable (r : Fin 13) (a : ℝ) (ha : InFineCell r a)
    (i j : Fin 15) (p : Fin 3) :
    minimumMass (afterCD (profileTwo a i j)) p =
      minimumMass (afterCD (profileTwo (fineRepresentative r) i j)) p := by
  have hd (b : ℝ) : afterCD (profileTwo b i j) =
      (fun q => (afterCDZ (profileConstant i j) q : ℝ) +
        (afterCDZ (profileSlope i j) q : ℝ)*b) := funext (afterCD_affine b i j)
  rw [hd a, hd (fineRepresentative r)]
  exact affine_minimum_stable r a ha
    (afterCDZ (profileConstant i j)) (afterCDZ (profileSlope i j))
    (fun q => (after_bounds _ (fun k => (profile_bounds i j k).1) q).2)
    (fun q => (after_bounds _ (fun k => (profile_bounds i j k).2) q).2) p

theorem caterpillar_stable (r : Fin 13) (a : ℝ) (ha : InFineCell r a) (i j : Fin 15) :
    caterpillarMass (profileTwo a i j) =
      caterpillarMass (profileTwo (fineRepresentative r) i j) := by
  change minimumMass (profileTwo a i j) 0 * minimumMass (afterAB (profileTwo a i j)) 0 = _
  rw [first_stable r a ha, afterAB_stable r a ha]
  rfl

theorem balanced_stable (r : Fin 13) (a : ℝ) (ha : InFineCell r a) (i j : Fin 15) :
    balancedMass (profileTwo a i j) =
      balancedMass (profileTwo (fineRepresentative r) i j) := by
  change minimumMass (profileTwo a i j) 0 * minimumMass (afterAB (profileTwo a i j)) 2 +
    minimumMass (profileTwo a i j) 5 * minimumMass (afterCD (profileTwo a i j)) 2 = _
  rw [first_stable r a ha, afterAB_stable r a ha, first_stable r a ha, afterCD_stable r a ha]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caterpillar_certificate (r : Fin 13) (i j : Fin 15) :
    caterpillarMass (profileTwo (fineRepresentative r) i j) = coefficientC (coarseCell r) i j := by
  have hr : (fineRepresentativeQ r : ℝ) = fineRepresentative r := by
    fin_cases r <;> norm_num [fineRepresentativeQ, fineRepresentative]
  have hc : coarseCellQ r = coarseCell r := rfl
  have hd : (fun p => ((rankDistanceQ (fineRepresentativeQ r) i p +
      rankDistanceQ (fineRepresentativeQ r) j p : ℚ) : ℝ)) =
      profileTwo (fineRepresentative r) i j := by
    funext p
    push_cast
    rw [rankDistanceQ_cast, rankDistanceQ_cast, hr]
    rfl
  have h := congrArg (fun q : ℚ => (q : ℝ)) (caterpillar_certificateQ r i j)
  rw [caterpillarMassQ_cast, coefficientCQ_cast] at h
  simpa only [hd, hc] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem balanced_certificate (r : Fin 13) (i j : Fin 15) :
    balancedMass (profileTwo (fineRepresentative r) i j) = coefficientB (coarseCell r) i j := by
  have hr : (fineRepresentativeQ r : ℝ) = fineRepresentative r := by
    fin_cases r <;> norm_num [fineRepresentativeQ, fineRepresentative]
  have hc : coarseCellQ r = coarseCell r := rfl
  have hd : (fun p => ((rankDistanceQ (fineRepresentativeQ r) i p +
      rankDistanceQ (fineRepresentativeQ r) j p : ℚ) : ℝ)) =
      profileTwo (fineRepresentative r) i j := by
    funext p
    push_cast
    rw [rankDistanceQ_cast, rankDistanceQ_cast, hr]
    rfl
  have h := congrArg (fun q : ℚ => (q : ℝ)) (balanced_certificateQ r i j)
  rw [balancedMassQ_cast, coefficientBQ_cast] at h
  simpa only [hd, hc] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sum_certificateC (r : Fin 7) (x y : ℝ) :
    (∑ i, ∑ j, caterpillarLaw x y i * caterpillarLaw x y j * coefficientC r i j) = riskC r x y := by
  fin_cases r <;> norm_num [caterpillarLaw, coefficientC, riskC, Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sum_certificateB (r : Fin 7) (x y : ℝ) :
    (∑ i, ∑ j, balancedLaw x y i * balancedLaw x y j * coefficientB r i j) = riskB r x y := by
  fin_cases r <;> norm_num [balancedLaw, coefficientB, riskB, Fin.sum_univ_succ] <;> ring

theorem accuracyC_fine (r : Fin 13) (a x y : ℝ) (ha : InFineCell r a) :
    accuracyC (caterpillarLaw x y) a = riskC (coarseCell r) x y := by
  unfold accuracyC
  simp_rw [caterpillar_stable r a ha, caterpillar_certificate r]
  exact sum_certificateC _ x y

theorem accuracyB_fine (r : Fin 13) (a x y : ℝ) (ha : InFineCell r a) :
    accuracyB (balancedLaw x y) a = riskB (coarseCell r) x y := by
  unfold accuracyB
  simp_rw [balanced_stable r a ha, balanced_certificate r]
  exact sum_certificateB _ x y

theorem fine_is_coarse (r : Fin 13) (a : ℝ) (ha : InFineCell r a) :
    InCell (coarseCell r) a := by
  fin_cases r <;> norm_num [InFineCell, coarseCell, InCell] at ha ⊢
  all_goals first | exact ha | (constructor <;> linarith)

theorem coarse_unique (r s : Fin 7) (a : ℝ) (hr : InCell r a) (hs : InCell s a) : r = s := by
  fin_cases r <;> fin_cases s <;> norm_num [InCell] at hr hs ⊢ <;> linarith

theorem coarse_bounds (r : Fin 7) (a : ℝ) (ha : InCell r a) : 0 ≤ a ∧ a ≤ 1 := by
  fin_cases r <;> norm_num [InCell] at ha <;> constructor <;> linarith

theorem fine_cover (a : ℝ) (h0 : 0 ≤ a) (hUpper : a ≤ 1) : ∃ r, InFineCell r a := by
  by_cases e0 : a = 0
  · exact ⟨0, by simpa [InFineCell] using e0⟩
  have p0 : 0 < a := lt_of_le_of_ne h0 (Ne.symm e0)
  by_cases h1 : a < 1/4
  · exact ⟨1, by simpa [InFineCell] using And.intro p0 h1⟩
  by_cases e1 : a = 1/4
  · exact ⟨2, by simpa [InFineCell] using e1⟩
  have p1 : 1/4 < a := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm e1)
  by_cases h2 : a < 1/3
  · exact ⟨3, by simpa [InFineCell] using And.intro p1 h2⟩
  by_cases e2 : a = 1/3
  · exact ⟨4, by simpa [InFineCell] using e2⟩
  have p2 : 1/3 < a := lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm e2)
  by_cases h3 : a < 1/2
  · exact ⟨5, by simpa [InFineCell] using And.intro p2 h3⟩
  by_cases e3 : a = 1/2
  · exact ⟨6, by simpa [InFineCell] using e3⟩
  have p3 : 1/2 < a := lt_of_le_of_ne (le_of_not_gt h3) (Ne.symm e3)
  by_cases h4 : a < 2/3
  · exact ⟨7, by simpa [InFineCell] using And.intro p3 h4⟩
  by_cases e4 : a = 2/3
  · exact ⟨8, by simpa [InFineCell] using e4⟩
  have p4 : 2/3 < a := lt_of_le_of_ne (le_of_not_gt h4) (Ne.symm e4)
  by_cases h5 : a < 3/4
  · exact ⟨9, by simpa [InFineCell] using And.intro p4 h5⟩
  by_cases e5 : a = 3/4
  · exact ⟨10, by simpa [InFineCell] using e5⟩
  have p5 : 3/4 < a := lt_of_le_of_ne (le_of_not_gt h5) (Ne.symm e5)
  by_cases h6 : a < 1
  · exact ⟨11, by simpa [InFineCell] using And.intro p5 h6⟩
  by_cases e6 : a = 1
  · exact ⟨12, by simpa [InFineCell] using e6⟩
  have p6 : 1 < a := lt_of_le_of_ne (le_of_not_gt h6) (Ne.symm e6)
  linarith

/-- Paper Theorem 2: exact full-topology success probability on every numbering cell. -/
theorem accuracyC_eq (r : Fin 7) (a x y : ℝ) (ha : InCell r a) :
    accuracyC (caterpillarLaw x y) a = riskC r x y := by
  obtain ⟨h0, h1⟩ := coarse_bounds r a ha
  obtain ⟨s, hs⟩ := fine_cover a h0 h1
  have hsr := coarse_unique (coarseCell s) r a (fine_is_coarse s a hs) ha
  simpa only [hsr] using accuracyC_fine s a x y hs

/-- Paper Theorem 2: exact full-topology success probability on every numbering cell. -/
theorem accuracyB_eq (r : Fin 7) (a x y : ℝ) (ha : InCell r a) :
    accuracyB (balancedLaw x y) a = riskB r x y := by
  obtain ⟨h0, h1⟩ := coarse_bounds r a ha
  obtain ⟨s, hs⟩ := fine_cover a h0 h1
  have hsr := coarse_unique (coarseCell s) r a (fine_is_coarse s a hs) ha
  simpa only [hsr] using accuracyB_fine s a x y hs

/-- Pointwise statement of Paper Theorem 2, before any gene-tree distribution is imposed. -/
theorem profile_cell_equality (r : Fin 7) (a b : ℝ) (i j : Fin 15)
    (ha : InCell r a) (hb : InCell r b) :
    caterpillarMass (profileTwo a i j) = caterpillarMass (profileTwo b i j) ∧
      balancedMass (profileTwo a i j) = balancedMass (profileTwo b i j) := by
  obtain ⟨ha0, ha1⟩ := coarse_bounds r a ha
  obtain ⟨hb0, hb1⟩ := coarse_bounds r b hb
  obtain ⟨s, hs⟩ := fine_cover a ha0 ha1
  obtain ⟨t, ht⟩ := fine_cover b hb0 hb1
  have hsr := coarse_unique (coarseCell s) r a (fine_is_coarse s a hs) ha
  have htr := coarse_unique (coarseCell t) r b (fine_is_coarse t b ht) hb
  have hc1 := (caterpillar_stable s a hs i j).trans (caterpillar_certificate s i j)
  have hc2 := (caterpillar_stable t b ht i j).trans (caterpillar_certificate t i j)
  have hb1 := (balanced_stable s a hs i j).trans (balanced_certificate s i j)
  have hb2 := (balanced_stable t b ht i j).trans (balanced_certificate t i j)
  rw [hsr] at hc1 hb1
  rw [htr] at hc2 hb2
  exact ⟨hc1.trans hc2.symm, hb1.trans hb2.symm⟩

end ExactStar
