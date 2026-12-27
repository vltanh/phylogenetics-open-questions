import NNIParsimony.Algebra

set_option autoImplicit false
set_option maxRecDepth 2048

namespace NNIParsimony
open Polynomial

theorem leaves_positive (t : BTree) : 0 < t.leaves := by
  induction t with
  | leaf => simp [BTree.leaves]
  | fork l r ihl ihr => simp only [BTree.leaves]; omega

theorem profile_append (xs ys : List Outcome) :
    profile (xs ++ ys) = plusProfile (profile xs) (profile ys) := by
  induction xs with
  | nil => apply Profile.ext <;> simp [profile, plusProfile, emptyProfile]
  | cons x xs ih =>
    simp only [List.cons_append, profile, ih]
    apply Profile.ext <;> simp only [plusProfile] <;> ring

theorem mix_zero_left (b : Profile) : mixProfile emptyProfile b = emptyProfile := by
  apply Profile.ext <;> simp [mixProfile, emptyProfile]

theorem mix_zero_right (a : Profile) : mixProfile a emptyProfile = emptyProfile := by
  apply Profile.ext <;> simp [mixProfile, emptyProfile]

theorem mix_plus_left (a b c : Profile) :
    mixProfile (plusProfile a b) c =
      plusProfile (mixProfile a c) (mixProfile b c) := by
  apply Profile.ext <;> simp only [mixProfile, plusProfile] <;> ring

theorem mix_plus_right (a b c : Profile) :
    mixProfile a (plusProfile b c) =
      plusProfile (mixProfile a b) (mixProfile a c) := by
  apply Profile.ext <;> simp only [mixProfile, plusProfile] <;> ring

theorem atom_join (a b : Outcome) :
    atomProfile (joinOutcome a b) = mixProfile (atomProfile a) (atomProfile b) := by
  rcases a with ⟨sa, ia⟩
  rcases b with ⟨sb, ib⟩
  cases sa <;> cases sb <;> apply Profile.ext <;>
    simp [joinOutcome, fitchShade, fitchBump, atomProfile, mixProfile, pow_add] <;> ring

theorem profile_map_join (a : Outcome) (bs : List Outcome) :
    profile (bs.map (joinOutcome a)) = mixProfile (atomProfile a) (profile bs) := by
  induction bs with
  | nil => simp [profile, mix_zero_right]
  | cons b bs ih =>
    simp only [List.map_cons, profile, ih, atom_join, mix_plus_right]

theorem profile_product (as bs : List Outcome) :
    profile (as.flatMap fun a => bs.map (joinOutcome a)) =
      mixProfile (profile as) (profile bs) := by
  induction as with
  | nil => simp [profile, mix_zero_left]
  | cons a as ih =>
    simp only [List.flatMap_cons, profile_append, profile_map_join, ih,
      profile, mix_plus_left]

/-- Shape invariance is derived from the enumerated leaf characters, not assumed. -/
theorem tree_profile (t : BTree) : profile (outcomes t) =
    ⟨fibPoly t.leaves, fibPoly t.leaves, 2 * X * fibPoly (t.leaves - 1)⟩ := by
  induction t with
  | leaf =>
    apply Profile.ext <;>
      simp [outcomes, profile, plusProfile, atomProfile, emptyProfile, BTree.leaves]
  | fork l r ihl ihr =>
    rw [outcomes, profile_product, ihl, ihr]
    apply Profile.ext
    · exact (fib_singleton_add l.leaves r.leaves (leaves_positive l) (leaves_positive r)).symm
    · exact (fib_singleton_add l.leaves r.leaves (leaves_positive l) (leaves_positive r)).symm
    · change X * (fibPoly l.leaves * fibPoly r.leaves +
          fibPoly l.leaves * fibPoly r.leaves) +
          (2 * X * fibPoly (l.leaves - 1)) * (2 * X * fibPoly (r.leaves - 1)) = _
      calc
        _ = 2 * X * (fibPoly l.leaves * fibPoly r.leaves) +
            (2 * X * fibPoly (l.leaves - 1)) *
              (2 * X * fibPoly (r.leaves - 1)) := by ring
        _ = 2 * X * fibPoly ((BTree.fork l r).leaves - 1) :=
          (fib_ambiguous_add l.leaves r.leaves (leaves_positive l) (leaves_positive r)).symm

theorem quad_zero1 (b c d : Profile) : quadForm emptyProfile b c d = 0 := by
  simp [quadForm, emptyProfile]
theorem quad_zero2 (a c d : Profile) : quadForm a emptyProfile c d = 0 := by
  simp [quadForm, emptyProfile]
theorem quad_zero3 (a b d : Profile) : quadForm a b emptyProfile d = 0 := by
  simp [quadForm, emptyProfile]
theorem quad_zero4 (a b c : Profile) : quadForm a b c emptyProfile = 0 := by
  simp [quadForm, emptyProfile]

theorem quad_plus1 (a a' b c d : Profile) :
    quadForm (plusProfile a a') b c d = quadForm a b c d + quadForm a' b c d := by
  simp only [quadForm, plusProfile]; ring
theorem quad_plus2 (a b b' c d : Profile) :
    quadForm a (plusProfile b b') c d = quadForm a b c d + quadForm a b' c d := by
  simp only [quadForm, plusProfile]; ring
theorem quad_plus3 (a b c c' d : Profile) :
    quadForm a b (plusProfile c c') d = quadForm a b c d + quadForm a b c' d := by
  simp only [quadForm, plusProfile]; ring
theorem quad_plus4 (a b c d d' : Profile) :
    quadForm a b c (plusProfile d d') = quadForm a b c d + quadForm a b c d' := by
  simp only [quadForm, plusProfile]; ring

set_option maxHeartbeats 0 in
/-- Exhaustive Fitch-set calculation on all 3^4 root-set configurations. -/
theorem raw_gap_quad (a b c d : Outcome) :
    rawGap a b c d = quadForm (atomProfile a) (atomProfile b) (atomProfile c) (atomProfile d) := by
  rcases a with ⟨sa, ia⟩
  rcases b with ⟨sb, ib⟩
  rcases c with ⟨sc, ic⟩
  rcases d with ⟨sd, id⟩
  cases sa <;> cases sb <;> cases sc <;> cases sd <;>
    simp [rawGap, joinOutcome, fitchShade, fitchBump, atomProfile, quadForm,
      Nat.cast_add, pow_add, map_sub, map_add] <;> ring

theorem quad_sum1 (as : List Outcome) (b c d : Profile) :
    (as.map fun a => quadForm (atomProfile a) b c d).sum = quadForm (profile as) b c d := by
  induction as with
  | nil => simp [profile, quad_zero1]
  | cons a as ih => simp [profile, quad_plus1, ih]
theorem quad_sum2 (a : Profile) (bs : List Outcome) (c d : Profile) :
    (bs.map fun b => quadForm a (atomProfile b) c d).sum = quadForm a (profile bs) c d := by
  induction bs with
  | nil => simp [profile, quad_zero2]
  | cons b bs ih => simp [profile, quad_plus2, ih]
theorem quad_sum3 (a b : Profile) (cs : List Outcome) (d : Profile) :
    (cs.map fun c => quadForm a b (atomProfile c) d).sum = quadForm a b (profile cs) d := by
  induction cs with
  | nil => simp [profile, quad_zero3]
  | cons c cs ih => simp [profile, quad_plus3, ih]
theorem quad_sum4 (a b c : Profile) (ds : List Outcome) :
    (ds.map fun d => quadForm a b c (atomProfile d)).sum = quadForm a b c (profile ds) := by
  induction ds with
  | nil => simp [profile, quad_zero4]
  | cons d ds ih => simp [profile, quad_plus4, ih]

theorem sum_raw_gap (as bs cs ds : List Outcome) :
    sumFour rawGap as bs cs ds = quadForm (profile as) (profile bs) (profile cs) (profile ds) := by
  unfold sumFour
  simp_rw [raw_gap_quad, quad_sum4, quad_sum3, quad_sum2, quad_sum1]

theorem nni_gap_fibonacci (a b c d : BTree) :
    nniGap a b c d = 2 * (X - X ^ 2) *
      (fibPoly a.leaves * fibPoly b.leaves * fibPoly c.leaves * fibPoly d.leaves) := by
  unfold nniGap
  rw [sum_raw_gap, tree_profile, tree_profile, tree_profile, tree_profile]
  simp only [quadForm]
  ring

/-- The complete bridge from actual Fitch characters to four path polynomials. -/
theorem nni_gap_paths (a b c d : BTree) :
    nniGap a b c d = 2 * (X - X ^ 2) * forestPoly (pathSizes a b c d) := by
  rw [nni_gap_fibonacci]
  rw [fib_as_path _ (leaves_positive a), fib_as_path _ (leaves_positive b),
      fib_as_path _ (leaves_positive c), fib_as_path _ (leaves_positive d)]
  simp only [pathSizes, forestPoly]
  ring

theorem raw_gap_coefficient (a b c d : Outcome) (k : ℕ) :
    (rawGap a b c d).coeff k =
      if (joinOutcome (joinOutcome a b) (joinOutcome c d)).score = k then
        ((joinOutcome (joinOutcome a c) (joinOutcome b d)).score : ℤ) -
          ((joinOutcome (joinOutcome a b) (joinOutcome c d)).score : ℤ)
      else 0 := by
  simp only [rawGap, coeff_C_mul_X_pow, eq_comm]

theorem coeff_list_sum (ps : List Poly) (k : ℕ) :
    ps.sum.coeff k = (ps.map fun p => p.coeff k).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih]

end NNIParsimony
