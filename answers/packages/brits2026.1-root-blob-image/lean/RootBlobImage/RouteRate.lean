module

public import RootBlobImage.RouteRateDefs
public import RootBlobImage.RouteImage
public import RootBlobImage.ContinuousLift

@[expose] public section
namespace RootBlobImage

theorem gap_identity {I : Type*} [Fintype I] (w : I → ℝ) (s : I → Channel)
    (hw : ∑ i, w i = 1) :
    squareGap (bary w s) =
      ∑ i, w i * (squareGap (s i) + ((s i).x - (bary w s).x)^2) := by
  let m := (bary w s).x
  calc
    squareGap (bary w s) =
        ∑ i, w i * (s i).y - 2 * m * (∑ i, w i * (s i).x) + (∑ i, w i) * m^2 := by
      rw [hw]
      change (bary w s).y - m^2 = (bary w s).y - 2 * m * m + 1 * m^2
      ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [squareGap,m]
      ring

private theorem route_gap {I E : Type*} [Fintype I] (R : RouteData I E)
    (c : Assignment E) (hc : k2Legal c) (i : I) : 0 ≤ squareGap (routeValue R c i) := by
  have h : ∀ p, 0 ≤ squareGap (serial c.internal c.right p) := by
    intro p
    induction p with
    | nil => exact sub_nonneg.mpr hc.2.2.1
    | cons e p ih =>
      exact squareGap_mul_nonneg _ _ (sub_nonneg.mpr (hc.2.2.2 e)) ih
  exact squareGap_mul_nonneg _ _ (sub_nonneg.mpr hc.2.1) (h _)

private theorem travel_log {E : Type*} (c : Assignment E) (hc : legal .K2P c)
    (p : List E) :
    Real.log (serial c.internal c.right p).x =
    lengthSum (fun e => Real.log (c.internal e).x) p + Real.log c.right.x := by
  induction p with
  | nil => simp [serial,lengthSum]
  | cons e p ih =>
    have hp : 0 < (serial c.internal c.right p).x := by
      clear ih
      induction p with
      | nil => exact hc.2.1.1.x_pos
      | cons i l h => exact mul_pos (hc.2.2 i).1.x_pos h
    simp only [serial, mul, Real.log_mul (hc.2.2 e).1.x_pos.ne' hp.ne', ih,
      lengthSum, List.map_cons, List.sum_cons, add_assoc]

theorem gap_condition {I E : Type*} [Fintype I] (R : RouteData I E)
    (c : Assignment E) (hc : k2Legal c) :
    RateCompatible (combined R c) ∧ (RateInterior (combined R c) ∨ levelLengths R) := by
  let m := combined R c
  let s := routeValue R c
  let cost := fun i => R.weight i * (squareGap (s i) + ((s i).x - m.x)^2)
  have hn : ∀ i, 0 ≤ cost i := fun i => mul_nonneg (R.positive i).le
    (add_nonneg (route_gap R c hc i) (sq_nonneg _))
  have hid : squareGap m = ∑ i, cost i := gap_identity R.weight s R.total
  have hg : 0 ≤ squareGap m := hid.symm ▸ Finset.sum_nonneg (fun i _ => hn i)
  refine ⟨sub_nonneg.mp hg, ?_⟩
  rcases hg.eq_or_lt with h | h
  · right
    have hsame : ∀ i, (s i).x = m.x := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp
        (hid.symm.trans h.symm) i (Finset.mem_univ _)
      have hv := (mul_eq_zero.mp hi).resolve_left (R.positive i).ne'
      have hd : 0 ≤ squareGap (s i) := route_gap R c hc i
      have hq : ((s i).x - m.x)^2 = 0 := by nlinarith [sq_nonneg ((s i).x - m.x)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hq)
    have hm := (combined_strict R c .K2P hc.1).1.adm
    have hm' : Real.log m.x < 0 := Real.log_neg hm.x_pos hm.x_lt
    let d := fun a : Channel => Real.log a.x / Real.log m.x
    have hd : ∀ a, Admissible a → 0 < d a := fun a ha =>
      div_pos_of_neg_of_neg (Real.log_neg ha.x_pos ha.x_lt) hm'
    refine ⟨d c.left,d c.right,fun i => d (c.internal i),hd _ hc.1.1.1,
      hd _ hc.1.2.1.1,fun i => hd _ (hc.1.2.2 i).1,?_⟩
    intro i
    have hp := travel_log c hc.1 (R.path i)
    have hr : 0 < (serial c.internal c.right (R.path i)).x := by
      have hi : 0 < c.left.x * (serial c.internal c.right (R.path i)).x := by
        change 0 < (s i).x
        rw [hsame i]
        exact hm.x_pos
      exact pos_of_mul_pos_right hi hc.1.1.1.x_pos.le
    have hl := congrArg Real.log (hsame i)
    change Real.log (c.left.x * (serial c.internal c.right (R.path i)).x) = _ at hl
    rw [Real.log_mul hc.1.1.1.x_pos.ne' hr.ne',hp] at hl
    have hdiv : ∀ p : List E, lengthSum (fun j => d (c.internal j)) p =
        lengthSum (fun j => Real.log (c.internal j).x) p / Real.log m.x := by
      intro p
      induction p with
      | nil => simp [lengthSum]
      | cons e p ih =>
        unfold lengthSum at ih ⊢
        simp only [List.map_cons,List.sum_cons,ih,add_div,d]
    rw [hdiv]
    dsimp only [d]
    rw [← add_div,← add_div,hl,div_self hm'.ne]
  · exact .inl (sub_pos.mp h)

end RootBlobImage
