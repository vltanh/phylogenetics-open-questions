module
public import IsingPair.Shannon
import Mathlib.Tactic
public section
namespace IsingPair

/-- The four-term formula is ordinary Shannon information for a fair spin and a pair. -/
theorem triple_information (b c t : ℝ) :
    binaryInformation (fun x (o : Bool × Bool) => atom b c t x o.1 o.2) = information b c t := by
  have marg (y z : Bool) : (atom b c t true y z+atom b c t false y z)/2 =
      (1 + t*spin y*spin z)/8 := by cases y <;> cases z <;> simp [atom,spin] <;> ring
  have ratio (x y z : Bool) : atom b c t x y z / ((atom b c t true y z+atom b c t false y z)/2) =
      (1+b*spin x*spin y+c*spin x*spin z+t*spin y*spin z)/(1+t*spin y*spin z) := by
    rw [marg]
    unfold atom
    rw [div_div_div_cancel_right₀ (by norm_num : (8:ℝ) ≠ 0)]
  simp only [binaryInformation, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [ratio]
  simp only [atom, spin,
    Bool.false_eq_true, ite_false, ite_true, mul_one, mul_neg_one, neg_neg]
  unfold information
  ring_nf

/-- Conditional decoration of an observation by a strictly positive channel preserves
its information about the focal spin. -/
theorem screened_information {S T : Type*} [Fintype S] [Fintype T]
    (p : Bool → S → ℝ) (K : S → T → ℝ) (hk : ∀ o u, K o u ≠ 0)
    (norm : ∀ o, ∑ u, K o u = 1) :
    binaryInformation (fun x (z : S × T) => p x z.1 * K z.1 z.2) = binaryInformation p := by
  unfold binaryInformation
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro o _
  have ratio (u : T) :
      p x o*K o u / ((p true o*K o u+p false o*K o u)/2) =
      p x o/((p true o+p false o)/2) := by
    rw [← add_mul,show (p true o+p false o)*K o u/2 = ((p true o+p false o)/2)*K o u by ring,
      mul_div_mul_right _ _ (hk o u)]
  simp_rw [ratio]
  rw [← Finset.sum_mul,← Finset.mul_sum,norm,mul_one]

theorem phi_pos {x : ℝ} (hx : 0<x) (hx' : x≤1) : 0 < phi x := by
  have h := Real.strictConvexOn_mul_log.2 (x:=1+x) (y:=1-x)
    (show 0≤1+x by linarith) (show 0≤1-x by linarith) (by linarith)
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1:ℝ)/2*(1+x)+1/2*(1-x)=1 by ring,Real.log_one,mul_zero] at h
  unfold phi
  linarith

theorem pair_subadditivity (r : Correlations) :
    information r.b r.c r.t ≤ phi r.b + phi r.c := by
  have nc : 0≤r.b*r.c := mul_nonneg (r.c_nonneg.trans r.ordered) r.c_nonneg
  rcases eq_or_lt_of_le nc with e | h
  · have z := sharp_pair_bound r
    rw [←e,show phi 0=0 by norm_num [phi],sub_zero] at z
    exact z
  · linarith [sharp_pair_bound r,phi_pos h (by linarith [r.lower,r.t_lt])]

/-- Any collection of observations screened by this pair has the same sharp bound. -/
theorem screened_bound {T : Type*} [Fintype T] (r : Correlations)
    (K : (Bool × Bool) → T → ℝ) (hk : ∀ o u, K o u ≠ 0)
    (norm : ∀ o, ∑ u, K o u = 1) :
    binaryInformation (fun x (z : (Bool × Bool) × T) =>
      atom r.b r.c r.t x z.1.1 z.1.2 * K z.1 z.2) ≤ phi r.b+phi r.c-phi (r.b*r.c) := by
  rw [screened_information (fun x (o : Bool × Bool) => atom r.b r.c r.t x o.1 o.2) K hk norm,
    triple_information]
  exact sharp_pair_bound r

end IsingPair
