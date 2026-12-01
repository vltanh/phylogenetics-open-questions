module
public import Variational
public import Mathlib.Analysis.Convex.Mul
@[expose] public section
noncomputable section
namespace FiveLeaf.Bellman
open FiveLeaf

/-- z=7x/N−6 rescales the active clades to the interval [0,1]. -/
def zcoord (N x : ℝ) := 7*x/N-6
def reward (z w : ℝ) := z*(z-w)*(6+w)*(6+2*w-z)^2
def exitReward (z : ℝ) := z*(6+z)^4/16

structure Super (F : ℝ → ℝ) : Prop where
  terminal : ∀z,0≤z → z≤1 → exitReward z≤F z
  step : ∀z w,0≤w → w≤z → z≤1 → reward z w+F w≤F z

theorem exit_bound {a b N : ℝ} (np : 0<N) (zpos : 0≤zcoord N (a+b)) :
    gain N a b ≤ N^5/50421*exitReward (zcoord N (a+b)) := by
  have sq : 0 ≤ (7*(a+b)-6*N)*((a+b)^2-8*a*b)^2 := by
    have ez : 0≤(zcoord N (a+b))*N := mul_nonneg zpos np.le
    unfold zcoord at ez
    have ee : (7*(a+b)/N-6)*N=7*(a+b)-6*N := by field_simp
    rw [ee] at ez;exact mul_nonneg ez (sq_nonneg _)
  have id : N^5/50421*exitReward (zcoord N (a+b))-gain N a b =
      (7*(a+b)-6*N)*((a+b)^2-8*a*b)^2/336 := by unfold exitReward zcoord gain;field_simp;ring
  linarith

theorem reward_scale {N : ℝ} (np : 0<N) (a b : ℝ) : gain N a b =
    N^5/50421*reward (zcoord N (a+b)) (zcoord N b) := by
  unfold gain reward zcoord;field_simp;ring

theorem super_tree {F : ℝ → ℝ} (cert : Super F) (N : ℝ) (p : Plan)
    (fits : size p ≤ N) (active : 0≤zcoord N (size p)) :
    value N p ≤ base N (size p)+N^5/50421*F (zcoord N (size p)) := by
  have np : 0<N := (size_pos p).trans_le fits
  have scaleNon : 0≤N^5/50421 := by positivity
  have top : zcoord N (size p)≤1 := by
    unfold zcoord;rw [sub_le_iff_le_add,div_le_iff₀ np];linarith
  induction p with
  | block t =>
    have en : 0≤exitReward (zcoord N (size (.block t))) := by unfold exitReward;positivity
    have ff := mul_nonneg scaleNon (en.trans (cert.terminal _ active top))
    change base N (mass t)≤base N (mass t)+_;linarith
  | fork a b ha hb =>
    have pa := size_pos a
    have pb := size_pos b
    rw [size_fork] at fits active top ⊢
    have cx : 0≤7*(size a+size b)-6*N := by
      unfold zcoord at active;rw [sub_nonneg,le_div_iff₀ np] at active;linarith
    have first (a b : Plan) (ca : 7*size a≤6*N) (afit : size a+size b≤N)
        (ac : 0≤zcoord N (size a+size b)) (atop : zcoord N (size a+size b)≤1)
        (ih : size b≤N → 0≤zcoord N (size b) → 0<N → zcoord N (size b)≤1 →
          value N b≤base N (size b)+N^5/50421*F (zcoord N (size b))) :
        value N (.fork a b)≤base N (size a+size b)+N^5/50421*F (zcoord N (size a+size b)) := by
      have asmall := small_subtree a N ca
      have ai := size_pos a
      have bi := size_pos b
      have id := gain_identity N (size a) (size b)
      by_cases c : 7*size b≤6*N
      · have bsmall := small_subtree b N c
        have fin := (exit_bound np ac).trans (mul_le_mul_of_nonneg_left (cert.terminal _ ac atop) scaleNon)
        unfold value; linarith
      · have ba : 0≤zcoord N (size b) := by unfold zcoord;rw [sub_nonneg,le_div_iff₀ np];linarith
        have bz : zcoord N (size b)≤zcoord N (size a+size b) := by
          unfold zcoord; apply sub_le_sub_right;apply div_le_div_of_nonneg_right _ np.le; linarith
        have bb := ih (by linarith) ba np (bz.trans atop)
        have dd := mul_le_mul_of_nonneg_left (cert.step _ _ ba bz atop) scaleNon
        rw [reward_scale np (size a) (size b)] at id
        unfold value;linarith only [asmall,id,bb,dd]
    by_cases sa : 7*size a≤6*N
    · exact first a b sa fits active top (fun x y n z => hb x y z)
    · have sm : 7*size b≤6*N := by linarith
      have v := first b a sm (by linarith) (by simpa [add_comm] using active)
        (by simpa [add_comm] using top) (fun x y n z => ha x y z)
      simp only [value,add_comm (size b) (size a)] at v ⊢; nlinarith only [v]

theorem super_bounds_inducibility {F : ℝ → ℝ} (s : Super F) :
    inducibility ≤ 1/7+(10/16807)*F 1 := by
  rw [variational_formula]
  apply csSup_le (show scores.Nonempty from ⟨_,.block .leaf,.block .leaf,rfl⟩)
  rintro _ ⟨p,_,rfl⟩
  have np := size_pos p
  have eq : zcoord (size p) (size p)=1 := by unfold zcoord;field_simp;ring
  have b := super_tree s (size p) p le_rfl (by rw [eq];norm_num)
  rw [eq] at b
  unfold score;rw [div_le_iff₀ (pow_pos np _)]
  unfold base at b;linarith only [b]

end FiveLeaf.Bellman
