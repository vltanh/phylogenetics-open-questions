module
public import GridRate
public import RealSpines
@[expose] public section
namespace FiveLeaf.Bellman
open FiveLeaf

def tick (m i : ℕ) : ℚ := (i:ℚ)/m
def move (z w : ℚ) := z*(z-w)*(6+w)*(6+2*w-z)^2
def stop (z : ℚ) := z*(6+z)^4/16

def optimum (m : ℕ) (j : ℕ) : ℚ :=
  (Finset.univ : Finset (Option (Fin j))).sup' Finset.univ_nonempty fun
    | none => stop (tick m j)
    | some i => move (tick m j) (tick m i.val)+optimum m i.val
termination_by j

def candidate (m j : ℕ) : Option (Fin j) → ℚ
  | none => stop (tick m j)
  | some i => move (tick m j) (tick m i.val)+optimum m i.val

theorem optimum_unroll (m j : ℕ) : optimum m j =
    (Finset.univ : Finset (Option (Fin j))).sup' Finset.univ_nonempty (candidate m j) := by
  rw [optimum];rfl

theorem optimum_ge (m j : ℕ) (k : Option (Fin j)) : candidate m j k ≤ optimum m j := by
  rw [optimum_unroll]
  exact Finset.le_sup' _ (Finset.mem_univ k)

theorem optimum_attained (m j : ℕ) : ∃k,candidate m j k=optimum m j := by
  obtain ⟨k,_,v⟩ := Finset.exists_mem_eq_sup' (s:=Finset.univ) Finset.univ_nonempty (candidate m j)
  exact ⟨k,by rw [optimum_unroll,v]⟩

@[simp] theorem tick_cast (m i : ℕ) : (tick m i:ℝ)=point m i := by simp [tick,point]
@[simp] theorem move_cast (z w : ℚ) : (move z w:ℝ)=reward (z:ℝ) (w:ℝ) := by simp [move,reward]
@[simp] theorem stop_cast (z : ℚ) : (stop z:ℝ)=exitReward (z:ℝ) := by simp [stop,exitReward]

noncomputable def clade (z : ℝ) := (6+z)/7
noncomputable def Realizes (z g : ℝ) : Prop := ∃w : Weighted,positive w ∧ weight w=clade z ∧
    objective 1 w=base 1 (clade z)+g/50421

theorem realize_stop (z : ℝ) (z0 : 0≤z) : Realizes z (exitReward z) := by
  let x := clade z
  let r := Real.sqrt 2
  let a := x*(2-r)/4
  let b := x*(2+r)/4
  have xp : 0<x := by dsimp [x,clade];positivity
  have rp : 0≤r := Real.sqrt_nonneg _
  have sq : r^2=2 := Real.sq_sqrt (by norm_num)
  have rp2 : 0<2-r := by nlinarith
  have ap : 0<a := by dsimp [a];positivity
  have bp : 0<b := by dsimp [b];positivity
  have total : a+b=x := by dsimp [a,b];ring
  have product : 8*a*b=x^2 := by dsimp [a,b];linear_combination (-x^2/2)*sq
  refine ⟨.join (.tip a) (.tip b),⟨ap,bp⟩,total,?_⟩
  change (1-(a+b))*a^2*b^2+base 1 a+base 1 b=base 1 x+exitReward z/50421
  rw [gain_identity,total]
  have coord : z=7*x-6 := by dsimp [x,clade];ring
  have gainEq : exitReward (7*(a+b)-6)/50421-gain 1 a b =
      (7*(a+b)-6)*((a+b)^2-8*a*b)^2/336 := by unfold exitReward gain;ring
  rw [total,←coord,product] at gainEq
  simp at gainEq;linarith

theorem realize_move {z w g : ℝ} (wz : w<z) (fromChild : Realizes w g) :
    Realizes z (reward z w+g) := by
  obtain ⟨p,pw,sz,ev⟩ := fromChild
  let a := clade z-clade w
  have ap : 0<a := by dsimp [a,clade];linarith
  have whole : a+clade w=clade z := by dsimp [a];ring
  have coord (y : ℝ) : zcoord 1 (clade y)=y := by unfold zcoord clade;ring
  refine ⟨.join (.tip a) p,⟨ap,pw⟩,by simpa only [weight,sz] using whole,?_⟩
  simp only [objective,weight,sz,ev]
  have id := gain_identity 1 a (clade w)
  rw [reward_scale (by norm_num : (0:ℝ)<1) a (clade w),whole,coord,coord] at id
  rw [whole];norm_num at id;linarith

theorem realize_optimum (m : ℕ) (mp : 0<m) (j : ℕ) : Realizes (point m j) (optimum m j:ℝ) := by
  have pm : 0<(m:ℝ) := by exact_mod_cast mp
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨k,v⟩ := optimum_attained m j
    rw [←v];cases k with
    | none =>
      simp only [candidate,stop_cast,tick_cast]
      exact realize_stop _ (by unfold point;positivity)
    | some i =>
      simp only [candidate,Rat.cast_add,move_cast,tick_cast]
      apply realize_move _ (ih i.val i.isLt)
      apply div_lt_div_of_pos_right _ pm
      exact_mod_cast i.isLt

def approx (m : ℕ) : ℚ := 1/7+(10/16807)*optimum m m

theorem grid_enclosure (m : ℕ) (mp : 0<m) :
    (approx m:ℝ) ≤ inducibility ∧ inducibility ≤ (approx m:ℝ)+(9720/16807)/(m:ℝ) := by
  have pm : 0<(m:ℝ) := by exact_mod_cast mp
  have last : point m m=1 := by simp [point,pm.ne']
  have rr := realize_optimum m mp m
  rw [last] at rr
  obtain ⟨w,p,sz,val⟩ := rr
  have one : clade 1=1 := by norm_num [clade]
  rw [one] at sz val
  constructor
  · have lo := weighted_le w p
    unfold efficiency at lo;rw [sz,val] at lo
    unfold approx;push_cast;unfold base at lo;linarith only [lo]
  · have b := uniform_grid_upper m mp (fun j => (optimum m j:ℝ))
      (by intro j _;simpa only [candidate,stop_cast,tick_cast] using
            (show (candidate m j none:ℝ) ≤ optimum m j by exact_mod_cast optimum_ge m j none))
      (by intro j _ i ij;simpa only [candidate,Rat.cast_add,move_cast,tick_cast] using
            (show (candidate m j (some ⟨i,ij⟩):ℝ) ≤ optimum m j by exact_mod_cast optimum_ge m j (some ⟨i,ij⟩)))
    apply b.trans (le_of_eq ?_)
    unfold approx;push_cast;ring

open Filter Topology in
theorem approx_converges :
    Tendsto (fun m => (approx m:ℝ)) atTop (𝓝 inducibility) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ (tendsto_const_div_atTop_nhds_zero_nat (9720/16807:ℝ))
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨lo,hi⟩ := grid_enclosure m hm
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr lo)]
  linarith

#print axioms grid_enclosure
#print axioms approx_converges

end FiveLeaf.Bellman
