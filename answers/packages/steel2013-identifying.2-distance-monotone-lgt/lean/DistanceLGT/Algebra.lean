import DistanceLGT.Defs

namespace DistanceLGT

theorem probability_decoding (g h : ℝ) :
    let p := probabilitiesFromGaps g h
    p 0+p 1+p 2 = 1 ∧ p 0-p 1 = g ∧ p 0-p 2 = h ∧ p 1-p 2 = h-g := by
  dsimp [probabilitiesFromGaps]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem weighted_box {n : ℕ} (w v : Vec n) (hw : ∀ i, 0 ≤ w i)
    (hv : Box v) (hs : (∑ i, w i) ≤ 1) : |∑ i, w i * v i| ≤ 1 := by
  calc
    |∑ i, w i * v i| ≤ ∑ i, |w i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |v i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]
    _ ≤ ∑ i, w i := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_of_le_one_right (hw i) (hv i)
    _ ≤ 1 := hs

theorem pect_step_box {a b c : ℝ} (hr : Rates a b c) {h : Vec 5}
    (hh : Box h) : Box (pectStep a b c h) := by
  rcases hr with ⟨hc, hcb, hba, hbudget⟩
  have hb : 0 ≤ b := le_trans hc hcb
  have ha : 0 ≤ a := le_trans hb hba
  intro i
  fin_cases i
  · let w : Vec 5 := ![1-(2*a+4*b+3*c),c,c,c,2*(a-b)]
    let v : Vec 5 := ![h 0,h 4,h 1,-h 2,1]
    have hw : ∀ j, 0 ≤ w j := by intro j; fin_cases j <;> simp [w] <;> linarith
    have hv : Box v := by
      intro j; fin_cases j <;> simp [v] <;> first | exact hh _ | simpa using hh 2
    have hs : (∑ j, w j) ≤ 1 := by simp [w, Fin.sum_univ_succ]; linarith
    convert weighted_box w v hw hv hs using 1 <;> simp [pectStep,w,v,Fin.sum_univ_succ] <;> ring
  · let w : Vec 5 := ![1-(2*a+2*b+5*c),c,b,b,2*(a-c)]
    let v : Vec 5 := ![h 1,h 0,h 3,h 2,1]
    have hw : ∀ j, 0 ≤ w j := by intro j; fin_cases j <;> simp [w] <;> linarith
    have hv : Box v := by intro j; fin_cases j <;> simp [v] <;> exact hh _
    have hs : (∑ j, w j) ≤ 1 := by simp [w, Fin.sum_univ_succ]; linarith
    convert weighted_box w v hw hv hs using 1 <;> simp [pectStep,w,v,Fin.sum_univ_succ] <;> ring
  · let w : Vec 5 := ![1-(3*b+5*c),c,b,0,2*(b-c)]
    let v : Vec 5 := ![h 2,-h 0,h 1,0,1]
    have hw : ∀ j, 0 ≤ w j := by intro j; fin_cases j <;> simp [w] <;> linarith
    have hv : Box v := by
      intro j; fin_cases j <;> simp [v] <;> first | exact hh _ | simpa using hh 0
    have hs : (∑ j, w j) ≤ 1 := by simp [w, Fin.sum_univ_succ]; linarith
    convert weighted_box w v hw hv hs using 1 <;> simp [pectStep,w,v,Fin.sum_univ_succ] <;> ring
  · let w : Vec 5 := ![1-(3*b+5*c),b,0,0,2*(b-c)]
    let v : Vec 5 := ![h 3,h 1,0,0,1]
    have hw : ∀ j, 0 ≤ w j := by intro j; fin_cases j <;> simp [w] <;> linarith
    have hv : Box v := by intro j; fin_cases j <;> simp [v] <;> exact hh _
    have hs : (∑ j, w j) ≤ 1 := by simp [w, Fin.sum_univ_succ]; linarith
    convert weighted_box w v hw hv hs using 1 <;> simp [pectStep,w,v,Fin.sum_univ_succ] <;> ring
  · let w : Vec 5 := ![1-(3*b+5*c),c,0,0,0]
    let v : Vec 5 := ![h 4,h 0,0,0,0]
    have hw : ∀ j, 0 ≤ w j := by intro j; fin_cases j <;> simp [w] <;> linarith
    have hv : Box v := by intro j; fin_cases j <;> simp [v] <;> exact hh _
    have hs : (∑ j, w j) ≤ 1 := by simp [w, Fin.sum_univ_succ]; linarith
    convert weighted_box w v hw hv hs using 1 <;> simp [pectStep,w,v,Fin.sum_univ_succ] <;> ring

theorem pect_cone_identities (a b c : ℝ) (h : Vec 5) (hr : h 3 = h 2 + h 4) :
    let k := pectStep a b c h
    k 1 - k 0 = (1-(2*a+2*b+6*c))*(h 1-h 0) + 2*(b-c)*h 0 +
      (2*b+c)*h 2 + (b-c)*h 4 + 2*(b-c) ∧
    k 1 + k 4 - k 2 = (1-5*(b+c))*(h 1+h 4-h 2) + 3*b*h 4 +
      3*c*h 0 + 2*(a-b)*(1-h 1) ∧
    k 3 = k 2 + k 4 := by
  dsimp [pectStep]
  rw [hr]
  constructor
  · ring
  constructor <;> ring

theorem pect_step_cone {a b c : ℝ} (hr : Rates a b c) {h : Vec 5}
    (hh : Box h) (hp : PectCone h) : PectCone (pectStep a b c h) := by
  rcases hr with ⟨hc, hcb, hba, hbudget⟩
  rcases hp with ⟨hu, hw, hs, hdiff, hq, hrel⟩
  have hb : 0 ≤ b := le_trans hc hcb
  have ha : 0 ≤ a := le_trans hb hba
  have hbc : 0 ≤ b-c := sub_nonneg.mpr hcb
  have hab : 0 ≤ a-b := sub_nonneg.mpr hba
  have hA : 0 ≤ 1-(2*a+4*b+3*c) := by linarith
  have hK : 0 ≤ 1-(3*b+5*c) := by linarith
  have hP : 0 ≤ 1-(2*a+2*b+6*c) := by linarith
  have hQ : 0 ≤ 1-5*(b+c) := by linarith
  have hv : 0 ≤ 1-h 1 := by have := (abs_le.mp (hh 1)).2; linarith
  have hident := pect_cone_identities a b c h hrel
  refine ⟨?_, ?_, ?_, ?_, ?_, hident.2.2⟩
  · change 0 ≤ (1-(2*a+4*b+3*c))*h 0 + c*(h 4+h 1-h 2) + 2*(a-b)
    have : 0 ≤ c*(h 1+h 4-h 2) := mul_nonneg hc hq
    nlinarith [mul_nonneg hA hu]
  · change 0 ≤ (1-(3*b+5*c))*h 2 - c*h 0 + b*h 1 + 2*(b-c)
    nlinarith [mul_nonneg hK hw, mul_nonneg hbc hu, mul_nonneg hb hdiff]
  · change 0 ≤ (1-(3*b+5*c))*h 4 + c*h 0
    exact add_nonneg (mul_nonneg hK hs) (mul_nonneg hc hu)
  · rw [hident.1]
    positivity
  · rw [hident.2.1]
    positivity

theorem pect_terminal_valid {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    Box (pectTerminal d) ∧ PectCone (pectTerminal d) := by
  constructor
  · intro i; fin_cases i <;> simp [pectTerminal, abs_of_nonneg hd] <;> linarith
  · dsimp [PectCone, pectTerminal]
    exact ⟨by norm_num, hd, by norm_num, by norm_num, by linarith, by ring⟩

theorem fork_step_box {a b c : ℝ} (hr : Rates a b c) {h : Vec 2}
    (hh : Box h) : Box (forkStep a b c h) := by
  rcases hr with ⟨hc,hcb,hba,hbudget⟩
  have hb : 0 ≤ b := le_trans hc hcb
  have ha : 0 ≤ a := le_trans hb hba
  intro i; fin_cases i
  · let w : Vec 3 := ![1-(2*a+6*c),c,2*(a-c)]
    let v : Vec 3 := ![h 0,-h 1,1]
    have hw : ∀ j, 0 ≤ w j := by intro j; fin_cases j <;> simp [w] <;> linarith
    have hv : Box v := by
      intro j; fin_cases j <;> simp [v] <;> first | exact hh _ | simpa using hh 1
    have hs : (∑ j, w j) ≤ 1 := by simp [w,Fin.sum_univ_succ]; linarith
    convert weighted_box w v hw hv hs using 1 <;> simp [forkStep,w,v,Fin.sum_univ_succ] <;> ring
  · let w : Vec 3 := ![1-(2*b+6*c),c,2*(b-c)]
    let v : Vec 3 := ![h 1,-h 0,1]
    have hw : ∀ j, 0 ≤ w j := by intro j; fin_cases j <;> simp [w] <;> linarith
    have hv : Box v := by
      intro j; fin_cases j <;> simp [v] <;> first | exact hh _ | simpa using hh 0
    have hs : (∑ j, w j) ≤ 1 := by simp [w,Fin.sum_univ_succ]; linarith
    convert weighted_box w v hw hv hs using 1 <;> simp [forkStep,w,v,Fin.sum_univ_succ] <;> ring

theorem fork_difference (a b c : ℝ) (h : Vec 2) :
    forkStep a b c h 0 - forkStep a b c h 1 =
      (1-(2*a+5*c))*(h 0-h 1) + 2*(a-b)*(1-h 1) := by
  dsimp [forkStep]
  ring

theorem fork_step_cone {a b c : ℝ} (hr : Rates a b c) {h : Vec 2}
    (hh : Box h) (hp : ForkCone h) : ForkCone (forkStep a b c h) := by
  rcases hr with ⟨hc,hcb,hba,hbudget⟩
  rcases hp with ⟨hu,hvu⟩
  have hb : 0 ≤ b := le_trans hc hcb
  have hC : 0 ≤ 1-(2*a+7*c) := by linarith
  have hD : 0 ≤ 1-(2*a+5*c) := by linarith
  have hdiff : 0 ≤ h 0-h 1 := sub_nonneg.mpr hvu
  have hv : 0 ≤ 1-h 1 := by have := (abs_le.mp (hh 1)).2; linarith
  constructor
  · change 0 ≤ (1-(2*a+6*c))*h 0 - c*h 1 + 2*(a-c)
    nlinarith [mul_nonneg hC hu,mul_nonneg hc hdiff]
  · have hn : 0 ≤ forkStep a b c h 0 - forkStep a b c h 1 := by
      rw [fork_difference]
      have hab : 0 ≤ a-b := sub_nonneg.mpr hba
      positivity
    linarith

theorem fork_step_safe {a b c : ℝ} (hr : Rates a b c) (hbias : 3*c ≤ 2*b)
    {h : Vec 2} (hh : Box h) (hp : ForkSafe h) : ForkSafe (forkStep a b c h) := by
  refine ⟨fork_step_cone hr hh hp.1, ?_⟩
  rcases hr with ⟨hc,hcb,hba,hbudget⟩
  have hb : 0 ≤ b := le_trans hc hcb
  have hC : 0 ≤ 1-(2*b+6*c) := by linarith
  have hu : 0 ≤ 1-h 0 := by have := (abs_le.mp (hh 0)).2; linarith
  change 0 ≤ (1-(2*b+6*c))*h 1 - c*h 0 + 2*(b-c)
  nlinarith [mul_nonneg hC hp.2,mul_nonneg hc hu]

theorem fork_terminal_valid {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    Box (forkTerminal d) ∧ ForkSafe (forkTerminal d) := by
  constructor
  · intro i; fin_cases i <;> simp [forkTerminal,abs_of_nonneg hd] <;> linarith
  · dsimp [ForkSafe,ForkCone,forkTerminal]
    exact ⟨⟨by norm_num, hd1⟩, hd⟩

set_option maxHeartbeats 3800000 in
theorem pect_literal_identity (x y z : ℝ) (h : Vec 5) (p : Placement)
    (hp : distinct p) :
    literalDrift (pectRate x y z) (pectLift h) p =
      pectLift (fun i => pectStep x y z h i - h i) p := by
  rcases p with ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [distinct] at hp <;>
    norm_num [literalDrift,pectRate,pectLift,pectStep,jumpValue,replacePos,
      atPos,pairPayoff,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 3800000 in
theorem fork_literal_identity (x y z : ℝ) (h : Vec 2) (p : Placement)
    (hp : distinct p) :
    literalDrift (forkRate x y z) (forkLift h) p =
      forkLift (fun i => forkStep x y z h i - h i) p := by
  rcases p with ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [distinct] at hp <;>
    norm_num [literalDrift,forkRate,forkLift,pectLift,forkStep,jumpValue,replacePos,
      atPos,pairPayoff,Fin.sum_univ_succ] <;> ring

end DistanceLGT
