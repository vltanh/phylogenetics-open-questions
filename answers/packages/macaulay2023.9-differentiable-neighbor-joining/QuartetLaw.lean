module
public import TreeLikelihood
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public noncomputable section
namespace NeighborGradient.QuartetLaw
open DecoderFibres.NJ Finset Filter
open scoped Topology

def fourTable (a b c d e f : ℝ) : Table ℝ := fun i j=>
  let rows : List (List ℝ) := [[0,a,b,c],[a,0,d,e],[b,d,0,f],[c,e,f,0]]
  ((rows.getD i []).getD j 0)

def chosen (tr : List Pair) : ℝ := if tr=[(0,1)] ∨ tr=[(2,3)] then 1 else 0

/-- The exact probability of split 01|23. Its competitor gaps are S1−S0
and S2−S0 for the three four-point sums of the original dissimilarities. -/
def splitChance (β g h : ℝ) := 1/(1+Real.exp (-β*g)+Real.exp (-β*h))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem four_taxon_law (β a b c d e f : ℝ) :
    walk β chosen 1 [] [0,1,2,3] 4 (fourTable a b c d e f)=
      splitChance β ((b+e)-(a+f)) ((c+d)-(a+f)) := by
  let live := [0,1,2,3]
  let D := fourTable a b c d e f
  let C := -b-c-d-e
  let g := (b+e)-(a+f)
  let h := (c+d)-(a+f)
  have sc (p:Pair) (mem:p∈pairs live) : score live D p =
      if p=(0,1) ∨ p=(2,3) then C else if p=(0,2) ∨ p=(1,3) then C+g else C+h := by
    simp [live,pairs] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [score,total,live,D,fourTable,C,g,h,Rat.smul_def] <;> ring
  have raw : walk β chosen 1 [] live 4 D =
      (2*boltz β C)/(2*boltz β C+2*boltz β (C+g)+2*boltz β (C+h)) := by
    change mix (pairs live).toFinset β (score live D) (fun p=>chosen [p]) = _
    unfold mix normalizer
    have all : pairs live = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] := rfl
    have s01 := sc (0,1) (by rw [all]; decide)
    have s02 := sc (0,2) (by rw [all]; decide)
    have s03 := sc (0,3) (by rw [all]; decide)
    have s12 := sc (1,2) (by rw [all]; decide)
    have s13 := sc (1,3) (by rw [all]; decide)
    have s23 := sc (2,3) (by rw [all]; decide)
    simp [all,s01,s02,s03,s12,s13,s23,chosen]
    ring
  rw [show walk β chosen 1 [] [0,1,2,3] 4 (fourTable a b c d e f)=_ from raw]
  have add (z : ℝ) : boltz β (C+z) = boltz β C*Real.exp (-β*z) := by
    simp [boltz,mul_add,Real.exp_add]
  change _ = splitChance β g h
  rw [add g,add h]
  have positive : 0<boltz β C := Real.exp_pos _
  unfold splitChance
  field_simp

/-- In the transition layer the competing gap varies at speed 1/β. At a
positive distance from the third resolution, the limiting profile is logistic. -/
theorem wall_limit (z h : ℝ) (third : 0<h) :
    Tendsto (fun β=>splitChance β (z/β) h) atTop (𝓝 (1/(1+Real.exp (-z)))) := by
  have vanish : Tendsto (fun β:ℝ=>Real.exp (-β*h)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simpa only [neg_mul,Function.comp_def,id_eq] using (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const third))
  have e : (fun β:ℝ=>splitChance β (z/β) h) =ᶠ[atTop]
      (fun β=>1/(1+Real.exp (-z)+Real.exp (-β*h))) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β pos
    simp only [splitChance]; congr 3; field_simp
  apply Filter.Tendsto.congr' e.symm
  simpa only [add_zero,Pi.div_def] using tendsto_const_nhds.div (tendsto_const_nhds.add vanish)
    (by positivity : 1+Real.exp (-z)+0≠0)

theorem split_slope (β g h : ℝ) :
    HasDerivAt (fun z=>splitChance β z h)
      (β*Real.exp (-β*g)/(1+Real.exp (-β*g)+Real.exp (-β*h))^2) g := by
  have den := (((hasDerivAt_id g).const_mul (-β)).exp.const_add 1).add_const (Real.exp (-β*h))
  have nz : 1+Real.exp (-β*g)+Real.exp (-β*h) ≠ 0 := by positivity
  apply ((hasDerivAt_const g (1:ℝ)).div den nz).congr_deriv
  simp [id_eq]; ring

/-- A genuine two-way tie realizes linear gradient growth with coefficient 1/4. -/
theorem wall_slope (h : ℝ) (third : 0<h) :
    Tendsto (fun β=>deriv (fun g=>splitChance β g h) 0 / β) atTop (𝓝 (1/4:ℝ)) := by
  have vanish : Tendsto (fun β:ℝ=>Real.exp (-β*h)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    simpa only [neg_mul,Function.comp_def,id_eq] using (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const third))
  have eq : (fun β=>deriv (fun g=>splitChance β g h) 0 / β) =ᶠ[atTop]
      (fun β=>1/(2+Real.exp (-β*h))^2) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β pos
    rw [(split_slope β 0 h).deriv]; simp only [mul_zero,Real.exp_zero,mul_one,one_add_one_eq_two]
    field_simp
  apply Filter.Tendsto.congr' eq.symm
  have limit := (tendsto_const_nhds (x:=(1:ℝ))).div ((tendsto_const_nhds.add vanish).pow 2)
    (by norm_num : ((2:ℝ)+0)^2≠0)
  norm_num [Pi.div_def] at limit ⊢; exact limit

end NeighborGradient.QuartetLaw
