module

public import SplitTest.MixtureDefs
public import SplitTest.Example
public import SplitTest.EqualInput
public import SplitTest.Products

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

theorem quartet_regular : Regular quartetFactors := by
  intro i
  fin_cases i <;> norm_num [quartetFactors]

variable (G : Type) [Fintype G] [AddCommGroup G]

theorem mixture_law : Law (mixture G) := by
  have law := mutation_law (G:=G) quartet_regular
  refine ⟨fun x => mul_nonneg (by norm_num) (law.1 _),?_⟩
  simp only [mixture,Fintype.sum_prod_type,Fintype.sum_bool,← mul_sum,law.2]
  norm_num

variable [Nontrivial G]

theorem mixture_mean (a b : Slot) :
    meanTable (mixture G) (mixtureScore G) a b =
      1/2 * signal (quartetCuts true) quartetFactors a b +
      1/2 * signal (quartetCuts false) quartetFactors a b := by
  rw [← score_mean G quartet_regular,← score_mean G quartet_regular]
  simp only [meanTable,avg,mixture,mixtureScore,Fintype.sum_prod_type,Fintype.sum_bool,
    mul_assoc,← mul_sum]
  rw [mul_add]

theorem mixture_unit : UnitTable (meanTable (mixture G) (mixtureScore G)) := by
  intro a b
  rw [mixture_mean]
  obtain ⟨l,r⟩ := unit_signal quartet_regular (quartetCuts false) a b
  obtain ⟨ll,rr⟩ := unit_signal quartet_regular (quartetCuts true) a b
  constructor <;> linarith

theorem mixture_means : ExampleMeans (meanTable (mixture G) (mixtureScore G))
    (false,false) (true,true) (false,true) (true,false) := by
  norm_num [ExampleMeans,Four,mixture_mean,signal,Fin.prod_univ_succ,cutFactor,
    quartetCuts,quartetFactors]

theorem dna_miss {n : ℕ} (four : Fintype.card G = 4) (enough : 600 ≤ n) :
    chance (iid n (mixture G)) (fun x => ¬scan (mixtureScore G) (1/10) x) ≤ 1/50 := by
  have scale : RangeScale (mixtureScore G) (2/3) :=
    ⟨by norm_num,fun x => (dna_scale four (quartetCuts x.1)).2 x.2⟩
  exact (quartet_example enough (by simp [Slot]) (mixture_law G) scale (mixture_unit G)).2
    _ _ _ _ (mixture_means G)

end SplitTest
