import SackinProbabilities

namespace SackinProbabilities
open Finset

/-- Probability of the fixed unordered bipartition whose smaller-label side
has `a+1` leaves, including either orientation of the daughter clades:
uniform root split size, followed by a uniform taxon subset of that size. -/
def labelledSplit (a b : ℕ) : ℚ :=
  2 / ((a+b+1:ℚ)*((a+b+2).choose (a+1):ℚ))

def labelledYuleTree : Plane → ℚ
  | .nil => 1
  | .node _ l r => labelledSplit l.numNodes r.numNodes * labelledYuleTree l * labelledYuleTree r

def labelledYule {n : ℕ} (z : Colless.Labelled n) : ℚ := labelledYuleTree z.1.val

/-- Uniform labelling multiplies every plane probability at size n+1 by
the same factor when the two daughter orders are forgotten. -/
theorem labelled_yule_factor (z : Plane) :
    labelledYuleTree z = yule z * (2:ℚ)^z.numNodes/(z.numNodes+1).factorial := by
  induction z with
  | nil => simp [labelledYuleTree,yule]
  | node u l r il ir =>
    let a := l.numNodes
    let b := r.numNodes
    have fact : ((a+b+2).choose (a+1):ℚ)*(a+1).factorial*(b+1).factorial = (a+b+2).factorial := by
      exact_mod_cast (show (a+b+2).choose (a+1)*(a+1).factorial*(b+1).factorial=(a+b+2).factorial by
        rw [show a+b+2=(a+1)+(b+1) by omega]
        rw [Nat.choose_symm_add]
        exact Nat.add_choose_mul_factorial_mul_factorial _ _)
    rw [labelledYuleTree,il,ir,yule]
    change 2/((a+b+1:ℚ)*((a+b+2).choose (a+1):ℚ))*(yule l*2^a/(a+1).factorial)*
      (yule r*2^b/(b+1).factorial) = yule l*yule r/(a+b+1:ℚ)*2^(a+b+1)/(a+b+2).factorial
    have choose : 0<((a+b+2).choose (a+1):ℚ) := by exact_mod_cast Nat.choose_pos (show a+1≤a+b+2 by omega)
    rw [←fact,pow_succ,pow_add]
    field_simp;ring

theorem labelled_yule_probability {n : ℕ} (z : Colless.Labelled n) :
    labelledYule z = yule z.1.val * (2:ℚ)^n/(n+1).factorial := by
  rw [labelledYule,labelled_yule_factor,Tree.mem_treesOfNumNodesEq.mp z.1.property]

private theorem split_probability (a b : ℕ) :
    ((a+b+1).choose a:ℚ)*labelledSplit a b=2*(a+1:ℚ)/((a+b+1:ℚ)*(a+b+2:ℚ)) := by
  have fac : (a+b+2:ℚ)*((a+b+1).choose a:ℚ) = ((a+b+2).choose (a+1):ℚ)*(a+1:ℚ) := by
    exact_mod_cast Nat.succ_mul_choose_eq (a+b+1) a
  have c : 0<((a+b+2).choose (a+1):ℚ) := by exact_mod_cast Nat.choose_pos (show a+1≤a+b+2 by omega)
  unfold labelledSplit
  have np : 0<(a+b+1:ℚ) := by positivity
  have mp : 0<(a+b+2:ℚ) := by positivity
  field_simp
  linear_combination 2*(a+b+1:ℚ)*fac

private theorem labelled_tree_total (n : ℕ) :
    ∑ z∈allTrees n,count z*labelledYuleTree z=1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [count,Colless.Assignments,labelledYuleTree]
    | succ n =>
      change (∑ z∈Tree.treesOfNumNodesEq (n+1),count z*labelledYuleTree z)=1
      rw [Tree.treesOfNumNodesEq_succ,sum_biUnion]
      · have term (a b : ℕ) (eq : a+b=n) :
            ∑ z∈Tree.pairwiseNode (allTrees a) (allTrees b),count z*labelledYuleTree z =
              2*(a+1:ℚ)/((n+1:ℚ)*(n+2:ℚ)) := by
          rw [sum_pairs]
          trans ∑ x∈allTrees a,∑ y∈allTrees b,
            (((a+b+1).choose a:ℚ)*labelledSplit a b)*
              ((count x*labelledYuleTree x)*(count y*labelledYuleTree y))
          · refine sum_congr rfl fun l hl=>sum_congr rfl fun r hr=>?_
            rw [count_node,labelledYuleTree,Tree.mem_treesOfNumNodesEq.mp hl,Tree.mem_treesOfNumNodesEq.mp hr];ring
          · simp_rw [← mul_sum]
            rw [←sum_mul,ih a (by omega),ih b (by omega),split_probability]
            simp only [mul_one,one_mul]
            push_cast [←eq];ring
        let g (p : ℕ×ℕ) : ℚ := 2*(p.1+1:ℚ)/((n+1:ℚ)*(n+2:ℚ))
        change _ = (1:ℚ)
        trans ∑ p∈antidiagonal n,g p
        · exact sum_congr rfl fun p hp=>term _ _ (mem_antidiagonal.mp hp)
        · have sym := Finset.Nat.sum_antidiagonal_swap (n:=n) (f:=g)
          have add : (∑ p∈antidiagonal n,g p.swap)+(∑ p∈antidiagonal n,g p)=2 := by
            rw [←sum_add_distrib]
            calc
              _ = ∑ _p∈antidiagonal n,(2/(n+1:ℚ)) := by
                refine sum_congr rfl fun p hp=>?_
                have e : (p.1:ℚ)+p.2=n := by exact_mod_cast mem_antidiagonal.mp hp
                dsimp [g];field_simp;linear_combination 2*(n+1:ℚ)*e
              _ = 2 := by simp;field_simp
          rw [sym] at add;linarith
      · simp_rw [Set.PairwiseDisjoint,Set.Pairwise,disjoint_left]
        aesop

theorem labelled_yule_normalized (n : ℕ) : ∑ z : Colless.Labelled n,labelledYule z=1 := by
  rw [Fintype.sum_sigma]
  change (∑ z:↥(allTrees n),∑ _x:Colless.Assignments z.val,labelledYuleTree z.val)=1
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact (sum_attach (allTrees n) (fun z=>count z*labelledYuleTree z)).trans (labelled_tree_total n)

end SackinProbabilities
