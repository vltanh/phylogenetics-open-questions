module

public import CasterGTR.ClockCoupling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Path lengths in the sampled rooted quartet -/

@[expose] public noncomputable section

open Wastral Wastral.QuartetSpeciesTree Wastral.HTree
namespace CasterGTR.History.Coupling

abbrev Picks := Fin 3 × Fin 3 × Fin 6

/-- A root choice specifies the unmerged lineage. Its position in
the list depends on which mergers preceded entry into the root. -/
def rootPick (early middle : Bool) (k : Fin 6) (j : Fin 3) : Fin 3 :=
  if early then j + 1 else if middle then ![1,0,2] j
  else if k = 4 then ![0,2,1] j else j

def rootPair (k : Fin 6) : Fin 6 := ![0,1,2,5,4,3] k

def index (b early middle : Bool) (p : Picks) : Picks :=
  (offset b + p.1, rootPick early middle p.2.2 p.2.1, rotate b (rootPair p.2.2))

private theorem index_injective (b early middle : Bool) : Function.Injective (index b early middle) := by
  have hr : ∀ b, Function.Injective (rotate b) := by unfold Function.Injective; decide
  have hp : Function.Injective rootPair := by unfold Function.Injective; decide
  have hj : ∀ e m k, Function.Injective (rootPick e m k) := by unfold Function.Injective; decide
  rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
  simp only [index, Prod.mk.injEq, add_right_inj] at h
  obtain rfl := hp (hr b h.2.2)
  rw [h.1, hj early middle k h.2.1]

/-- For each fixed clock vector the reindexing preserves the uniform
distribution of pair choices, even if some choices go unused. Paper `lem:clocks`. -/
theorem index_bijective (b early middle : Bool) :
    Function.Bijective (index b early middle) :=
  (Finite.injective_iff_bijective).mp (index_injective b early middle)

def payload (a u w d e g : ℝ) (i j : Fin 3) (k : Fin 6) : Draw :=
  (a,u,w,i,fun _ => ![d,e,g],fun _ => j,fun _ => k)

def clocks (h T a u w d e g : ℝ) (i j : Fin 3) (k : Fin 6) : Draw :=
  payload a u w d e g i (rootPick (decide (a < h)) (decide (u < T)) k j) (rootPair k)

def entry (h T : ℝ) : Leaves → ℝ := ![0,0,h,h+T]

def rootPath (v : Leaves → ℝ) (r τ h T : ℝ) (s : ℝ) (x y : Leaves) :=
  v x * (τ-h+entry h T x) + v y * (τ-h+entry h T y) +
    r * (2*s - entry h T x - entry h T y)

def Matches (v : Leaves → ℝ) (r τ T h : ℝ) (a : Draw) (t : HTree) : Prop :=
  ∀ x y : Leaves, x < y →
    distance (draw true 3 v r τ T h a) x y =
      rootPath v r τ h T (t.mrca (catLeafHeight h T (τ-h) (τ-h) τ (τ+T)) {x,y}) x y

variable (v : Leaves → ℝ) (r τ T h a u w d e g : ℝ) (i j : Fin 3) (k : Fin 6)

private theorem earlyBoth (ha : a < h) (hw : w < T) :
    Matches v r τ T h (clocks h T a u w d e g i j k) (catHTree h T a w u d e g i j k) := by
  intro x y hxy
  dsimp only [distance, draw, clocks, payload, catHTree, finish, rootPath, entry]
  simp only [ha,hw,ite_true,min_eq_left ha.le, shift, Sources.clock, Matrix.cons_val_zero]
  fin_cases x <;> fin_cases y <;> try exact False.elim (by revert hxy; decide)
  all_goals simp +decide [Fin.reduceFinMk,Finset.insert_subset_iff]
  all_goals ring

set_option maxHeartbeats 1000000 in
private theorem earlyOne (ha : a < h) (hw : ¬w < T) :
    Matches v r τ T h (clocks h T a u w d e g i j k) (catHTree h T a w u d e g i j k) := by
  intro x y hxy
  dsimp only [distance, draw, clocks, payload, catHTree, finish, rootPath, entry]
  simp only [ha,hw,ite_true,ite_false,min_eq_left ha.le, shift, attach, Pi.add_apply, lastThree,
    Sources.clock, Sources.pick3, rootPick, decide_true, rootThree]
  fin_cases j <;> fin_cases x <;> fin_cases y <;> try exact False.elim (by revert hxy; decide)
  all_goals simp +decide [Fin.reduceFinMk,Finset.insert_subset_iff,mergeThree]
  all_goals ring

set_option maxHeartbeats 1200000 in
private theorem middleBoth (ha : ¬a < h) (hu : u < T) (hw : u + w < T) :
    Matches v r τ T h (clocks h T a u w d e g i j k) (catHTree h T a w u d e g i j k) := by
  intro x y hxy
  have hv : w < T-u := by linarith
  dsimp only [distance, draw, clocks, payload, catHTree, boundary, finish, rootPath, entry]
  simp only [ha,hu,hw,hv,ite_true,ite_false,min_eq_right (not_lt.mp ha), shift, ingroup,
    Sources.clock]
  fin_cases i <;> fin_cases x <;> fin_cases y <;> try exact False.elim (by revert hxy; decide)
  all_goals simp +decide [Fin.reduceFinMk,Finset.insert_subset_iff,mergeThree]
  all_goals ring

set_option maxHeartbeats 3500000 in
private theorem middleOne (ha : ¬a < h) (hu : u < T) (hw : ¬u + w < T) :
    Matches v r τ T h (clocks h T a u w d e g i j k) (catHTree h T a w u d e g i j k) := by
  intro x y hxy
  have hv : ¬w < T-u := by linarith
  dsimp only [distance, draw, clocks, payload, catHTree, boundary, finish, rootPath, entry]
  simp only [ha,hu,hw,hv,ite_true,ite_false,min_eq_right (not_lt.mp ha), shift, ingroup, attach,
    Pi.add_apply, lastThree, Sources.clock, Sources.pick3, rootPick, decide_true,
    decide_false, rootThree]
  fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
    try exact False.elim (by revert hxy; decide)
  all_goals simp +decide [Fin.reduceFinMk,Finset.insert_subset_iff,mergeThree]
  all_goals ring

set_option maxHeartbeats 7500000 in
private theorem allLate (ha : ¬a < h) (hu : ¬u < T) :
    Matches v r τ T h (clocks h T a u w d e g i j k) (catHTree h T a w u d e g i j k) := by
  intro x y hxy
  dsimp only [distance, draw, clocks, payload, catHTree, boundary, rootPath, entry]
  simp only [ha,hu,ite_false,min_eq_right (not_lt.mp ha), ingroup, lastFour, attach,
    Pi.add_apply, lastThree, Sources.clock, Sources.pick3, Sources.pick4, rootPick, decide_false,
    rootFour, rootThree]
  fin_cases k <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
    try exact False.elim (by revert hxy; decide)
  all_goals simp +decide [Fin.reduceFinMk,Finset.insert_subset_iff,mergeFour,mergeThree]
  all_goals ring

private theorem canonical_paths :
    Matches v r τ T h (clocks h T a u w d e g i j k) (catHTree h T a w u d e g i j k) := by
  by_cases ha : a < h
  · by_cases hw : w < T
    · exact earlyBoth _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hw
    · exact earlyOne _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hw
  by_cases hu : u < T
  · by_cases hw : u+w < T
    · exact middleBoth _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hu hw
    · exact middleOne _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hu hw
  exact allLate _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hu

def coupled (b : Bool) (h T : ℝ) (ω : Sources) : Draw :=
  let p := index b (decide (ω.clock 0 0 < h)) (decide (ω.clock 1 1 < T))
    (ω.pick3 1, ω.pick3 2, ω.pick4 2)
  payload (ω.clock 0 0) (ω.clock 1 1) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1)
    (ω.clock 2 2) p.1 p.2.1 p.2.2

/-- Every leaf distance in the compact sampler is the sum of the two
terminal segments and the ancestral times up to the common ancestor
in the recursively sampled rooted gene tree. Paper `lem:clocks`. -/
theorem rooted_distance (b : Bool) (o : Leaves) {τ h T : ℝ} (hh : 0 ≤ h)
    (hτ : h ≤ τ) (hT : 0 ≤ T) {ω : Sources} (hω : PosClocks ω) (x y : Leaves) (hxy : x < y) :
    distance (draw b o v r τ T h (coupled b h T ω)) (label b o x) (label b o y) =
      rootPath (v ∘ label b o) r τ h T
        (((caterpillar h T (τ-h) (τ-h) τ (τ+T)).geneTree ω).mrcaHeight {x,y}) x y := by
  have hS : (caterpillar h T (τ-h) (τ-h) τ (τ+T)).IsValid :=
    ⟨hh,hT,sub_nonneg.mpr hτ,sub_nonneg.mpr hτ,hh.trans hτ,add_nonneg (hh.trans hτ) hT⟩
  rw [mrcaHeight_of_term (geneTree_caterpillar _ _ _ _ _ _ _)
    (catTerm_wellTimed hS hω) (catHTree_leafs _ _ _ _ _ _ _ _ _ _ _) (Finset.insert_nonempty _ _)]
  let D := clocks h T (ω.clock 0 0) (ω.clock 1 1) (ω.clock 1 0)
    (ω.clock 2 0) (ω.clock 2 1) (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)
  exact ((moved_draw b o v r τ T h D).distance_eq x y).trans
    (canonical_paths _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y hxy)

end CasterGTR.History.Coupling
