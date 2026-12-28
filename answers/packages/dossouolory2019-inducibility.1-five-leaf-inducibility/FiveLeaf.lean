module
public import Growth.Basic
public import Mathlib.Tactic
@[expose] public section
open scoped BigOperators
open LeafGrowth

namespace FiveLeaf

/-- The coordinates distinguish the tips even when the two daughter trees are isomorphic. -/
def Tip : Tree → Type
  | .leaf => Unit
  | .node a b => Tip a ⊕ Tip b

/-- Each bit says whether the corresponding taxon was sampled. -/
def Selection : Tree → Type
  | .leaf => Bool
  | .node a b => Selection a × Selection b

noncomputable instance selFinite (T : Tree) : Fintype (Selection T) := by
  induction T with
  | leaf => exact inferInstanceAs (Fintype Bool)
  | node a b ha hb => letI := ha; letI := hb; exact inferInstanceAs (Fintype (Selection a × Selection b))

def selectionEquiv : (T : Tree) → Selection T ≃ (Tip T → Bool)
  | .leaf => { toFun := fun x _ => x,invFun := fun f => f (),left_inv := fun _ => rfl,
               right_inv := fun _ => funext fun ⟨⟩ => rfl }
  | .node a b => (Equiv.prodCongr (selectionEquiv a) (selectionEquiv b)).trans
       (Equiv.sumArrowEquivProdArrow (Tip a) (Tip b) Bool).symm

inductive Kind | empty | one | pair | b4 | a5 | other deriving DecidableEq

def merge : Kind → Kind → Kind
  | .empty,k | k,.empty => k
  | .one,.one => .pair
  | .pair,.pair => .b4
  | .one,.b4 | .b4,.one => .a5
  | _,_ => .other

def classify : (T : Tree) → Selection T → Kind
  | .leaf,s => bif (s : Bool) then .one else .empty
  | .node a b,s => merge (classify a s.1) (classify b s.2)

def hit (k i : Kind) : ℝ := if k=i then 1 else 0

/-- The multiplicity is the number of literal selections whose induced tree has the specified kind. -/
noncomputable def count (T : Tree) (k : Kind) : ℝ := ∑ s : Selection T, hit k (classify T s)

private theorem prodSum {a b : Tree} (f : Selection a → ℝ) (g : Selection b → ℝ) :
    (∑ s : Selection a × Selection b, f s.1 * g s.2) = (∑ i,f i)*(∑ j,g j) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp_rw [Finset.mul_sum]

private theorem count_node (a b : Tree) (k : Kind) (p : List (Kind × Kind))
    (eq : ∀ i j, hit k (merge i j) = (p.map fun (x,y) => hit x i * hit y j).sum) :
    count (.node a b) k = (p.map fun (x,y) => count a x * count b y).sum := by
  change (∑ s : Selection a × Selection b, hit k (merge (classify a s.1) (classify b s.2)))=_
  simp_rw [eq]
  clear eq
  induction p with
  | nil => simp
  | cons h l ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]
    exact congrArg (fun z => z + _) (prodSum (a:=a) (b:=b) (fun s => hit h.1 (classify a s)) (fun s => hit h.2 (classify b s)))

theorem counts (a b : Tree) :
    count (.node a b) .empty = count a .empty * count b .empty ∧
    count (.node a b) .one = count a .one * count b .empty + count a .empty * count b .one ∧
    count (.node a b) .pair = count a .pair * count b .empty + count a .empty * count b .pair +
      count a .one * count b .one ∧
    count (.node a b) .b4 = count a .b4 * count b .empty + count a .empty * count b .b4 +
      count a .pair * count b .pair ∧
    count (.node a b) .a5 = count a .a5 * count b .empty + count a .empty * count b .a5 +
      count a .one * count b .b4 + count a .b4 * count b .one := by
  have go := count_node a b
  constructor
  · simpa using go .empty [(.empty,.empty)] (by intro i j; cases i <;> cases j <;> norm_num [hit,merge])
  constructor
  · simpa using go .one [(.one,.empty),(.empty,.one)] (by intro i j; cases i <;> cases j <;> norm_num [hit,merge])
  constructor
  · simpa [add_assoc] using go .pair [(.pair,.empty),(.empty,.pair),(.one,.one)]
      (by intro i j; cases i <;> cases j <;> norm_num [hit,merge])
  constructor
  · simpa [add_assoc] using go .b4 [(.b4,.empty),(.empty,.b4),(.pair,.pair)]
      (by intro i j; cases i <;> cases j <;> norm_num [hit,merge])
  · simpa [add_assoc] using go .a5 [(.a5,.empty),(.empty,.a5),(.one,.b4),(.b4,.one)]
      (by intro i j; cases i <;> cases j <;> norm_num [hit,merge])

theorem count_leaf (k : Kind) : count .leaf k = hit k .empty + hit k .one := by
  change (∑ s : Bool, hit k (bif (s : Bool) then .one else .empty))=_
  rw [Fintype.sum_bool];simp [add_comm]

/-- Host mass, measured in leaves before rescaling. -/
def mass (T : Tree) : ℝ := leaves T

@[simp] theorem mass_leaf : mass .leaf =1 := by simp [mass,leaves]
@[simp] theorem mass_node (a b : Tree) : mass (.node a b)=mass a+mass b := by simp [mass,leaves]
theorem mass_pos (T : Tree) : 0 < mass T := by induction T <;> simp_all; positivity
theorem mass_one_le (T : Tree) : 1 ≤ mass T := by induction T <;> simp_all; linarith

theorem small_counts (T : Tree) : count T .empty=1 ∧ count T .one=mass T ∧
    count T .pair=mass T*(mass T-1)/2 := by
  induction T with
  | leaf => norm_num [count_leaf,hit]
  | node a b ha hb =>
    obtain ⟨e,o,p,_,_⟩ := counts a b
    simp only [ha.1,hb.1,ha.2.1,hb.2.1,ha.2.2,hb.2.2,mass_node] at *
    exact ⟨by simpa using e,by simpa using o,by rw [p];ring⟩

/-- A fifth external tip may be chosen from any of the other N−|T| tips. -/
noncomputable def exact (N : ℝ) (T : Tree) := 4*(count T .a5 + (N-mass T)*count T .b4)

theorem exact_node (N : ℝ) (a b : Tree) : exact N (.node a b) = exact N a + exact N b +
    (N-mass (.node a b))*(mass a*(mass a-1))*(mass b*(mass b-1)) := by
  obtain ⟨_,_,_,q,f⟩ := counts a b
  simp only [exact,f,q,(small_counts a).1,(small_counts b).1,(small_counts a).2.1,
    (small_counts b).2.1,(small_counts a).2.2,(small_counts b).2.2,mass_node]
  ring

theorem exact_leaf (N : ℝ) : exact N .leaf=0 := by norm_num [exact,count_leaf,hit]

end FiveLeaf
