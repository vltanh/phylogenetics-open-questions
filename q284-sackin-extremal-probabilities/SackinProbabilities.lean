import DepthIndices
import Colless
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

namespace SackinProbabilities
open Finset

abbrev Plane := Tree Unit
abbrev allTrees := Tree.treesOfNumNodesEq

def shape : Plane → DepthIndices.Tree
  | .nil => .leaf
  | .node _ l r => .fork (shape l) (shape r)

@[simp] theorem shape_leaves (z : Plane) : DepthIndices.leaves (shape z)=z.numNodes+1 := by
  induction z with
  | nil => rfl
  | node _ l r il ir => simp [shape,DepthIndices.leaves,Tree.numNodes,il,ir]; omega

def bounded : ℕ → Plane → Prop
  | 0, .nil => True
  | 0, .node _ l r => l=.nil ∧ r=.nil
  | _+1, .nil => False
  | k+1, .node _ l r => bounded k l ∧ bounded k r

private theorem reaches (z : Plane) (P : ℕ → Prop) (a : ℕ) (h : DepthIndices.every P (shape z) a) :
    ∃ b, a≤b ∧ P b := by
  induction z generalizing a with
  | nil => exact ⟨a,le_rfl,h⟩
  | node _ l r il _ =>
    obtain ⟨b,hb,yes⟩ := il (a+1) h.1
    exact ⟨b,by omega,yes⟩

private theorem one_band (z : Plane) (a : ℕ) :
    DepthIndices.every (fun b=>b=a ∨ b=a+1) (shape z) (a+1) ↔ z=.nil := by
  cases z with
  | nil => simp [shape,DepthIndices.every]
  | node _ l r =>
    constructor
    · intro h
      obtain ⟨b,hb,eq⟩ := reaches l _ (a+2) h.1
      omega
    · simp

theorem bounded_iff (k : ℕ) (z : Plane) (a : ℕ) : bounded k z ↔
    DepthIndices.every (fun b=>b=a+k ∨ b=a+k+1) (shape z) a := by
  induction k generalizing z a with
  | zero =>
    cases z with
    | nil => simp [bounded,shape,DepthIndices.every]
    | node _ l r => simp [bounded,shape,DepthIndices.every,one_band]
  | succ k ih =>
    cases z with
    | nil => simp [bounded,shape,DepthIndices.every]; omega
    | node _ l r =>
      simp only [bounded,shape,DepthIndices.every]
      rw [show a+(k+1)=(a+1)+k by omega]
      exact and_congr (ih l (a+1)) (ih r (a+1))

def layer : ℕ → ℕ → Finset Plane
  | 0,t => if t=0 then {.nil} else if t=1 then {.node () .nil .nil} else ∅
  | k+1,t => (antidiagonal t).biUnion fun p => Tree.pairwiseNode (layer k p.1) (layer k p.2)

private theorem layer_node (k t : ℕ) (l r : Plane) :
    Tree.node () l r ∈ layer (k+1) t ↔
      ∃ a b, a+b=t ∧ l∈layer k a ∧ r∈layer k b := by
  classical
  simp [layer,Tree.pairwiseNode,Finset.mem_antidiagonal]

private theorem lower_size {k : ℕ} {t : Plane} (h : bounded k t) : 2^k ≤ t.numNodes+1 := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    cases t with
    | nil => exact False.elim h
    | node _ l r =>
      have a := ih h.1; have b := ih h.2
      rw [pow_succ,Tree.numNodes]; omega

theorem mem_layer (k t : ℕ) (z : Plane) :
    z ∈ layer k t ↔ bounded k z ∧ z.numNodes+1=2^k+t := by
  induction k generalizing t z with
  | zero =>
    cases z with
    | nil => by_cases h:t=0 <;> by_cases j:t=1 <;> simp [layer,h,j,bounded,Tree.numNodes]
    | node u l r =>
      cases u
      by_cases h:t=0 <;> by_cases j:t=1 <;> simp [layer,h,j,bounded,Tree.numNodes] <;>
        exact fun hl hr => by subst l; subst r; simp <;> omega
  | succ k ih =>
    cases z with
    | nil => simp [layer,Tree.pairwiseNode,bounded]
    | node u l r =>
      cases u
      rw [layer_node]
      simp only [ih,bounded,Tree.numNodes,pow_succ]
      constructor
      · rintro ⟨a,b,ab,⟨bl,sl⟩,br,sr⟩
        exact ⟨⟨bl,br⟩,by omega⟩
      · rintro ⟨⟨bl,br⟩,sz⟩
        have fl := lower_size bl
        have fr := lower_size br
        exact ⟨l.numNodes+1-2^k,r.numNodes+1-2^k,by omega,⟨bl,by omega⟩,br,by omega⟩

private theorem disjoint_layers (k t : ℕ) :
    Set.PairwiseDisjoint (↑(antidiagonal t) : Set (ℕ×ℕ))
      (fun p => Tree.pairwiseNode (layer k p.1) (layer k p.2)) := by
  classical
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ ne
  apply disjoint_left.mpr
  rintro z h₁ h₂
  obtain ⟨p,mp,rfl⟩ := mem_map.mp h₁
  obtain ⟨q,mq,eq⟩ := mem_map.mp h₂
  obtain ⟨x,y⟩ := p
  obtain ⟨x',y'⟩ := q
  change Tree.node () x' y'=Tree.node () x y at eq
  cases eq
  obtain ⟨m₁,m₂⟩ := mem_product.mp mp
  obtain ⟨m₃,m₄⟩ := mem_product.mp mq
  have l₁ := ((mem_layer k a x).mp m₁).2
  have l₂ := ((mem_layer k c x).mp m₃).2
  have r₁ := ((mem_layer k b y).mp m₂).2
  have r₂ := ((mem_layer k d y).mp m₄).2
  exact ne (Prod.ext (by omega) (by omega))

theorem layer_card (k t : ℕ) : (layer k t).card=(2^k).choose t := by
  induction k generalizing t with
  | zero =>
    cases t with
    | zero => simp [layer]
    | succ t => cases t with
      | zero => simp [layer]
      | succ t => simp [layer,Nat.choose_eq_zero_of_lt (by omega : 1<t+2)]
  | succ k ih =>
    rw [layer,card_biUnion (disjoint_layers ..),pow_succ,Nat.mul_two,Nat.add_choose_eq]
    exact sum_congr rfl (fun p _ => by simp [Tree.pairwiseNode,ih])

/-- Yule--Harding probability of a particular plane tree. Its root split size
is uniform, and the two daughter trees are independent. -/
def yule : Plane → ℚ
  | .nil => 1
  | .node _ l r => yule l * yule r / (l.numNodes+r.numNodes+1 : ℚ)

private theorem sum_pairs (L R : Finset Plane) (f : Plane → ℚ) :
    ∑ z ∈ Tree.pairwiseNode L R,f z = ∑ l ∈ L, ∑ r ∈ R, f (.node () l r) := by
  rw [Tree.pairwiseNode,sum_map,sum_product]; rfl

private theorem root_sum (L R : Finset Plane) (a b : ℕ)
    (hl : ∀ z∈L,z.numNodes=a) (hr : ∀ z∈R,z.numNodes=b) :
    ∑ z ∈ Tree.pairwiseNode L R,yule z =
      (∑ z ∈ L,yule z)*(∑ z∈R,yule z)/(a+b+1:ℚ) := by
  rw [sum_pairs]
  simp only [yule]
  simp_rw [Finset.sum_congr rfl (fun l h => Finset.sum_congr rfl (fun r hh =>
    show yule l*yule r/(l.numNodes+r.numNodes+1:ℚ) = yule l*yule r/(a+b+1:ℚ) by rw [hl _ h,hr _ hh]))]
  simp [sum_div, mul_sum, sum_mul]
  rw [sum_comm]

theorem yule_normalized (n : ℕ) : ∑ z ∈ allTrees n,yule z = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [yule]
    | succ n =>
      change (∑ z∈Tree.treesOfNumNodesEq (n+1),yule z)=1
      rw [Tree.treesOfNumNodesEq_succ,sum_biUnion]
      · calc
          _ = ∑ _p ∈ antidiagonal n,(1/(n+1:ℚ)) := by
            apply sum_congr rfl
            intro p hp
            have eq := mem_antidiagonal.mp hp
            rw [root_sum _ _ p.1 p.2 (fun _ h=>Tree.mem_treesOfNumNodesEq.mp h)
              (fun _ h=>Tree.mem_treesOfNumNodesEq.mp h),ih _ (by omega),ih _ (by omega)]
            norm_cast; simp [eq]
          _ = 1 := by simp; field_simp
      · simp_rw [Set.PairwiseDisjoint,Set.Pairwise,disjoint_left]
        aesop

/-- The minimum-event probability as a dyadic budget convolution, including
the empty (out-of-range) budgets. -/
def Z : ℕ → ℕ → ℚ
  | 0,t => if t≤1 then 1 else 0
  | k+1,t => (∑ p ∈ antidiagonal t,Z k p.1 * Z k p.2)/(2^(k+1)+t-1:ℚ)

theorem yule_layer (k t : ℕ) : (∑ z ∈ layer k t,yule z) = Z k t := by
  induction k generalizing t with
  | zero =>
    cases t with
    | zero => simp [layer,Z,yule]
    | succ t => cases t with
      | zero => simp [layer,Z,yule,Tree.numNodes]
      | succ t => simp [layer,Z]
  | succ k ih =>
    rw [layer,sum_biUnion (disjoint_layers ..),Z,Finset.sum_div]
    apply sum_congr rfl
    rintro ⟨a,b⟩ hp
    have eq := mem_antidiagonal.mp hp
    have ppos : 0<2^k := by positivity
    have hl (z) (hz : z∈layer k a) : z.numNodes=2^k+a-1 := by have := ((mem_layer k a z).mp hz).2; omega
    have hr (z) (hz : z∈layer k b) : z.numNodes=2^k+b-1 := by have := ((mem_layer k b z).mp hz).2; omega
    rw [root_sum _ _ _ _ hl hr,ih,ih]
    congr 1
    push_cast [Nat.cast_sub (by omega : 1≤2^k+a),Nat.cast_sub (by omega : 1≤2^k+b)]
    norm_cast at eq
    have eq' : (a:ℚ)+b=t := by exact_mod_cast eq
    rw [pow_succ]; linarith


/-- Minimize the sum of leaf depths among all rooted full binary trees of this size. -/
def isMinimum (z : Plane) : Prop := ∀ r : DepthIndices.Tree,
    DepthIndices.leaves r = z.numNodes+1 →
    DepthIndices.score (fun i=>i) (shape z) 0 ≤ DepthIndices.score (fun i=>i) r 0

private theorem depth_strict : StrictMono (fun i => DepthIndices.increment (fun d => (d:ℝ)) (i+1)) := by
  intro a b h
  simp only [DepthIndices.increment,Nat.cast_add,Nat.cast_one]
  exact_mod_cast (show (2:ℤ)*(a+1+1)-(a+1)<2*(b+1+1)-(b+1) by omega)

private theorem opt_eq {k : ℕ} (hk : 1≤k) (r : DepthIndices.Tree) (hr : 2≤DepthIndices.leaves r) :
    DepthIndices.score (fun i=>i) r 0=DepthIndices.optimum (fun i=>i) k (DepthIndices.leaves r) ↔
    DepthIndices.band r k := by
  cases r with
  | leaf => simp [DepthIndices.leaves] at hr
  | fork l r => exact DepthIndices.equality_iff depth_strict hk l r

private theorem opt_le {k : ℕ} (hk : 1≤k) (r : DepthIndices.Tree) (hr : 2≤DepthIndices.leaves r) :
    DepthIndices.optimum (fun i=>i) k (DepthIndices.leaves r) ≤ DepthIndices.score (fun i=>i) r 0 := by
  cases r with
  | leaf => simp [DepthIndices.leaves] at hr
  | fork l r => exact DepthIndices.lower_bound depth_strict.monotone hk l r

theorem minimum_iff {k t : ℕ} (hk : 1≤k) (ht : t≤2^k) (z : Plane) (hz : z.numNodes+1=2^k+t) :
    isMinimum z ↔ bounded k z := by
  have hp : 2≤2^k := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hk)
  have sz := shape_leaves z
  have hi := DepthIndices.balanced_leaves k t ht
  have bnd : DepthIndices.band (DepthIndices.balanced k t) k := by
    simpa [DepthIndices.band] using DepthIndices.balanced_profile k t 0
  have beq := (opt_eq hk (DepthIndices.balanced k t) (by omega)).mpr bnd
  have band : bounded k z ↔ DepthIndices.band (shape z) k := by
    simpa [DepthIndices.band] using bounded_iff k z 0
  rw [band,← opt_eq hk (shape z) (by omega)]
  constructor
  · intro mini
    exact le_antisymm (by simpa [beq,hi,sz,hz] using mini (DepthIndices.balanced k t) (by omega))
      (opt_le hk (shape z) (by omega))
  · intro h r hr
    rw [h,sz,← hr]
    exact opt_le hk r (by omega)

noncomputable def minimumEvent (n : ℕ) : Finset Plane := by
  classical exact (allTrees n).filter isMinimum

theorem minimumEvent_eq {k t : ℕ} (hk : 1≤k) (ht : t≤2^k) :
    minimumEvent (2^k+t-1) = layer k t := by
  classical
  ext z
  simp only [minimumEvent,mem_filter,Tree.mem_treesOfNumNodesEq,mem_layer]
  have hp : 0<2^k := by positivity
  constructor
  · rintro ⟨sz,h⟩
    have sz' : z.numNodes+1=2^k+t := by omega
    exact ⟨(minimum_iff hk ht z sz').mp h,sz'⟩
  · rintro ⟨h,sz⟩
    exact ⟨by omega,(minimum_iff hk ht z sz).mpr h⟩

theorem yule_minimum {k t : ℕ} (hk : 1≤k) (ht : t≤2^k) :
    (∑ z ∈ minimumEvent (2^k+t-1),yule z)=Z k t := by
  rw [minimumEvent_eq hk ht,yule_layer]

open Colless (Assignments LeftTaxa Labelled)

def count (t : Tree Unit) : ℚ := Fintype.card (Assignments t)

private theorem count_node (l r : Tree Unit) : count (.node () l r) =
    ((l.numNodes+r.numNodes+1).choose l.numNodes : ℚ)*count l*count r := by
  unfold count
  change (Fintype.card (LeftTaxa l.numNodes r.numNodes × Assignments l × Assignments r) : ℚ) = _
  simp [LeftTaxa, Fintype.card_prod, Finset.card_powersetCard, mul_assoc]

def scale (n : ℕ) : ℚ := (n+1).factorial / (2:ℚ)^n
private def splitWeight (a b : ℕ) : ℚ := ((a+b+1).choose a : ℚ)*scale a*scale b

private theorem reflected_weight (a b : ℕ) :
    splitWeight a b + splitWeight b a = 2*scale (a+b+1) := by
  let n := a+b+1
  have symm : n.choose b = n.choose (a+1) := by
    have e : n = b+(a+1) := by dsimp [n]; omega
    rw [e, Nat.choose_symm_add]
  have h : (n.choose a + n.choose b)*((a+1).factorial)*((b+1).factorial) = (n+1).factorial := by
    rw [symm, ← Nat.choose_succ_succ']
    have e : n+1 = (b+1)+(a+1) := by dsimp [n]; omega
    rw [e, Nat.mul_right_comm]
    exact Nat.add_choose_mul_factorial_mul_factorial _ _
  have hq : ((n.choose a : ℚ)+n.choose b)*(a+1).factorial*(b+1).factorial =
      (n+1).factorial := by exact_mod_cast h
  unfold splitWeight scale
  rw [show b+a+1 = n by dsimp [n]; omega]
  change ↑(n.choose a)*(_ / (2:ℚ)^a)*(_ / (2:ℚ)^b) +
    ↑(n.choose b)*(_ / (2:ℚ)^b)*(_ / (2:ℚ)^a) = 2*(_ / (2:ℚ)^(a+b+1))
  rw [pow_succ, pow_add]
  rw [← hq]
  field_simp
  ring


private def idx (k t : ℕ) := 2^k+t-1

private theorem layer_index {k t : ℕ} {z : Plane} (h : z∈layer k t) : z.numNodes=idx k t := by
  have m := ((mem_layer k t z).mp h).2
  unfold idx
  omega

private theorem split_index (k a b : ℕ) : idx k a + idx k b + 1 = idx (k+1) (a+b) := by
  have hp : 0<2^k := by positivity
  simp only [idx,pow_succ]
  omega

theorem labelled_layer (k t : ℕ) :
    (∑ z ∈ layer k t,count z)=scale (idx k t) * (layer k t).card := by
  induction k generalizing t with
  | zero =>
    cases t with
    | zero => simp [count,Assignments,scale,idx,layer]
    | succ t => cases t with
      | zero => simp [layer,count_node,count,Assignments,scale,idx,Tree.numNodes]
      | succ t => simp [layer]
  | succ k ih =>
    have term (a b : ℕ) :
        (∑ z ∈ Tree.pairwiseNode (layer k a) (layer k b), count z) =
        splitWeight (idx k a) (idx k b) * ((layer k a).card * (layer k b).card : ℚ) := by
      rw [sum_pairs]
      trans ∑ z ∈ layer k a,∑ w ∈ layer k b,
        (((idx k a+idx k b+1).choose (idx k a) : ℚ)*count z*count w)
      · exact sum_congr rfl fun _ h => sum_congr rfl fun _ g => by rw [count_node,layer_index h,layer_index g]
      · simp only [← mul_sum,← sum_mul,ih,splitWeight]
        ring
    rw [layer,sum_biUnion (disjoint_layers ..),card_biUnion (disjoint_layers ..)]
    simp only [term,Tree.pairwiseNode,card_map,card_product,Nat.cast_sum,Nat.cast_mul]
    let f := fun p : ℕ×ℕ => splitWeight (idx k p.1) (idx k p.2) *
      ((layer k p.1).card * (layer k p.2).card : ℚ)
    have sym := Finset.Nat.sum_antidiagonal_swap (n:=t) (f:=f)
    have doubled : (∑ p ∈ antidiagonal t,f p.swap)+(∑ p ∈ antidiagonal t,f p)=
        2 * (scale (idx (k+1) t) * (∑ p ∈ antidiagonal t,
           ((layer k p.1).card * (layer k p.2).card : ℚ))) := by
      rw [← sum_add_distrib, mul_sum, mul_sum]
      apply sum_congr rfl
      rintro ⟨a,b⟩ hp
      dsimp [f]
      rw [mul_comm ((layer k b).card : ℚ) ((layer k a).card : ℚ),← add_mul,
          add_comm (splitWeight (idx k b) (idx k a)),reflected_weight,split_index,mem_antidiagonal.mp hp]
      ring
    rw [sym] at doubled
    change (∑ p ∈ antidiagonal t,f p)=_
    linarith

/-- Uniform probability of the minimum event on the canonical unordered labelled PDA sample. -/
noncomputable def pdaMinimum (n : ℕ) : ℚ := by
  classical exact (∑ z : Labelled n, if isMinimum z.1.val then (1:ℚ) else 0)/Fintype.card (Labelled n)

private theorem count_codes (n : ℕ) :
    (Fintype.card (Labelled n) : ℚ)=scale n*(catalan n : ℚ) := by
  have lay := Colless.labelled_total n (fun _=>1)
  change (∑ z∈allTrees n,count z * 1)=scale n * (∑ _z∈allTrees n,(1:ℚ)) at lay
  rw [Fintype.card_sigma,Nat.cast_sum]
  simpa [Tree.treesOfNumNodesEq_card_eq_catalan,count] using
    (Finset.sum_attach (allTrees n) count).trans (by simpa [allTrees,Tree.treesOfNumNodesEq_card_eq_catalan] using lay)

theorem pda_minimum {k t : ℕ} (hk : 1≤k) (ht : t≤2^k) :
    pdaMinimum (2^k+t-1)=((2^k).choose t : ℚ)/catalan (2^k+t-1) := by
  classical
  let n := 2^k+t-1
  have eq : (∑ z : Labelled n, if isMinimum z.1.val then (1:ℚ) else 0) =
      ∑ z ∈ minimumEvent n,count z := by
    rw [Fintype.sum_sigma]
    simp only [sum_const,nsmul_eq_mul,card_univ]
    unfold minimumEvent
    rw [sum_filter]
    trans ∑ z ∈ (allTrees n).attach, if isMinimum z.val then count z.val else 0
    · apply sum_congr rfl
      intro z _
      split_ifs <;> simp [count]
    · exact sum_attach _ (fun z => if isMinimum z then count z else 0)
  change (∑ z : Labelled n, if isMinimum z.1.val then (1:ℚ) else 0)/Fintype.card (Labelled n)=_
  rw [eq,count_codes,minimumEvent_eq hk ht,labelled_layer,layer_card]
  change scale n * _ / (scale n * _) = _
  have hn : scale n ≠ 0 := by unfold scale; positivity
  exact mul_div_mul_left _ _ hn

/-- The two finite-model probabilities of the same score-minimization event. -/
theorem minimum_probabilities {k t : ℕ} (hk : 1≤k) (ht : t≤2^k) :
    pdaMinimum (2^k+t-1)=((2^k).choose t : ℚ)/catalan (2^k+t-1) ∧
    (∑ z ∈ minimumEvent (2^k+t-1),yule z)=Z k t :=
  ⟨pda_minimum hk ht,yule_minimum hk ht⟩

end SackinProbabilities
