import SackinProbabilities

namespace SackinProbabilities
open Finset

def sackin : Plane→ℕ
  | .nil => 0
  | .node _ l r => sackin l+sackin r+l.numNodes+r.numNodes+2

theorem depth_score (z : Plane) (d : ℕ) : DepthIndices.score (fun i=>i) (shape z) d =
    (sackin z : ℝ)+(z.numNodes+1)*(d:ℝ) := by
  induction z generalizing d with
  | nil => simp [DepthIndices.score,shape,sackin,Tree.numNodes]
  | node _ l r hl hr =>
    simp [DepthIndices.score,shape,sackin,Tree.numNodes,hl,hr]
    ring

def caterpillar : Plane→Prop
  | .nil => True
  | .node _ l r => caterpillar l ∧ caterpillar r ∧ (l.numNodes=0 ∨ r.numNodes=0)

def spine : ℕ→Plane
  | 0 => .nil
  | n+1 => .node () .nil (spine n)

@[simp] theorem spine_size (n : ℕ) : (spine n).numNodes=n := by induction n <;> simp_all [spine,Tree.numNodes]
@[simp] theorem spine_cat (n : ℕ) : caterpillar (spine n) := by induction n <;> simp_all [spine,caterpillar,Tree.numNodes]

theorem maximum_bound (z : Plane) : 2*sackin z≤z.numNodes*(z.numNodes+3) := by
  induction z with
  | nil => decide
  | node _ a b ha hb =>
    simp only [sackin,Tree.numNodes]
    nlinarith only [ha,hb,Nat.zero_le (a.numNodes*b.numNodes)]

theorem maximum_equality (z : Plane) : 2*sackin z=z.numNodes*(z.numNodes+3) ↔ caterpillar z := by
  induction z with
  | nil => simp [sackin,Tree.numNodes,caterpillar]
  | node _ a b ha hb =>
    simp only [sackin,Tree.numNodes,caterpillar,←ha,←hb]
    have la := maximum_bound a
    have lb := maximum_bound b
    have cross : 0≤a.numNodes*b.numNodes := Nat.zero_le _
    constructor
    · intro e
      have zz : a.numNodes*b.numNodes=0 := by nlinarith
      exact ⟨by nlinarith,by nlinarith,Nat.mul_eq_zero.mp zz⟩
    · rintro ⟨l,r,z|z⟩ <;> nlinarith [show a.numNodes*b.numNodes=0 by simp [z]]

/-- Largest Sackin score among all full binary trees of the same order. -/
def isMax (z : Plane) : Prop := ∀ r : Plane, r.numNodes=z.numNodes →
  DepthIndices.score (fun i=>i) (shape r) 0 ≤ DepthIndices.score (fun i=>i) (shape z) 0

theorem max_iff (z : Plane) : isMax z ↔ caterpillar z := by
  constructor
  · intro h
    have comp := h (spine z.numNodes) (spine_size _)
    simp only [depth_score,Nat.cast_zero,mul_zero,add_zero,Nat.cast_le] at comp
    have att := (maximum_equality _).mpr (spine_cat z.numNodes)
    simp only [spine_size] at att
    have up := maximum_bound z
    apply (maximum_equality _).mp
    omega
  · intro hz r hr
    simp only [depth_score,Nat.cast_zero,mul_zero,add_zero,Nat.cast_le]
    have att := (maximum_equality _).mpr hz
    have up := maximum_bound r
    rw [hr] at up
    omega

def spineLayer : ℕ→Finset Plane
  | 0 => {.nil}
  | 1 => {.node () .nil .nil}
  | n+2 => Tree.pairwiseNode {.nil} (spineLayer (n+1)) ∪ Tree.pairwiseNode (spineLayer (n+1)) {.nil}

private theorem nodes_zero (r : Plane) : r.numNodes=0 ↔ r=.nil := by
  cases r <;> simp [Tree.numNodes]

private theorem pair_iff (l r : Plane) (L R : Finset Plane) :
    Tree.node () l r ∈ Tree.pairwiseNode L R ↔ l∈L ∧ r∈R := by simp [Tree.pairwiseNode]

theorem spine_mem (k : ℕ) (z : Plane) : z∈spineLayer k ↔ z.numNodes=k ∧ caterpillar z := by
  induction k using Nat.strong_induction_on generalizing z with
  | h k ih =>
    cases k with
    | zero => simp [spineLayer,nodes_zero]; rintro rfl; trivial
    | succ k =>
      cases z with
      | nil => cases k <;> simp [spineLayer,Tree.pairwiseNode,Tree.numNodes]
      | node u l r =>
        cases u
        cases k with
        | zero =>
          simp only [spineLayer,mem_singleton,Tree.node.injEq,true_and,Tree.numNodes,caterpillar]
          constructor
          · rintro ⟨rfl,rfl⟩; simp [Tree.numNodes,caterpillar]
          · rintro ⟨sz,_⟩; exact ⟨(nodes_zero l).mp (by omega),(nodes_zero r).mp (by omega)⟩
        | succ k =>
          rw [spineLayer]
          simp only [mem_union,pair_iff,mem_singleton,ih (k+1) (by omega),Tree.numNodes,caterpillar]
          constructor
          · rintro (⟨rfl,sz,cr⟩|⟨⟨sz,cl⟩,rfl⟩) <;> simp_all [Tree.numNodes,caterpillar]
          · rintro ⟨sz,cl,cr,hl|hr⟩
            · exact Or.inl ⟨(nodes_zero l).mp hl,by omega,cr⟩
            · exact Or.inr ⟨⟨by omega,cl⟩,(nodes_zero r).mp hr⟩

private theorem spine_disjoint (n : ℕ) :
    Disjoint (Tree.pairwiseNode {.nil} (spineLayer (n+1)))
      (Tree.pairwiseNode (spineLayer (n+1)) {.nil}) := by
  apply disjoint_left.mpr
  intro z h₁ h₂
  cases z with
  | nil => simp [Tree.pairwiseNode] at h₁
  | node u l r =>
    cases u
    obtain ⟨hl,_⟩ := (pair_iff ..).mp h₁
    obtain ⟨sz,_⟩ := (spine_mem _ _).mp ((pair_iff ..).mp h₂).1
    rw [mem_singleton.mp hl,Tree.numNodes] at sz
    omega

theorem spine_card (m : ℕ) : (spineLayer (m+1)).card=2^m := by
  induction m with
  | zero => simp [spineLayer]
  | succ n ih =>
    rw [spineLayer,card_union_of_disjoint (spine_disjoint n)]
    simp [Tree.pairwiseNode,ih,pow_succ,Nat.mul_two]

theorem yule_caterpillar (z : Plane) (hz : caterpillar z) : yule z=1/(z.numNodes.factorial:ℚ) := by
  induction z with
  | nil => simp [yule,Tree.numNodes]
  | node u l r il ir =>
    obtain ⟨cl,cr,hl|hr⟩ := hz
    · cases u; have el := (nodes_zero l).mp hl; subst l
      simp [yule,Tree.numNodes,ir cr,Nat.factorial_succ]; ring
    · cases u; have er := (nodes_zero r).mp hr; subst r
      simp [yule,Tree.numNodes,il cl,Nat.factorial_succ]; ring

private theorem spine_counts (m : ℕ) : (∑ z∈spineLayer (m+1),count z)=(m+2).factorial/2 := by
  induction m with
  | zero => rw [spineLayer,sum_singleton,count_node,show count .nil=1 by rfl]; norm_num [Tree.numNodes,Nat.factorial]
  | succ n ih =>
    rw [spineLayer,sum_union (spine_disjoint n),sum_pairs,sum_pairs]
    simp only [sum_singleton]
    have factors (z) (hz : z∈spineLayer (n+1)) :
        count (.node () .nil z)=count z ∧ count (.node () z .nil)=(n+2:ℚ)*count z := by
      have sz := ((spine_mem _ _).mp hz).1
      simp [count_node,sz,Tree.numNodes,count,Colless.Assignments,Nat.choose_succ_self_right]; left; ring
    rw [sum_congr rfl (fun z h=>(factors z h).1),sum_congr rfl (fun z h=>(factors z h).2),←mul_sum,ih]
    push_cast [Nat.factorial_succ (n+2)]
    ring

noncomputable def maximumEvent (m : ℕ) : Finset Plane := by classical exact (allTrees m).filter isMax

theorem maximumEvent_eq (m : ℕ) : maximumEvent m=spineLayer m := by
  classical
  ext z
  simp [maximumEvent,Tree.mem_treesOfNumNodesEq,spine_mem,max_iff]

noncomputable def pdaMaximum (m : ℕ) : ℚ := by
  classical exact (∑ z : Colless.Labelled m, if isMax z.1.val then (1:ℚ) else 0)/Fintype.card (Colless.Labelled m)

theorem maximum_probabilities (m : ℕ) :
    pdaMaximum (m+1)=(2:ℚ)^m/catalan (m+1) ∧
    (∑ z∈maximumEvent (m+1),yule z)=(2:ℚ)^m/(m+1).factorial := by
  classical
  constructor
  · have eq : (∑ z : Colless.Labelled (m+1), if isMax z.1.val then (1:ℚ) else 0)=
        ∑ z∈maximumEvent (m+1),count z := by
      rw [Fintype.sum_sigma]
      simp only [sum_const,nsmul_eq_mul,card_univ]
      unfold maximumEvent
      rw [sum_filter]
      trans ∑ z∈(allTrees (m+1)).attach,if isMax z.val then count z.val else 0
      · apply sum_congr rfl
        intro z _; split_ifs <;> simp [count]
      · exact sum_attach _ (fun z=>if isMax z then count z else 0)
    rw [pdaMaximum,eq,maximumEvent_eq,spine_counts,count_codes,scale,pow_succ]
    have fac : ((m+2).factorial:ℚ)≠0 := by positivity
    by_cases c : (catalan (m+1) : ℚ)=0
    · simp [c]
    · field_simp; ring
  · rw [maximumEvent_eq]
    have term (z) (h : z∈spineLayer (m+1)) : yule z=1/((m+1).factorial:ℚ) := by
      obtain ⟨s,cat⟩ := (spine_mem _ _).mp h
      rw [yule_caterpillar _ cat,s]
    rw [sum_congr rfl term]; simp [spine_card,div_eq_mul_inv]

end SackinProbabilities
