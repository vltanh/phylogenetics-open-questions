module
public import LongEdgeParsimony.ComponentMap

@[expose] public section
namespace LongEdgeParsimonyProof
open LongEdgeParsimony Finset Relation

namespace Decomposition

variable {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
  {T : LongEdgeParsimony.BinaryTree V} {D : V → Bits b} {w : Fin b → ℕ}
  {I J K : Finset (Fin b)} {x y z : Bits b}

noncomputable def fill (I J : Finset (Fin b)) (g x : Bits b) : Bits b :=
  fun i => if i ∈ I then x i else Project J g i

def CompleteAcross (D : V → Bits b) (T : LongEdgeParsimony.BinaryTree V)
    (I J : Finset (Fin b)) (g : Bits b) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, ∀ a, PatternsOn D T i j a (g j)

lemma fill_ok (d : Disjoint I J) {g : V} (hg : g ∈ Leaves T)
    (good : CompleteAcross D T I J (D g)) (ok : Eligible D T I x) :
    Eligible D T (I ∪ J) (fill I J (D g) x) := by
  intro i hi j hj
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with c|c
  · simpa [fill,a,c] using ok i a j c
  · simpa [fill,a,c,Project,disjoint_right.mp d c] using good i a j c (x i)
  · simpa [fill,a,c,Project,disjoint_right.mp d a] using mirror (good j c i a (x j))
  exact ⟨g,hg,by simp [fill,Project,a,disjoint_right.mp d a],
    by simp [fill,Project,c,disjoint_right.mp d c]⟩

lemma lift_valid {E : Net b} {g : V} (h : SteinerWitness D T I E)
    (d : Disjoint I J) (hg : g ∈ Leaves T) (good : CompleteAcross D T I J (D g)) :
    ∀ e ∈ MapNet (fill I J (D g)) E,
      CubeEdge (I ∪ J) e.1 e.2 ∧ Eligible D T (I ∪ J) e.1 ∧ Eligible D T (I ∪ J) e.2 := by
  apply valid_map h _ _ (fun _ => fill_ok d hg good)
  · intro u v i e; simp [fill,e]
  intro i hi u v
  simp [fill,show i ∉ I from fun h => hi (mem_union_left J h)]

lemma lift_cost (w : Fin b → ℕ) (I J : Finset (Fin b)) (g : Bits b) (E : Net b) :
    cost w (MapNet (fill I J g) E) ≤ cost w E := by
  apply (cost_map _ _ _).trans
  refine sum_le_sum fun e _ => sum_le_sum fun i _ => ?_
  by_cases h : i ∈ I <;> simp [fill,h]

omit [DecidableEq V] [Fintype V] in
lemma terminal_eq {v g : V} (h : ∀ j ∈ J, D v j = D g j) :
    fill I J (D g) (Project I (D v)) = Project (I ∪ J) (D v) := by
  funext i
  by_cases a : i ∈ I
  · simp [Project,fill,a]
  by_cases c : i ∈ J
  · simp [Project,fill,a,c,h i c]
  simp [Project,fill,a,c]

lemma upper (hd : Different D T) (d : Disjoint I J) {r g : V}
    (hr : r ∈ Leaves T) (hg : g ∈ Leaves T)
    (good : CompleteAcross D T I J (D g)) (good' : CompleteAcross D T J I (D r))
    (cond : ∀ v ∈ Leaves T, (∀ i ∈ I, D v i = D r i) ∨ (∀ j ∈ J, D v j = D g j)) :
    SteinerMinimum D T w (I ∪ J) ≤ SteinerMinimum D T w I + SteinerMinimum D T w J := by
  obtain ⟨E,e,ce⟩ := optimum hd w I
  obtain ⟨F,f,cf⟩ := optimum hd w J
  let A := MapNet (fill I J (D g)) E
  let B := MapNet (fill J I (D r)) F
  let gate := fill I J (D g) (Project I (D r))
  have gate' : fill J I (D r) (Project J (D g)) = gate := by
    funext i
    by_cases a : i ∈ I
    · simp [gate,fill,Project,a,disjoint_left.mp d a]
    by_cases c : i ∈ J <;> simp [gate,fill,Project,a,c]
  have conn (v) (hv : v ∈ Leaves T) :
      ReflTransGen (Link (A ∪ B)) (Project (I ∪ J) (D v)) gate ∧
      ReflTransGen (Link (A ∪ B)) gate (Project (I ∪ J) (D v)) := by
    rcases cond v hv with L|R
    · have eq := terminal_eq (I := J) L
      rw [union_comm] at eq
      have toG := mapped (fill J I (D r)) (show B ⊆ A ∪ B from subset_union_right) (f.2 v hv g hg)
      have fromG := mapped (fill J I (D r)) (show B ⊆ A ∪ B from subset_union_right) (f.2 g hg v hv)
      rw [eq,gate'] at toG fromG
      exact ⟨toG,fromG⟩
    have eq := terminal_eq (I := I) R
    have toG := mapped (fill I J (D g)) (show A ⊆ A ∪ B from subset_union_left) (e.2 v hv r hr)
    have fromG := mapped (fill I J (D g)) (show A ⊆ A ∪ B from subset_union_left) (e.2 r hr v hv)
    rw [eq] at toG fromG
    exact ⟨toG,fromG⟩
  have joined : SteinerWitness D T (I ∪ J) (A ∪ B) := by
    constructor
    · intro p m
      rcases mem_union.mp m with u|u
      · exact lift_valid e d hg good p u
      rw [union_comm]
      exact lift_valid f d.symm hr good' p u
    intro a ha c hc
    exact (conn a ha).1.trans (conn c hc).2
  apply (min_le joined).trans
  rw [ce,cf]
  have le : cost w (A ∪ B) ≤ cost w A + cost w B := by
    unfold cost
    rw [← sum_union_inter]
    exact Nat.le_add_right _ _
  exact le.trans (add_le_add (lift_cost _ _ _ _ _) (lift_cost _ _ _ _ _))

end Decomposition
end LongEdgeParsimonyProof
