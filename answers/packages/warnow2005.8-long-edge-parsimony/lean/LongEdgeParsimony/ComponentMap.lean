module
public import LongEdgeParsimony.ComponentPath

@[expose] public section
namespace LongEdgeParsimonyProof
open LongEdgeParsimony Finset Relation

namespace Decomposition

variable {V : Type*} [DecidableEq V] [Fintype V] {b : ℕ}
  {T : LongEdgeParsimony.BinaryTree V} {D : V → Bits b} {w : Fin b → ℕ}
  {I J K : Finset (Fin b)} {x y z : Bits b}

def MapNet (f : Bits b → Bits b) (E : Net b) : Net b :=
  (E.image fun e => (f e.1, f e.2)).filter fun e => e.1 ≠ e.2

lemma mapped {E F : Net b} (f : Bits b → Bits b) (sub : MapNet f E ⊆ F)
    (h : ReflTransGen (Link E) x y) : ReflTransGen (Link F) (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | @tail a c _ step ih =>
    by_cases e : f a = f c
    · rw [← e]; exact ih
    apply ih.tail
    rcases step with m|m
    · exact Or.inl (sub (mem_filter.mpr ⟨mem_image.mpr ⟨(a,c),m,rfl⟩,e⟩))
    · exact Or.inr (sub (mem_filter.mpr ⟨mem_image.mpr ⟨(c,a),m,rfl⟩,Ne.symm e⟩))

lemma cost_map (f : Bits b → Bits b) (w : Fin b → ℕ) (E : Net b) :
    cost w (MapNet f E) ≤ ∑ e ∈ E, CubeLength w (f e.1) (f e.2) := by
  unfold cost MapNet
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e E ne ih =>
    rw [image_insert,sum_insert ne]
    by_cases h : (f e.1,f e.2) ∈ E.image (fun e => (f e.1, f e.2))
    · rw [insert_eq_of_mem h]
      exact ih.trans (Nat.le_add_left _ _)
    rw [sum_insert h]
    exact Nat.add_le_add_left ih _

lemma valid_map {E : Net b} (h : SteinerWitness D T K E)
    {f : Bits b → Bits b}
    (locality : ∀ u v : Bits b, ∀ i, u i = v i → f u i = f v i)
    (fixed : ∀ i ∉ I, ∀ u v, f u i = f v i)
    (eligible : ∀ u, Eligible D T K u → Eligible D T I (f u)) :
    ∀ e ∈ MapNet f E, CubeEdge I e.1 e.2 ∧ Eligible D T I e.1 ∧ Eligible D T I e.2 := by
  intro e he
  obtain ⟨im,ne⟩ := mem_filter.mp he
  obtain ⟨⟨a,c⟩,m,rfl⟩ := mem_image.mp im
  obtain ⟨⟨i,_,_,hg⟩,u,v⟩ := h.1 _ m
  have eq (j) (hj : j ≠ i) : f a j = f c j := locality a c j (hg j hj)
  have neq : f a i ≠ f c i := by
    intro heq
    apply ne
    funext j
    by_cases eq' : j = i
    · subst j; exact heq
    exact eq j eq'
  exact ⟨⟨i,Classical.byContradiction fun he => neq (fixed i he a c),neq,eq⟩,eligible a u,eligible c v⟩

lemma project_witness {E : Net b} (h : SteinerWitness D T K E) (sub : I ⊆ K) :
    SteinerWitness D T I (MapNet (Project I) E) := by
  have p (v : V) : Project I (Project K (D v)) = Project I (D v) := by
    funext i
    by_cases hi : i ∈ I
    · simp [Project,hi,sub hi]
    simp [Project,hi]
  constructor
  · apply valid_map h
    · intro u v i e; simp [Project,e]
    · intro i hi u v; simp [Project,hi]
    intro u hu i hi j hj
    simpa only [Project,hi,hj,ite_true] using hu i (sub hi) j (sub hj)
  intro a ha c hc
  have conn := mapped (Project I) (Subset.refl _) (h.2 a ha c hc)
  rw [p,p] at conn
  exact conn

lemma project_cost (d : Disjoint I J) (h : CubeEdge (I ∪ J) x y) :
    CubeLength w (Project I x) (Project I y) + CubeLength w (Project J x) (Project J y) =
    CubeLength w x y := by
  obtain ⟨i,hi,_,eq⟩ := h
  unfold CubeLength
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : j = i
  · subst j
    rcases mem_union.mp hi with a|a
    · simp [Project,a,disjoint_left.mp d a]
    simp [Project,a,disjoint_right.mp d a]
  simp [Project,eq j e]

lemma lower (hd : Different D T) (d : Disjoint I J) :
    SteinerMinimum D T w I + SteinerMinimum D T w J ≤ SteinerMinimum D T w (I ∪ J) := by
  obtain ⟨E,h,e⟩ := optimum hd w (I ∪ J)
  rw [e]
  apply (add_le_add (min_le (project_witness h subset_union_left))
    (min_le (project_witness h subset_union_right))).trans
  apply (add_le_add (cost_map _ _ _) (cost_map _ _ _)).trans
  rw [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun a ha => project_cost d (h.1 a ha).1)

end Decomposition
end LongEdgeParsimonyProof
