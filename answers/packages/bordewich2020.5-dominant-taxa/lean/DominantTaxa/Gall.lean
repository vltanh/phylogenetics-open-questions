module
public import DominantTaxa.Spine
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {n : ℕ}

def gall (n : ℕ) : Table :=
  fun i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (k+1 = n ∨ k < i ∧ k < j)

theorem gall_dense (n : ℕ) : Dense (gall n) (range n) := by
  unfold Dense gall
  simp only [mem_range]
  constructor
  · intro a i b j c l
    omega
  constructor
  · intro a i b j c l t
    omega
  intro a i b j c l ab ac bc
  omega

def mark (n c x : ℕ) : Prop :=
  (c+1 = n ∧ (0 < x ∧ x < n ∨ n < x ∧ x < 2*n)) ∨
  (c+1 < n ∧ (c+1 < x ∧ x ≤ n ∨ n+1+c < x))

def markStart (n c : ℕ) := if c+1 = n then 1 else c+2

theorem mark_paints (i : c < n) :
    paints (range (2*n+1)) (spine n) 0 (markStart n c) (mark n c) := by
  constructor
  · intro x j h m
    rw [mem_range] at j
    unfold markStart at m
    unfold mark at h
    by_cases y : x ≤ n
    · split at m <;> exact ⟨x-1,spine_arc.mpr (by omega),by unfold mark;omega⟩
    exact ⟨x-n,spine_arc.mpr (by omega),by unfold mark;omega⟩
  intro x j h m
  rw [mem_range] at j
  change ¬mark n c x at h
  unfold mark at h
  by_cases y : x ≤ n
  · by_cases a : x = n ∧ c+1 = n
    · exact ⟨0,spine_arc.mpr (by omega),by unfold mark;omega⟩
    exact ⟨x-1,spine_arc.mpr (by omega),by unfold mark;omega⟩
  exact ⟨x-n,spine_arc.mpr (by omega),by unfold mark;omega⟩

theorem gall_network (h : 3 ≤ n) : feasible 1 (gall n) (range n) := by
  have l : Set.InjOn (spineLabel n) (↑(range n) : Set ℕ) := by
    intro x i y j e
    exact Nat.add_left_cancel e
  obtain ⟨p,q⟩ := (spine_core h).use l (fun _ m => mem_image_of_mem _ m)
  apply model.feasible
  refine ⟨_,_,_,_,p,q,?_⟩
  intro a i b j c k f
  rw [mem_range] at i j k
  unfold gall at f
  refine ⟨_,_,mark_paints k,?_,?_,?_⟩ <;> unfold mark spineLabel <;> omega

end DominantTaxa
