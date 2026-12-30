module

public import AllLevelsAPX.Ladder

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {g : Graph} {k i j a b t x y : ℕ} {W B : Finset ℕ}

theorem edge_pair (hx : x ∈ g.V) (hy : y ∈ g.V) (ne : x ≠ y) (arc : adj g x y) :
    unseparated g {x,y} := by
  refine ⟨by simp [ne],insert_subset hx (singleton_subset_iff.mpr hy),?_,?_⟩
  · intro a ha b hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact .refl
    · exact .single ⟨by simp,by simp,arc⟩
    · exact .single ⟨by simp,by simp,arc.flip⟩
    · exact .refl
  · intro z hz a ha b hb
    have eq : a = b := by
      simp only [mem_erase,mem_insert,mem_singleton] at hz ha hb
      grind
    rw [eq]

theorem frame_endpoints (arc : adj (frame k).toGraph x y) :
    x ∈ (frame k).V ∧ y ∈ (frame k).V := by
  have live (a b : ℕ) (e : (frame k).toGraph.rel a b) : a ∈ (frame k).V ∧ b ∈ (frame k).V := by
    constructor
    · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨(a,b),e,by simp⟩)
    · exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨(a,b),e,by simp⟩)
  exact arc.elim (live x y) (fun e => (live _ _ e).symm)

theorem chain_start (arc : adj (frame k).toGraph x y) (h : y ∉ B) :
    Chain (frame k).toGraph B y y {y} :=
  .base (frame_endpoints arc).2 h

theorem Chain.advance (h : Chain (frame k).toGraph B x y W)
    (arc : adj (frame k).toGraph y t) (no : t ∉ B) (fresh : t ∉ W) :
    Chain (frame k).toGraph B x t (insert t W) :=
  h.push ⟨(frame_endpoints arc).1,
    disjoint_left.mp h.inside.2.1 h.inside.2.2.2,(frame_endpoints arc).2,no,arc⟩ fresh

namespace Ladder

def sectionSet (k j : ℕ) :=
  range (3*j+1) ∪ ((range (4*j+1)).erase (4*j-1)).image (P k)

def body (k : ℕ) :=
  insert (sinkNode (k-1)) (range (3*k-2) ∪ (range (4*k-2)).image (P k))

theorem mem_section :
    x ∈ sectionSet k j ↔ x ≤ 3*j ∨
      (P k 0 ≤ x ∧ x ≤ P k (4*j) ∧ x ≠ P k (4*j-1) ∧ x%2 = 0) := by
  simp only [sectionSet,mem_union,mem_range,mem_image,mem_erase,P]
  constructor
  · rintro (h|⟨a,h,_⟩) <;> omega
  · rintro (h|h)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨(x-(6*k+10))/2,by omega⟩

theorem mem_body :
    x ∈ body k ↔ x = sinkNode (k-1) ∨ x < 3*k-2 ∨
      (P k 0 ≤ x ∧ x < P k (4*k-2) ∧ x%2 = 0) := by
  simp only [body,mem_insert,mem_union,mem_range,mem_image,P]
  constructor
  · rintro (h|h|⟨a,h,_⟩) <;> omega
  · rintro (h|h|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨(x-(6*k+10))/2,by omega⟩)

theorem block_base (hk : 2 ≤ k) : block (frame k).toGraph (sectionSet k 1) := by
  obtain ⟨l,r⟩ := first hk
  obtain ⟨a,_,b,_⟩ := row hk (show 0+1<k by omega)
  have h : adj (frame k).toGraph 0 (P k 0) := Or.inl l.1
  have pair := edge_pair (frame_endpoints h).1 (frame_endpoints h).2 (by unfold P;omega) h
  let U : Finset ℕ := {0,P k 0}
  have st := chain_start (B := U) (Or.inl l.2.1 : adj (frame k).toGraph _ _)
    (by simp [U,P,leftNode])
  have pa := st.advance (Or.inl a.1) (by simp [U,P]) (by simp [P,leftNode])
  have sa := pa.advance (Or.inl a.2.1) (by simp [U,P,sinkNode])
    (by simp [P,leftNode,sinkNode])
  have pb := sa.advance (Or.inr b.2.1) (by simp [U,P])
    (by simp [P,leftNode,sinkNode])
  have rb := pb.advance (Or.inr b.1) (by simp [U,P,rightNode])
    (by simp [P,leftNode,rightNode,sinkNode])
  have er := rb.advance (Or.inr r.2.1) (by simp [U,P])
    (by simp [P,leftNode,rightNode,sinkNode])
  have ans := ear_block pair er (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self ..)
    (by unfold P;omega) (Or.inr l.2.1) (Or.inr r.1)
  convert ans using 1
  ext v
  simp only [mem_section,mem_union,mem_insert,mem_singleton,P,leftNode,rightNode,sinkNode]
  omega

theorem block_step (hk : 2 ≤ k) (hj : 1 ≤ j) (small : j+1 < k)
    (base : block (frame k).toGraph (sectionSet k j)) :
    block (frame k).toGraph (sectionSet k (j+1)) := by
  obtain ⟨_,l,_,r⟩ := row hk (show j-1+1<k by omega)
  rw [ite_eq_left (by omega : j-1+2 < k),show j-1+1 = j by omega] at l r
  obtain ⟨a,_,b,_⟩ := row hk small
  have st := chain_start (B := sectionSet k j) (Or.inl l.1 : adj (frame k).toGraph _ _)
    (by rw [mem_section];unfold P;omega)
  have lp := st.advance (Or.inl l.2.1) (by rw [mem_section];unfold P leftNode;omega)
    (by simp only [mem_singleton,P,leftNode];omega)
  have pa := lp.advance (Or.inl a.1) (by rw [mem_section];unfold P;omega)
    (by simp only [mem_insert,mem_singleton,P,leftNode];omega)
  have sa := pa.advance (Or.inl a.2.1) (by rw [mem_section];unfold P sinkNode;omega)
    (by simp only [mem_insert,mem_singleton,P,leftNode,sinkNode];omega)
  have pb := sa.advance (Or.inr b.2.1) (by rw [mem_section];unfold P;omega)
    (by simp only [mem_insert,mem_singleton,P,leftNode,sinkNode];omega)
  have rb := pb.advance (Or.inr b.1) (by rw [mem_section];unfold P rightNode;omega)
    (by simp only [mem_insert,mem_singleton,P,leftNode,rightNode,sinkNode];omega)
  have er := rb.advance (Or.inr r.2.1) (by rw [mem_section];unfold P;omega)
    (by simp only [mem_insert,mem_singleton,P,leftNode,rightNode,sinkNode];omega)
  have ans := ear_block base.base er
    (show leftNode (j-1) ∈ sectionSet k j by rw [mem_section];unfold leftNode;omega)
    (show rightNode (j-1) ∈ sectionSet k j by rw [mem_section];unfold rightNode;omega)
    (by unfold leftNode rightNode;omega) (Or.inr l.1) (Or.inr r.1)
  convert ans using 1
  ext v
  simp only [mem_section,mem_union,mem_insert,mem_singleton,P,leftNode,rightNode,sinkNode]
  omega

theorem block_body (hk : 2 ≤ k) : block (frame k).toGraph (body k) := by
  have aux (j : ℕ) (hj : 1 ≤ j) (small : j < k) :
      block (frame k).toGraph (sectionSet k j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : j = 0
      · subst j; exact block_base hk
      exact block_step hk (by omega) small (ih (by omega) (by omega))
  have base := aux (k-1) (by omega) (by omega)
  obtain ⟨l,r⟩ := last hk
  have st := chain_start (B := sectionSet k (k-1)) (Or.inl l.1 : adj (frame k).toGraph _ _)
    (by rw [mem_section];unfold P;omega)
  have sa := st.advance (Or.inl l.2.1) (by rw [mem_section];unfold P sinkNode;omega)
    (by simp only [mem_singleton,P,sinkNode];omega)
  have er := sa.advance (Or.inr r.2.1) (by rw [mem_section];unfold P;omega)
    (by simp only [mem_insert,mem_singleton,P,sinkNode];omega)
  have ans := ear_block base.base er
    (show leftNode (k-2) ∈ sectionSet k (k-1) by rw [mem_section];unfold leftNode;omega)
    (show rightNode (k-2) ∈ sectionSet k (k-1) by rw [mem_section];unfold rightNode;omega)
    (by unfold leftNode rightNode;omega) (Or.inr l.1) (Or.inr r.1)
  convert ans using 1
  ext v
  simp only [mem_body,mem_section,mem_union,mem_insert,mem_singleton,P,sinkNode]
  omega

end Ladder

end AllLevelsAPX
