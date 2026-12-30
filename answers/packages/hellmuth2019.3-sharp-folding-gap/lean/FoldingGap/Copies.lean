module

public import FoldingGap.Main
public import FoldingGap.ReadDefs
public import FoldingGap.Preimage

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

theorem exact_socket (k : ℕ) (s : Species k) : socket (folded k) s = .hybrid s := by
  have eq : sire (folded k) s = .hybrid s := rfl
  have h : Hybrid (folded k) (.hybrid s) := by
    simp [Hybrid,folded,FVertex.parents]
  rw [socket,eq,ite_eq_left h]

theorem open_trip (k : ℕ) (i : Bool) : reads (folded k) (triple i) (.crown i) := by
  have bud (s : Species k) : reads (folded k) (.leaf s) (.hybrid s) :=
    (exact_socket k s).symm
  cases i
  · exact ⟨_,_,rfl,⟨_,_,rfl,bud _,bud _⟩,bud _⟩
  · exact ⟨_,_,rfl,bud _,⟨_,_,rfl,bud _,bud _⟩⟩

theorem open_pad (k : ℕ) (i : Bool) (j : ℕ) :
    reads (folded k) (pad (triple i) j) (FVertex.next i j) := by
  by_cases p : j < k
  · rw [pad,dite_eq_left p,FVertex.next,dite_eq_left p]
    exact ⟨_,_,rfl,(exact_socket k _).symm,open_pad k i (j+1)⟩
  · rw [pad,dite_eq_right p,FVertex.next,dite_eq_right p]
    exact open_trip k i
termination_by k-j
decreasing_by omega

theorem disjoint_of_nodup {S : Type} (t : Tree S) (h : (leaves t).Nodup) :
    disjointCopies t := by
  induction t with
  | leaf => trivial
  | node u v left right =>
    rw [leaves,List.nodup_append] at h
    exact ⟨fun s x y => h.2.2 s x s y rfl,left h.1,right h.2.1⟩

theorem witness_terminal (k : ℕ) : Terminal (witness k) := by
  intro v hv
  cases v with
  | hybrid => exact ⟨bTaxon,rfl⟩
  | leaf a =>
    have h := (witness_valid k).leaf_parents a
    change 2 ≤ ((witness k).parents ((witness k).leaf a)).length at hv
    omega
  | fork | stem _ =>
    simp only [witness,OVertex.parents] at hv
    split_ifs at hv <;> simp at hv
  | root | left | right => simp [witness,OVertex.parents] at hv

theorem folded_family (k : ℕ) :
    reads (folded k) (.node (copyTree k false) (copyTree k true)) (folded k).top ∧
    Terminal (witness k) ∧ (∀ i, disjointCopies (copyTree k i)) ∧
    (∀ g : Valid (folded k), Matches g.openTree.network (folded k)) ∧
    (∀ {V : Type} [Fintype V] (N : Graph V (Species k)),
      Multi N → PairReconciles N (copyTree k false) (copyTree k true) → 1 ≤ hybrids N) := by
  refine ⟨⟨_,_,rfl,open_pad k false 0,open_pad k true 0⟩,witness_terminal k,?_,
    fun g => g.open_matches (folded_terminal k),?_⟩
  · exact fun i => disjoint_of_nodup _ (List.nodup_iff_count_le_one.mpr
      fun s => (copy_count k i s).le)
  · intro V inst N ok f
    by_contra h
    have t := positive_lower_bound k (ok.simple (by omega)) f
    apply h
    obtain ⟨v,m⟩ := card_pos.mp t
    exact (Valid.exists_hybrid N).mpr ⟨v,(mem_filter.mp m).2⟩

end FoldingGap
