module

public import AllLevelsAPX.Balance

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {N : Network} {n k a b c v : ℕ} {B R L : Finset ℕ} {d : ℕ → ℕ}

theorem switching_through (rt : rooted N.toGraph) (arc : N.toGraph.rel a b) :
    ∃ S, Switching N S ∧ (a,b) ∈ S := by
  obtain ⟨T,sw⟩ := switching_exists (N := N) rt
  let S := insert (a,b) (T.filter (fun e => e.2 ≠ b))
  refine ⟨S,⟨insert_subset (List.mem_toFinset.mpr arc) ((filter_subset ..).trans sw.1),?_⟩,
    mem_insert_self ..⟩
  intro v hv neq
  by_cases eq : b = v
  · have only : S.filter (fun e => e.2 = v) = {(a,b)} := by
      ext ⟨x,y⟩
      simp [S,eq]
      grind
    rw [only,card_singleton]
  · have kept : S.filter (fun e => e.2 = v) = T.filter (fun e => e.2 = v) := by
      ext ⟨x,y⟩
      simp [S]
      grind
    rw [kept]; exact sw.2 _ hv neq

namespace Table

variable (t : Table N n k B R L d)

include t

theorem covers : N.V = B ∪ L := by
  rw [t.live]
  ext v
  simp only [List.mem_toFinset,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨e,he,h|h⟩
    · exact h.symm ▸ t.table_out.1 e he
    · exact h.symm ▸ t.table_in.2.2.1 e he
  · intro h
    rcases mem_union.mp h with hB|hL
    · have root := t.blob.2.1 hB
      rw [t.live] at root
      simpa using root
    · have root : v ≠ N.root := fun eq => t.upper_root (eq ▸ hL)
      have pos : 0 < N.toGraph.indeg v := by
        rw [← t.table_in.2.2.2 _ h,entering,ite_eq_right root]
        split <;> decide
      obtain ⟨e,he⟩ := List.exists_mem_of_length_pos pos
      have hp := List.mem_filter.mp he
      exact ⟨e,hp.1,Or.inr (beq_iff_eq.mp hp.2).symm⟩

theorem ascends (e : N.toGraph.rel a b) : d a < d b :=
  (mem_filter.mp (show (a,b) ∈ uphill N d from t.table_in.2.1 ▸ List.mem_toFinset.mpr e)).2

omit t in
theorem attainable (t : Table N n k B R L d) {v : ℕ} (hv : v ∈ N.V) : N.toGraph.anc N.root v := by
  by_cases eq : v = N.root
  · rw [eq]; exact .refl
  have pos : 0 < N.toGraph.indeg v := by
    rw [← t.table_in.2.2.2 _ (t.covers ▸ hv),entering,ite_eq_right eq]
    split <;> decide
  obtain ⟨⟨u,w⟩,he⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨arc,h⟩ := List.mem_filter.mp he
  have : w = v := beq_iff_eq.mp h
  subst w
  exact (t.attainable (show u ∈ N.V from t.covers.symm ▸ t.table_out.1 _ arc)).tail arc
termination_by d v
decreasing_by exact t.ascends arc

theorem dag : rooted N.toGraph := by
  have hr : N.root ∈ B ∪ L := mem_union_left _ t.root
  refine ⟨t.blob.2.1 t.root,?_,?_,?_,fun _ => t.attainable,?_⟩
  · rw [← t.table_in.2.2.2 _ hr]; simp [entering]
  · rw [← t.table_out.2 _ hr]; simp [leaving,t.upper_root,t.regular]
  · intro e he
    rw [t.covers]; exact ⟨t.table_out.1 e he,t.table_in.2.2.1 e he⟩
  · intro v _ loop
    have lt {a b : ℕ} (h : Relation.TransGen N.toGraph.rel a b) : d a < d b := by
      induction h with
      | single e => exact t.ascends e
      | tail _ e ih => exact lt_trans ih (t.ascends e)
    exact (lt_irrefl _) (lt loop)

theorem single (hv : v ∈ L) : N.toGraph.indeg v = 1 := by
  have ne : v ≠ N.root := fun eq => t.upper_root (eq ▸ hv)
  have away : v ∉ R := fun h => disjoint_left.mp t.apart (t.sinks h) hv
  rw [← t.table_in.2.2.2 _ (mem_union_right _ hv)]
  simp [entering,ne,away]

theorem from_core (e : N.toGraph.rel a b) : a ∈ B := by
  have h := t.table_out.1 _ e
  apply (mem_union.mp h).resolve_right
  intro ha
  have lower := (one_child e).trans (child_count N _)
  rw [← t.table_out.2 _ h,leaving,ite_eq_left ha] at lower
  contradiction

theorem core : Core N B :=
  ⟨t.blob,fun _ hv out => t.single ((mem_union.mp (t.covers ▸ hv)).resolve_left out),
    fun _ _ e _ => t.from_core e⟩

theorem level : levelAtMost N.toGraph k := by
  intro C hc
  rw [← t.levels]
  apply card_le_card
  intro v hv
  obtain ⟨h,deg⟩ := mem_filter.mp hv
  rw [← t.table_in.2.2.2 _ (t.covers ▸ hc.2.1 h),entering] at deg
  split_ifs at deg with eq inR <;> first | assumption | contradiction

theorem exits (big : 3 ≤ n) : reduced N.toGraph := by
  intro C hc max
  have eq := max B t.blob (t.core.contains t.dag hc)
  rw [← eq,← List.toFinset_card_of_nodup (t.table_in.1.filter _),List.toFinset_filter]
  have inLeaves (v : ℕ) (hv : v ∈ L) :
      (N.arcs.toFinset.filter (fun e => e.2 = v)).card = 1 :=
    by
      have h := t.single hv
      unfold Graph.indeg at h
      rw [← List.toFinset_card_of_nodup (t.table_in.1.filter _),List.toFinset_filter] at h
      simpa using h
  have count := sum_congr rfl inLeaves
  rw [sum_card_fiberwise_eq_card_filter,sum_const,t.size,smul_eq_mul,mul_one] at count
  rw [← count] at big
  apply big.trans
  apply card_le_card
  intro e he
  obtain ⟨mem,inL⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem,decide_eq_true
    ⟨t.from_core (List.mem_toFinset.mp mem),fun h => disjoint_left.mp t.apart h inL⟩⟩

theorem valid (big : 3 ≤ n) : Valid N n k := by
  refine ⟨t.dag,t.table_in.1,t.exits big,t.level,?_,?_,?_⟩
  · rw [← card_image_iff,t.leaves,t.size,card_range]
  · rw [t.leaves,t.covers]
    ext v
    rw [mem_filter]
    constructor
    · intro hv
      have h : v ∈ B ∪ L := mem_union_right _ hv
      rw [← t.table_out.2 _ h]
      exact ⟨h,by simp [leaving,hv]⟩
    · rintro ⟨h,out⟩
      rw [← t.table_out.2 _ h,leaving] at out
      split_ifs at out; assumption
  · intro v hv ne
    rw [t.covers] at hv
    rw [← t.table_in.2.2.2 _ hv,← t.table_out.2 _ hv,entering,ite_eq_right ne,leaving]
    have no : v ∈ R → v ∉ L := fun h => disjoint_left.mp t.apart (t.sinks h)
    split_ifs <;> first | decide | grind

end Table

end AllLevelsAPX
