module
public import QuartetApprox.Models
@[expose] public section
namespace QuartetApprox

/-- The original explicit query enumerator lists the usual fixed-length sublists. -/
theorem choose_perm_sublists (k : Nat) (xs : List Nat) :
    (choose k xs).Perm (xs.sublistsLen k) := by
  induction k generalizing xs with
  | zero => simp [choose]
  | succ k ih =>
    induction xs with
    | nil => simp [choose]
    | cons x xs ihxs =>
      simp only [choose,List.sublistsLen_succ_cons]
      exact ((ih xs).map (List.cons x) |>.append ihxs).trans List.perm_append_comm

theorem mem_choose (k : Nat) (xs tri : List Nat) :
    tri∈choose k xs ↔ tri.Sublist xs ∧ tri.length=k := by
  rw [(choose_perm_sublists k xs).mem_iff,List.mem_sublistsLen]

theorem choose_nodup (k : Nat) (xs : List Nat) (unique : xs.Nodup) : (choose k xs).Nodup :=
  (choose_perm_sublists k xs).nodup_iff.mpr (List.nodup_sublistsLen k unique)

theorem choose_length (k : Nat) (xs : List Nat) : (choose k xs).length=xs.length.choose k := by
  rw [(choose_perm_sublists k xs).length_eq,List.length_sublistsLen]

theorem query_sorted (m k : Nat) (tri : List Nat) (h : tri∈choose k (List.range m)) :
    tri.Pairwise (·<·) :=
  List.pairwise_lt_range.sublist ((mem_choose k _ tri).mp h).1

theorem sorted_query_mem (m k : Nat) (tri : List Nat) (unique : tri.Nodup)
    (length : tri.length=k) (subset : ∀ x∈tri, x < m) :
    tri.mergeSort (·≤·)∈choose k (List.range m) := by
  have perm := List.mergeSort_perm tri (·≤·)
  have hs : tri.mergeSort (·≤·) ⊆ List.range m := by
    intro x hx
    exact List.mem_range.mpr (subset x (perm.mem_iff.mp hx))
  apply (mem_choose k _ _).mpr
  refine ⟨List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (perm.nodup_iff.mpr unique) hs)
    (List.pairwise_mergeSort' (·≤·) _) ?_,?_⟩
  · exact List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)
  · simpa using perm.length_eq.trans length

def erroneousTriples (m : Nat) (data : Profile) (t : Tree Nat) : Finset (List Nat) :=
  ((choose 3 (List.range m)).filter (fun tri => tag t tri != data tri)).toFinset

theorem erroneousTriples_card (m : Nat) (data : Profile) (t : Tree Nat) :
    (erroneousTriples m data t).card=score 3 m data t := by
  exact List.toFinset_card_of_nodup ((choose_nodup 3 _ List.nodup_range).filter _)

@[simp] theorem mem_erroneousTriples (m : Nat) (data : Profile) (t : Tree Nat) (tri : List Nat) :
    tri∈erroneousTriples m data t ↔ tri∈choose 3 (List.range m) ∧ tag t tri≠data tri := by
  simp [erroneousTriples]

end QuartetApprox
