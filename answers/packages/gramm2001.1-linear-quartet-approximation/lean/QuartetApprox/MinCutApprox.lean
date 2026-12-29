module
public import QuartetApprox.MinCutLoss
@[expose] public section
namespace QuartetApprox.MinCut

/-- The exact local minimum-cut specification used in the source algorithm.
The implementation must produce these cuts; the approximation proof does not
assume a running-time bound or a decision oracle. -/
def minimumAtRoot (requests : List (Request Nat)) (l r : Tree Nat) : Prop :=
  ∀ A ⊆ (labels (.fork l r)).toFinset, A.Nonempty →
    ((labels (.fork l r)).toFinset \ A).Nonempty →
    cutCost requests (labels l).toFinset ≤ cutCost requests A

/-- Every split in the actual output tree is a global minimum cut of its
inherited requests. -/
def RecursiveMinCut (requests : List (Request Nat)) : Tree Nat → Prop
  | .tip _ => True
  | .fork l r => minimumAtRoot requests l r ∧
      RecursiveMinCut (restrictRequests (labels l).toFinset requests) l ∧
      RecursiveMinCut (restrictRequests (labels r).toFinset requests) r

theorem requests_nil_of_small (t : Tree Nat) (requests : List (Request Nat))
    (proper : ∀ q ∈ requests, [q.close₁,q.close₂,q.far].Nodup)
    (cover : ∀ q ∈ requests, ∀ x ∈ [q.close₁,q.close₂,q.far], x ∈ labels t)
    (small : (labels t).length < 3) : requests=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  have bound := (proper q hq).length_le_of_subset (cover q hq)
  simp only [List.length_cons,List.length_nil] at bound
  omega

/-- The source's comparator-root argument bounds the minimum cut by the
loss of any actual comparator on the same labels. -/
theorem minimum_cut_le_comparator (l r t : Tree Nat) (requests : List (Request Nat))
    (unique : (labels (.fork l r)).Nodup)
    (same : (labels t).Perm (labels (.fork l r)))
    (cover : ∀ q ∈ requests, ∀ x ∈ [q.close₁,q.close₂,q.far], x ∈ labels (.fork l r))
    (minimum : minimumAtRoot requests l r) :
    cutCost requests (labels l).toFinset ≤ tripleLoss t requests := by
  have hlenl : 0 < (labels l).length := List.length_pos_iff.mpr (labels_ne_nil l)
  have hlenr : 0 < (labels r).length := List.length_pos_iff.mpr (labels_ne_nil r)
  cases t with
  | tip x =>
    have hlength := same.length_eq
    simp only [labels,List.length_append,List.length_cons,List.length_nil] at hlength
    omega
  | fork a b =>
    have hab : (labels (.fork a b)).Nodup := same.nodup_iff.mpr unique
    have hd := List.disjoint_of_nodup_append hab
    have sub : (labels a).toFinset ⊆ (labels (.fork l r)).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (same.mem_iff.mp (List.mem_append_left _ (List.mem_toFinset.mp hx)))
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil (labels a) (labels_ne_nil a)
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil (labels b) (labels_ne_nil b)
    have hyA : y∉(labels a).toFinset := by
      intro h
      exact (List.disjoint_iff_ne.mp hd y (List.mem_toFinset.mp h) y hy) rfl
    have properCut : ((labels (.fork l r)).toFinset \ (labels a).toFinset).Nonempty := by
      refine ⟨y,Finset.mem_sdiff.mpr ⟨?_,hyA⟩⟩
      exact List.mem_toFinset.mpr (same.mem_iff.mp (List.mem_append_right _ hy))
    apply (minimum (labels a).toFinset sub ⟨x,List.mem_toFinset.mpr hx⟩ properCut).trans
    apply root_cut_le_loss
    intro q hq
    exact ⟨same.mem_iff.mpr (cover q hq _ (by simp)),
      same.mem_iff.mpr (cover q hq _ (by simp))⟩

/-- An actual comparator can be pruned to either side of any output split. -/
theorem restrict_comparator_left (l r t : Tree Nat)
    (unique : (labels (.fork l r)).Nodup)
    (same : (labels t).Perm (labels (.fork l r))) :
    ∃ u, prune (fun x => decide (x∈(labels l).toFinset)) t=some u ∧
      (labels u).Perm (labels l) := by
  let keep := fun x : Nat => decide (x∈(labels l).toFinset)
  have hd := List.disjoint_of_nodup_append unique
  have hl : (labels l).filter keep=labels l := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa [keep] using hx
  have hr : (labels r).filter keep=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have hn : x∉labels l := by
      intro h
      exact (List.disjoint_iff_ne.mp hd x h x hx) rfl
    simpa [keep] using hn
  have hp : ((labels t).filter keep).Perm (labels l) := by
    simpa [labels,List.filter_append,hl,hr] using same.filter keep
  have nonempty : (labels t).filter keep ≠ [] := by
    intro h
    have hlen := hp.length_eq
    rw [h] at hlen
    have hn := labels_ne_nil l
    simp only [List.length_nil] at hlen
    exact hn (List.length_eq_zero_iff.mp hlen.symm)
  obtain ⟨u,hu⟩ := prune_exists keep t nonempty
  refine ⟨u,hu,?_⟩
  rw [labels_of_prune keep t u hu]
  exact hp

theorem restricted_proper (A : Finset Nat) (requests : List (Request Nat))
    (proper : ∀ q∈requests, [q.close₁,q.close₂,q.far].Nodup) :
    ∀ q∈restrictRequests A requests, [q.close₁,q.close₂,q.far].Nodup := by
  intro q hq
  exact proper q (List.mem_filter.mp hq).1

theorem restricted_cover (t : Tree Nat) (requests : List (Request Nat)) :
    ∀ q∈restrictRequests (labels t).toFinset requests,
      ∀ x∈[q.close₁,q.close₂,q.far], x∈labels t := by
  intro q hq x hx
  have h : within (labels t).toFinset q := by
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact List.mem_toFinset.mp h.1
  · exact List.mem_toFinset.mp h.2.1
  · exact List.mem_toFinset.mp h.2.2

/-- The published weighted n−2 guarantee, proved for actual output and comparator
trees and their inherited request lists. A concrete implementation may use any
correct global minimum-cut routine; no optimal-tree oracle is used here. -/
theorem recursive_approximation (t : Tree Nat) (requests : List (Request Nat))
    (recursive : RecursiveMinCut requests t) (unique : (labels t).Nodup)
    (proper : ∀ q∈requests, [q.close₁,q.close₂,q.far].Nodup)
    (cover : ∀ q∈requests, ∀ x∈[q.close₁,q.close₂,q.far], x∈labels t)
    (comparator : Tree Nat) (same : (labels comparator).Perm (labels t)) :
    tripleLoss t requests ≤ ((labels t).length-2)*tripleLoss comparator requests := by
  induction t generalizing requests comparator with
  | tip x =>
    have hn := requests_nil_of_small (.tip x) requests proper cover (by simp [labels])
    simp [hn,tripleLoss]
  | fork l r ihl ihr =>
    by_cases small : (labels (.fork l r)).length < 3
    · have hn := requests_nil_of_small (.fork l r) requests proper cover small
      simp [hn,tripleLoss]
    have nl : 0 < (labels l).length := List.length_pos_iff.mpr (labels_ne_nil l)
    have nr : 0 < (labels r).length := List.length_pos_iff.mpr (labels_ne_nil r)
    obtain ⟨hl,hrecL,hrecR⟩ := recursive
    obtain ⟨u,hu,hsu⟩ := restrict_comparator_left l r comparator unique same
    have swap : (labels (.fork l r)).Perm (labels (.fork r l)) := List.perm_append_comm
    obtain ⟨v,hv,hsv⟩ := restrict_comparator_left r l comparator
      (swap.nodup_iff.mp unique) (same.trans swap)
    have hL := ihl (restrictRequests (labels l).toFinset requests) hrecL unique.of_append_left
      (restricted_proper _ _ proper) (restricted_cover l requests) u hsu
    have hR := ihr (restrictRequests (labels r).toFinset requests) hrecR unique.of_append_right
      (restricted_proper _ _ proper) (restricted_cover r requests) v hsv
    rw [restriction_loss (labels l).toFinset comparator u hu requests] at hL
    rw [restriction_loss (labels r).toFinset comparator v hv requests] at hR
    have cut := minimum_cut_le_comparator l r comparator requests unique same cover hl
    have apart : Disjoint (labels l).toFinset (labels r).toFinset := clades_disjoint l r unique
    have charged := disjoint_restriction_loss_le (labels l).toFinset (labels r).toFinset comparator requests apart
    have boundL : (labels l).length-2 ≤ (labels (.fork l r)).length-3 := by
      simp only [labels,List.length_append] at small ⊢
      omega
    have boundR : (labels r).length-2 ≤ (labels (.fork l r)).length-3 := by
      simp only [labels,List.length_append] at small ⊢
      omega
    rw [fork_loss l r requests unique proper cover]
    calc
      _ ≤ tripleLoss comparator requests +
          ((labels (.fork l r)).length-3)*tripleLoss comparator (restrictRequests (labels l).toFinset requests) +
          ((labels (.fork l r)).length-3)*tripleLoss comparator (restrictRequests (labels r).toFinset requests) := by
        exact Nat.add_le_add (Nat.add_le_add cut (hL.trans (Nat.mul_le_mul_right _ boundL)))
          (hR.trans (Nat.mul_le_mul_right _ boundR))
      _ = tripleLoss comparator requests + ((labels (.fork l r)).length-3)*
          (tripleLoss comparator (restrictRequests (labels l).toFinset requests)+
           tripleLoss comparator (restrictRequests (labels r).toFinset requests)) := by ring
      _ ≤ tripleLoss comparator requests + ((labels (.fork l r)).length-3)*tripleLoss comparator requests := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ charged) _
      _ = ((labels (.fork l r)).length-2)*tripleLoss comparator requests := by
        have h : (labels (.fork l r)).length-2=1+((labels (.fork l r)).length-3) := by omega
        rw [h]
        ring

end QuartetApprox.MinCut
