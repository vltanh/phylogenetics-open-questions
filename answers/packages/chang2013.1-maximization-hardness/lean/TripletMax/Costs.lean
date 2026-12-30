module

public import TripletMax.CostDefs
public import TripletMax.Clades

@[expose] public section

namespace TripletMax

open Finset
variable {A B X : Clade} {t : Tree}

theorem not_both (a : A.Nonempty) (d : Disjoint B X) (u : A ⊆ X) :
    ¬ A ⊆ B := by
  obtain ⟨x,hx⟩ := a
  exact fun v => disjoint_left.mp d (v hx) (u hx)

theorem lca_prefix (ht : WellFormed t) (a : A.Nonempty) (ab : A ⊆ B) :
    List.IsPrefix (lca t B) (lca t A) := by
  induction t with
  | leaf => exact List.nil_prefix
  | fork l r il ir =>
    obtain ⟨hl,hr,h⟩ := ht
    by_cases bl : B ⊆ leaves l
    · obtain ⟨s,hs⟩ := il hl
      exact ⟨s,by simp [lca, bl, ab.trans bl, hs]⟩
    by_cases br : B ⊆ leaves r
    · obtain ⟨s,hs⟩ := ir hr
      exact ⟨s,by simp [lca, bl, br, ab.trans br, not_both a h (ab.trans br), hs]⟩
    · simp [lca, bl, br]

theorem strict_depth (ht : WellFormed t) (a : A.Nonempty) (ab : A ⊆ B)
    (ne : lca t B ≠ lca t A) : depth t B < depth t A := by
  have s := lca_prefix ht a ab
  exact lt_of_le_of_ne s.length_le (fun h => ne (s.eq_of_length h))

theorem node_lower (ht : WellFormed t) (l r : Tree) :
    2 ≤ span t (leaves l) (leaves r) + 2 * nodeDup t (leaves l) (leaves r) := by
  unfold nodeDup
  split
  · omega
  · rename_i h
    obtain ⟨a,b⟩ := not_or.mp h
    have := strict_depth ht (leaves_live l) subset_union_left a
    have := strict_depth ht (leaves_live r) subset_union_right b
    unfold span
    omega

theorem loss_lower (t g : Tree) (ht : WellFormed t) :
    2 * forks g ≤ coalescence t g + 2 * duplications t g := by
  induction g with
  | leaf => simp [forks]
  | fork l r il ir =>
    have := node_lower ht l r
    rw [forks, coalescence, duplications]
    omega

theorem event_identity (c : Goal) (t g : Tree) (ht : WellFormed t)
    (hc : c ≠ .RF) :
    eventCost c t g + offset c * forks g = linear (dcWeight c) (dupWeight c) t g := by
  rw [eventCost, ite_eq_right hc, Nat.sub_add_cancel]
  have := loss_lower t g ht
  cases c <;> simp [linear, dcWeight, dupWeight, offset] <;> omega

/-- `lem:cost` The shifted reconciliation score is a sum of local utilities. -/
theorem reconciliation_identity (c : Goal) (t : Tree) (P : Family)
    (ht : WellFormed t) (hc : c ≠ .RF) :
    total c t P + debit c P = utility (dcWeight c) (dupWeight c) t P := by
  induction P with
  | nil => simp [total, debit, utility]
  | cons g P ih =>
    change eventCost c t g + total c t P + offset c * (forks g + (P.map forks).sum) =
      linear (dcWeight c) (dupWeight c) t g + utility (dcWeight c) (dupWeight c) t P
    have := event_identity c t g ht hc
    unfold debit at ih
    rw [Nat.mul_add]
    omega

theorem depth_le (ht : WellFormed t) (A : Clade) :
    depth t A < (leaves t).card := by
  induction t with
  | leaf a => simp [depth,lca,leaves]
  | fork l r il ir =>
    obtain ⟨hl,hr,hd⟩ := ht
    have := card_pos.mpr (leaves_live l)
    have := card_pos.mpr (leaves_live r)
    rw [fork_sizes hd]
    specialize il hl
    specialize ir hr
    unfold depth at *
    rw [lca]
    split
    · rw [List.length_cons]; omega
    · split
      · rw [List.length_cons]; omega
      · change 0 < _; omega

theorem forks_size (ht : WellFormed t) : forks t + 1 = (leaves t).card := by
  induction t with
  | leaf => simp [forks,leaves]
  | fork l r il ir =>
    obtain ⟨hl,hr,hd⟩ := ht
    rw [forks, fork_sizes hd]
    have := il hl
    have := ir hr
    omega

/-- `lem:addresses` LCA depths count containing clusters. -/
theorem depth_count (ht : WellFormed t) (a : A.Nonempty) :
    (∑ C ∈ clusters t, if A ⊆ C then 1 else 0) =
    depth t A + if A ⊆ leaves t then 1 else 0 := by
  induction t with
  | leaf x => simp [clusters, depth, lca, leaves]
  | fork l r il ir =>
    obtain ⟨hl,hr,d⟩ := ht
    obtain ⟨h,k⟩ := fork_clusters d
    rw [clusters, sum_insert h, sum_union k, il hl, ir hr]
    have out (s : Tree) (n : ¬A ⊆ leaves s) : depth s A = 0 := by
      cases s with
      | leaf => rfl
      | fork u v =>
        have nu : ¬A ⊆ leaves u := fun h => n (h.trans subset_union_left)
        have nv : ¬A ⊆ leaves v := fun h => n (h.trans subset_union_right)
        simp [depth,lca,nu,nv]
    by_cases left : A ⊆ leaves l
    · have nr := not_both a d.symm left
      rw [out _ nr]
      have ok := left.trans (subset_union_left (s₂ := leaves r))
      simp only [depth, lca, left, nr, ok, ↓reduceIte, List.length_cons, leaves]
      omega
    by_cases right : A ⊆ leaves r
    · rw [out _ left]
      have ok := right.trans (subset_union_right (s₁ := leaves l))
      simp only [depth, lca, left, right, ok, ↓reduceIte, List.length_cons, leaves]
      omega
    rw [out _ left, out _ right]
    simp [depth,lca,left,right,leaves]
    split <;> simp_all

/-- `lem:addresses` Cluster separation characterizes distinct nested LCA images. -/
theorem separated_iff (ht : WellFormed t) (a : A.Nonempty) (ab : A ⊆ B)
    (sub : B ⊆ leaves t) :
    lca t A ≠ lca t B ↔ ∃ C ∈ clusters t, A ⊆ C ∧ ¬B ⊆ C := by
  have b := a.mono ab
  have count : (∑ C ∈ clusters t, if A ⊆ C ∧ ¬B ⊆ C then 1 else 0) +
      (∑ C ∈ clusters t, if B ⊆ C then 1 else 0) =
      ∑ C ∈ clusters t, if A ⊆ C then 1 else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun C _ => by
      by_cases h : B ⊆ C
      · simp [h,ab.trans h]
      · simp [h])
  rw [depth_count ht b, depth_count ht a, ite_eq_left sub, ite_eq_left (ab.trans sub)] at count
  have non : (∃ C ∈ clusters t, A ⊆ C ∧ ¬B ⊆ C) ↔
      0 < ∑ C ∈ clusters t, if A ⊆ C ∧ ¬B ⊆ C then 1 else 0 := by
    rw [sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    apply exists_congr
    intro C
    apply and_congr_right
    intro _
    split <;> simp_all
  rw [non]
  constructor
  · intro h
    have := strict_depth ht a ab (Ne.symm h)
    omega
  · intro h e
    have eq : depth t A = depth t B := congrArg List.length e
    omega

end TripletMax
