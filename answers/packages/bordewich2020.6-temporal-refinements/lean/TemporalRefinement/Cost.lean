module

public import TemporalRefinement.Search

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {plan : Plan} {G : Graph} {e : Attempt} {n i : ℕ}


theorem chartBound_mono : Monotone chartBound := by
  intro a b h
  have h1 := Nat.mul_le_mul_left 5 h
  exact Nat.add_le_add h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))

theorem rankFanout_mono : Monotone rankFanout := by
  intro a b h
  exact Nat.mul_le_mul (chartBound_mono h)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1))

theorem trialBound_mono : Monotone trialBound := by
  intro a b h
  have hm := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (chartBound_mono h)) 1
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left hm _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right h 1))) _

theorem searchNodes_pos (B k : ℕ) : 1 ≤ searchNodes B k := by
  cases k <;> rw [searchNodes]
  omega

theorem searchNodes_mono {a b i j : ℕ} (h : a ≤ b) (hle : i ≤ j) :
    searchNodes a i ≤ searchNodes b j := by
  rw [search_nodes_eq_sum,search_nodes_eq_sum]
  exact (sum_le_sum (fun x _ => Nat.pow_le_pow_left h x)).trans
    (sum_le_sum_of_subset (range_mono (Nat.add_le_add_right hle _)))

theorem work_mono : Monotone workBound := by
  intro a b h
  exact Nat.mul_le_mul (Nat.add_le_add_right h _) (searchNodes_mono (rankFanout_mono h) h)

theorem reduced_fanout (m : Bool) (k : ℕ) (hr : Reduced P) :
    (selections m P k).card ≤ rankFanout k := by
  rw [selections]
  split
  next h =>
    have he := pair_free (show chooseOne _ h ∈ freePairs P from
      (exists_min_image _ OrderCode.key h).choose_spec.1)
    exact (hr _ _ he).elim
  split
  next h => exact options_bound h m P (level P)
  rw [card_empty]
  exact Nat.zero_le _

theorem node_bound (m : Bool) (P : Profile) (n k : ℕ) :
    nodes m n P k ≤ n * searchNodes (rankFanout k) k := by
  induction n generalizing P k with
  | zero => simp [nodes]
  | succ i ih =>
    rw [nodes,Nat.succ_mul]
    have hpos := searchNodes_pos (rankFanout k) k
    split
    · omega
    by_cases he : (freePairs P).Nonempty
    · rw [selections,dite_eq_left he,sum_singleton]
      simp only [card_singleton,Nat.sub_self,Nat.sub_zero]
      exact (Nat.add_le_add hpos (ih _ _)).trans (Nat.add_comm _ _).le
    have hr := no_pairs he
    cases k with
    | zero =>
      have hnil : selections m P 0 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨hm,hc⟩ := selection_valid ha
        have := hm.positive hr
        omega
      rw [hnil,sum_empty]
      omega
    | succ k =>
      let b := rankFanout (k+1)
      have hchild (a : Attempt) (ha : a ∈ selections m P (k+1)) :
          nodes m i (restrict P a.1) (k+1-(a.2.card-1)) ≤ i * searchNodes b k := by
        have hh := (selection_valid ha).1.positive hr
        have hle : k+1-(a.2.card-1) ≤ k := by omega
        exact (ih _ _).trans (Nat.mul_le_mul_left _
          (searchNodes_mono (rankFanout_mono (Nat.sub_le _ _)) hle))
      have hh := sum_le_sum hchild
      rw [sum_const,smul_eq_mul] at hh
      have hv : (selections m P (k+1)).card ≤ b := reduced_fanout m _ hr
      have hle := hh.trans (Nat.mul_le_mul_right _ hv)
      have heq : b * (i * searchNodes b k) = i * (b * searchNodes b k) :=
        Nat.mul_left_comm _ _ _
      rw [heq] at hle
      change 1 + _ ≤ i * searchNodes b (k+1) + searchNodes b (k+1)
      rw [searchNodes,mul_add,mul_one]
      omega

theorem rank_work (m : Bool) (P : Profile) (k : ℕ) :
    workload m P k ≤ P.taxa.card * workBound k := by
  unfold workload workBound
  have he (j : ℕ) (hj : j ∈ range (k+1)) :
      nodes m P.taxa.card P j ≤ P.taxa.card * searchNodes (rankFanout k) k := by
    have hle := Nat.le_of_lt_succ (mem_range.mp hj)
    exact (node_bound _ _ _ _).trans
      (Nat.mul_le_mul_left _ (searchNodes_mono (rankFanout_mono hle) hle))
  refine (sum_le_sum he).trans ?_
  rw [sum_const,card_range,smul_eq_mul,Nat.mul_left_comm]

theorem rank_construction (m : Bool) (P : Profile) (k : ℕ) (hp : good P) :
    workload m P k ≤ P.taxa.card * workBound k ∧
    ((∃ s, optimal m P k s) ↔ Feasible m P k) ∧
    ∀ s, optimal m P k s → (∃ G, Written m P.taxa s G) ∧ ∀ G, Written m P.taxa s G →
      valid m G P.taxa ∧ (∀ t ∈ P.rows, Displays G P.taxa t) ∧ rank G ≤ k ∧
      ∀ r, Feasible m P r → rank G ≤ r := by
  exact ⟨rank_work _ _ _,optimal_exists hp,fun _ ho =>
    ⟨optimal_written ho,fun _ hw => optimal_network hp ho hw⟩⟩

theorem bill_le (P : Profile) (k : ℕ) :
    1 + trialBill P k ≤ nodeCost P.taxa.card k := by
  unfold nodeCost trialBill
  split
  · omega
  next h =>
    split
    next hbound =>
      have hc := chart_exists (no_pairs h)
      have hn : nearEnds (chart P) (level P) k ⊆ P.taxa := by
        intro x hx
        obtain ⟨A,ha,hx,_⟩ := near_mem.mp hx
        exact hc.inside _ ha hx
      have hmax (x : ℕ) :
          (∑ e ∈ trials (chart P) (level P) x k, (1 + ∑ A ∈ e.1, A.card)) ≤
            trialBound k * (1+P.taxa.card) := by
        apply (sum_le_sum (fun e (he : e ∈ trials (chart P) (level P) x k) =>
          sweep_fuel hc (mem_product.mp he).1)).trans
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (trial_count hbound _ _)
      apply Nat.add_le_add_left
      apply (sum_le_sum (fun x _ => hmax x)).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card hn)
    omega

theorem nodeCost_mono {a b i j : ℕ} (h : a ≤ b) (h' : i ≤ j) :
    nodeCost a i ≤ nodeCost b j :=
  Nat.add_le_add_left (Nat.mul_le_mul h (Nat.mul_le_mul (trialBound_mono h')
    (Nat.add_le_add_left h 1))) 1

theorem charges_le (m : Bool) (n : ℕ) (P : Profile) (k : ℕ) :
    charges m n P k ≤ nodes m n P k * nodeCost P.taxa.card k := by
  induction n generalizing P k with
  | zero => simp [charges]
  | succ n ih =>
    rw [charges,nodes]
    split
    · rw [Nat.one_mul]
      unfold nodeCost
      omega
    rw [add_mul,one_mul,sum_mul]
    refine Nat.add_le_add (bill_le P k) (sum_le_sum ?_)
    intro a _
    apply (ih _ _).trans
    exact Nat.mul_le_mul_left _ (nodeCost_mono (card_le_card (erase_subset _ _))
      (Nat.sub_le _ _))

theorem total_le (m : Bool) (P : Profile) (k : ℕ) :
    total m P k ≤ (P.taxa.card * workBound k) * nodeCost P.taxa.card k := by
  apply le_trans _ (Nat.mul_le_mul_right _ (rank_work m P k))
  unfold workload total
  rw [sum_mul]
  refine sum_le_sum ?_
  intro j hj
  exact (charges_le _ _ _ _).trans (Nat.mul_le_mul_left _
    (nodeCost_mono (le_refl _) (Nat.le_of_lt_succ (mem_range.mp hj))))

end TemporalRefinement
