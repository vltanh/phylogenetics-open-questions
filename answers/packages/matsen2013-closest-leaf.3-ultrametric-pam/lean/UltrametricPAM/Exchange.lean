import UltrametricPAM.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace UltrametricPAM

theorem diff_self {t : Shape} (s : Selection t) : diff s s = 0 := by
  induction t with
  | leaf => cases s <;> rfl
  | node l r il ir => simp [diff, il, ir]

theorem diff_le_count {t : Shape} (s o : Selection t) : diff s o ≤ count s := by
  induction t with
  | leaf => cases s <;> cases o <;> decide
  | node l r il ir => exact Nat.add_le_add (il _ _) (ir _ _)

theorem count_le_of_diff_zero {t : Shape} (s o : Selection t) (h : diff s o = 0) :
    count s ≤ count o := by
  induction t with
  | leaf => cases s <;> cases o <;> simp_all [diff, count]
  | node l r il ir =>
    simp only [diff, Nat.add_eq_zero_iff] at h
    exact Nat.add_le_add (il _ _ h.1) (ir _ _ h.2)

theorem eq_of_diff_zero {t : Shape} (s o : Selection t)
    (h : diff s o = 0) (hc : count s = count o) : s = o := by
  induction t with
  | leaf => cases s <;> cases o <;> simp_all [diff, count]
  | node l r il ir =>
    simp only [diff, Nat.add_eq_zero_iff] at h
    have hl := count_le_of_diff_zero s.1 o.1 h.1
    have hr := count_le_of_diff_zero s.2 o.2 h.2
    simp only [count] at hc
    exact Prod.ext (il _ _ h.1 (by omega)) (ir _ _ h.2 (by omega))

theorem transfer_counts {t : Shape} {s o s' o' : Selection t}
    (h : Transfer s o s' o') : count s = count s' + 1 ∧ count o' = count o + 1 := by
  induction h with
  | leaf => decide
  | left a b h ih => simp only [count]; omega
  | right a b h ih => simp only [count]; omega

theorem transfer_diffs {t : Shape} {s o s' o' : Selection t}
    (h : Transfer s o s' o') :
    diff s s' = 1 ∧ diff o o' = 0 ∧ diff s o = diff s o' + 1 ∧
    diff o s = diff o s' := by
  induction h with
  | leaf => decide
  | left a b h ih => simp only [diff, diff_self]; omega
  | right a b h ih => simp only [diff, diff_self]; omega

theorem exchange_counts {t : Shape} {s o s' o' : Selection t}
    (h : Exchange s o s' o') : count s' = count s ∧ count o' = count o := by
  induction h with
  | left a b h ih => simp only [count]; omega
  | right a b h ih => simp only [count]; omega
  | cross h₁ h₂ =>
    have h₁' := transfer_counts h₁
    have h₂' := transfer_counts h₂
    simp only [count]; omega
  | crossRev h₁ h₂ =>
    have h₁' := transfer_counts h₁
    have h₂' := transfer_counts h₂
    simp only [count]; omega

theorem exchange_diffs {t : Shape} {s o s' o' : Selection t}
    (h : Exchange s o s' o') :
    diff s s' = 1 ∧ diff s o = diff s o' + 1 := by
  induction h with
  | left a b h ih => simp only [diff, diff_self]; omega
  | right a b h ih => simp only [diff, diff_self]; omega
  | cross h₁ h₂ =>
    have h₁' := transfer_diffs h₁
    have h₂' := transfer_diffs h₂
    simp only [diff]; omega
  | crossRev h₁ h₂ =>
    have h₁' := transfer_diffs h₁
    have h₂' := transfer_diffs h₂
    simp only [diff]; omega

theorem bonus_transfer (w : ℝ) (hw : 0 ≤ w) (n m n' m' : ℕ)
    (hn : n = n' + 1) (hm : m' = m + 1) (hlt : m < n) :
    bonus w n + bonus w m ≤ bonus w n' + bonus w m' := by
  unfold bonus
  split_ifs <;> try omega
  all_goals linarith

theorem surplus_transfer {t : Shape} (w : Weights t) (hw : Nonnegative w)
    (s o : Selection t) (hlt : count o < count s) :
    ∃ s' o', Transfer s o s' o' ∧ value w s + value w o ≤ value w s' + value w o' := by
  induction t with
  | leaf =>
    cases s <;> cases o <;> simp [count] at hlt
    exact ⟨false, true, Transfer.leaf, by simp [value, count, bonus]⟩
  | node l r il ir =>
    rcases hw with ⟨hw, hl, hr⟩
    by_cases hleft : count o.1 < count s.1
    · obtain ⟨a,b,hab,hv⟩ := il _ hl s.1 o.1 hleft
      have hc := transfer_counts hab
      let hh : Transfer s o (a,s.2) (b,o.2) := Transfer.left s.2 o.2 hab
      have hc' := transfer_counts hh
      have hb := bonus_transfer w.1 hw _ _ _ _ hc'.1 hc'.2 hlt
      refine ⟨(a,s.2),(b,o.2),hh,?_⟩
      simp only [value] at *
      linarith
    · have hright : count o.2 < count s.2 := by simp only [count] at hlt; omega
      obtain ⟨a,b,hab,hv⟩ := ir _ hr s.2 o.2 hright
      let hh : Transfer s o (s.1,a) (o.1,b) := Transfer.right s.1 o.1 hab
      have hc' := transfer_counts hh
      have hb := bonus_transfer w.1 hw _ _ _ _ hc'.1 hc'.2 hlt
      refine ⟨(s.1,a),(o.1,b),hh,?_⟩
      simp only [value] at *
      linarith

theorem balanced_exchange {t : Shape} (w : Weights t) (hw : Nonnegative w)
    (s o : Selection t) (hc : count s = count o) (hd : 0 < diff s o) :
    ∃ s' o', Exchange s o s' o' ∧ value w s + value w o ≤ value w s' + value w o' := by
  induction t with
  | leaf => cases s <;> cases o <;> simp_all [count, diff]
  | node l r il ir =>
    rcases hw with ⟨hw,hl,hr⟩
    by_cases heq : count s.1 = count o.1
    · have heqr : count s.2 = count o.2 := by simp only [count] at hc; omega
      by_cases hdleft : 0 < diff s.1 o.1
      · obtain ⟨a,b,hab,hv⟩ := il _ hl s.1 o.1 heq hdleft
        let hh : Exchange s o (a,s.2) (b,o.2) := Exchange.left s.2 o.2 hab
        have hcounts := exchange_counts hh
        refine ⟨(a,s.2),(b,o.2),hh,?_⟩
        simp only [value, hcounts.1, hcounts.2]
        linarith
      · have hdright : 0 < diff s.2 o.2 := by simp only [diff] at hd; omega
        obtain ⟨a,b,hab,hv⟩ := ir _ hr s.2 o.2 heqr hdright
        let hh : Exchange s o (s.1,a) (o.1,b) := Exchange.right s.1 o.1 hab
        have hcounts := exchange_counts hh
        refine ⟨(s.1,a),(o.1,b),hh,?_⟩
        simp only [value, hcounts.1, hcounts.2]
        linarith
    · by_cases hleft : count o.1 < count s.1
      · have hright : count s.2 < count o.2 := by simp only [count] at hc; omega
        obtain ⟨a,b,hab,hv₁⟩ := surplus_transfer w.2.1 hl s.1 o.1 hleft
        obtain ⟨d,c,hdc,hv₂⟩ := surplus_transfer w.2.2 hr o.2 s.2 hright
        let hh : Exchange s o (a,c) (b,d) := Exchange.cross hab hdc
        have hcounts := exchange_counts hh
        refine ⟨(a,c),(b,d),hh,?_⟩
        simp only [value, hcounts.1, hcounts.2]
        linarith
      · have hleft' : count s.1 < count o.1 := by omega
        have hright : count o.2 < count s.2 := by simp only [count] at hc; omega
        obtain ⟨b,a,hba,hv₁⟩ := surplus_transfer w.2.1 hl o.1 s.1 hleft'
        obtain ⟨c,d,hcd,hv₂⟩ := surplus_transfer w.2.2 hr s.2 o.2 hright
        let hh : Exchange s o (a,c) (b,d) := Exchange.crossRev hba hcd
        have hcounts := exchange_counts hh
        refine ⟨(a,c),(b,d),hh,?_⟩
        simp only [value, hcounts.1, hcounts.2]
        linarith

theorem local_global_gap {t : Shape} (w : Weights t) (hw : Nonnegative w)
    (s : Selection t) (epsilon : ℝ) (hl : LocalBound w s epsilon)
    (o : Selection t) (hc : count o = count s) :
    value w o ≤ value w s + (diff s o : ℝ) * epsilon := by
  generalize hn : diff s o = n
  induction n using Nat.strong_induction_on generalizing o with
  | ind n ih =>
    by_cases hz : n = 0
    · have hso : s = o := eq_of_diff_zero s o (by omega) hc.symm
      subst o
      simp only [diff_self] at hn
      simp [← hn]
    · obtain ⟨s',o',he,hv⟩ := balanced_exchange w hw s o hc.symm (by omega)
      have hcounts := exchange_counts he
      have hdiff := exchange_diffs he
      have hl' := hl s' hcounts.1 hdiff.1
      have hi := ih (diff s o') (by omega) o' (hcounts.2.trans hc) rfl
      have hdcast : (diff s o : ℝ) = (diff s o' : ℝ) + 1 := by
        exact_mod_cast hdiff.2
      rw [← hn, hdcast]
      nlinarith

theorem local_is_global {t : Shape} (w : Weights t) (hw : Nonnegative w)
    (s : Selection t) (hl : LocalBound w s 0)
    (o : Selection t) (hc : count o = count s) : value w o ≤ value w s := by
  simpa using local_global_gap w hw s 0 hl o hc

end UltrametricPAM
