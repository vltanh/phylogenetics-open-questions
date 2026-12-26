module
public import LevelTwoWern.Defs
import LevelTwoWern.Switches
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset
open scoped Classical

private lemma gain_unique (N : Network) (h : TwoSwitches) (e : Option Arc) (C D : Finset ℕ)
    (hc : GainOrConstant N h e C) (hd : GainOrConstant N h e D) : C = D := by
  rcases hc with ⟨rfl,rfl⟩|⟨a,b,rfl,_,_,hc,_⟩
  · simpa [GainOrConstant,eq_comm] using hd
  rcases hd with ⟨he,_⟩|⟨x,y,he,_,_,hd,_⟩
  · contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  exact Subset.antisymm
    (fun i hi => (hd.2 i (hc.1 hi)).mpr ((hc.2 i (hc.1 hi)).mp hi))
    (fun i hi => (hc.2 i (hd.1 hi)).mpr ((hd.2 i (hd.1 hi)).mp hi))

private lemma gain_member (N : Network) (h : TwoSwitches) (e : Option Arc) (C : Finset ℕ)
    (ne : C ≠ ∅) (hc : GainOrConstant N h e C) :
    C ∈ GainSets N ∧ C ∈ N.leaves.powerset.erase ∅ ∧ e ∈ gainEvents N ∧ e ≠ none := by
  rcases hc with ⟨_,rfl⟩|⟨a,b,rfl,gen,sw,des,live⟩
  · contradiction
  exact ⟨⟨live,basicHistory h,a,b,gen,sw,des⟩,mem_erase.mpr ⟨ne,mem_powerset.mpr des.1⟩,
    mem_insert_of_mem (mem_image.mpr ⟨(a,b),gen,rfl⟩),Option.some_ne_none _⟩

private lemma empty_gain (N : Network) (h : TwoSwitches) (e : Option Arc) :
    GainOrConstant N h e ∅ ↔ e = none := by
  simp [GainOrConstant]

private lemma gain_allocation (N : Network)
    (avail : ∀ C ∈ GainSets N, ∃ h e, GainOrConstant N h e C)
    (δ : ℚ) (hδ : 0 < δ) (cap : ((N.leaves.powerset.erase ∅).card:ℚ) * δ < 1/9) :
    ∃ p : JointGain, PositiveJointGain N p ∧
      (∀ C, C ≠ ∅ → ObservedGain N p C = if C ∈ GainSets N then δ else 0) ∧
      ObservedGain N p ∅ = (∑ _h : TwoSwitches, (1/9:ℚ)) -
        ∑ C ∈ N.leaves.powerset.erase ∅, if C ∈ GainSets N then δ else 0 := by
  let U := N.leaves.powerset.erase ∅
  let events (h : TwoSwitches) (C : Finset ℕ) :=
    (gainEvents N).filter (fun e => GainOrConstant N h e C)
  let count (h : TwoSwitches) (C : Finset ℕ) := ((events h C).card : ℚ)
  let total (C : Finset ℕ) := ∑ h, count h C
  let unit (C : Finset ℕ) := δ / total C
  have nn (h : TwoSwitches) (C : Finset ℕ) : 0 ≤ count h C := Nat.cast_nonneg _
  have hn (C : Finset ℕ) : 0 ≤ total C := sum_nonneg (fun h _ => nn h C)
  have sub (h : TwoSwitches) (C : Finset ℕ) : count h C ≤ total C :=
    single_le_sum (fun k _ => nn k C) (mem_univ h)
  have pos (C : Finset ℕ) (live : C ∈ GainSets N) : 0 < total C := by
    obtain ⟨h,e,he⟩ := avail C live
    have ev := (gain_member N h e C live.1.ne_empty he).2.2.1
    exact lt_of_lt_of_le (Nat.cast_pos.mpr (card_pos.mpr ⟨e,mem_filter.mpr ⟨ev,he⟩⟩)) (sub h C)
  have mass (C : Finset ℕ) (ne : C ≠ ∅) :
      (∑ h, count h C * unit C) = if C ∈ GainSets N then δ else 0 := by
    rw [← sum_mul]
    by_cases live : C ∈ GainSets N
    · rw [ite_eq_left live]
      exact mul_div_cancel₀ _ (pos _ live).ne'
    · have nil (h : TwoSwitches) : events h C = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        exact live (gain_member N h e C ne (mem_filter.mp he).2).1
      simp [live,count,nil]
  let rest (h : TwoSwitches) := 1/9 - ∑ C ∈ U, count h C * unit C
  have rest_pos (h : TwoSwitches) : 0 < rest h := by
    apply sub_pos.mpr
    refine lt_of_le_of_lt ?_ cap
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro C _
    by_cases ht : total C = 0
    · simp [unit,ht,hδ.le]
    · refine (mul_le_mul_of_nonneg_right (sub h C) (div_nonneg hδ.le (hn C))).trans_eq ?_
      exact mul_div_cancel₀ δ ht
  let part (h : TwoSwitches) (e : Option Arc) :=
    ∑ C ∈ U, if GainOrConstant N h e C then unit C else 0
  let p : JointGain := fun h e => part h e + if e = none then rest h else 0
  have at_none (h : TwoSwitches) : p h none = rest h := by
    have hp : part h none = 0 := by
      apply sum_eq_zero
      intro C hc
      exact ite_eq_right fun he => (gain_member N h none C (mem_erase.mp hc).1 he).2.2.2 rfl
    simp [p,hp]
  have at_live (h : TwoSwitches) (e : Option Arc) (C : Finset ℕ)
      (ne : C ≠ ∅) (he : GainOrConstant N h e C) : p h e = unit C := by
    obtain ⟨_,hc,_,en⟩ := gain_member N h e C ne he
    unfold p part
    rw [ite_eq_right en,add_zero,sum_eq_single_of_mem C hc,ite_eq_left he]
    intro D _ neq
    exact ite_eq_right fun hd => neq (gain_unique N h e D C hd he)
  have none_mem : none ∈ gainEvents N := mem_insert_self _ _
  refine ⟨p,⟨?_,?_,?_⟩,?_,?_⟩
  · intro h
    have part_sum : ∑ e ∈ gainEvents N, part h e = ∑ C ∈ U, count h C * unit C := by
      unfold part
      rw [sum_comm]
      apply sum_congr rfl
      intro C _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    unfold p
    rw [sum_add_distrib, part_sum, sum_ite_eq', ite_eq_left none_mem]
    unfold rest
    ring
  · intro h e C he
    by_cases ne : C = ∅
    · subst C
      rw [(empty_gain N h e).mp he,at_none]
      exact rest_pos h
    rw [at_live h e C ne he]
    exact div_pos hδ (pos C (gain_member N h e C ne he).1)
  · intro h e absent
    have en : e ≠ none := fun eq => absent ∅ ((empty_gain N h e).mpr eq)
    simp [p,part,absent,en]
  · intro C ne
    refine Eq.trans ?_ (mass C ne)
    unfold ObservedGain
    apply sum_congr rfl
    intro h _
    change (∑ e ∈ events h C, p h e) = ((events h C).card:ℚ) * unit C
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun e he => at_live h e C ne (mem_filter.mp he).2
  · have all_none (h : TwoSwitches) : events h ∅ = {none} := by
      ext e
      simp only [events,mem_filter,empty_gain,mem_singleton]
      exact and_iff_right_of_imp fun eq => eq.symm ▸ none_mem
    change (∑ h, ∑ e ∈ events h ∅, p h e) = _
    simp only [all_none,sum_singleton,at_none,rest,sum_sub_distrib]
    rw [sum_comm (s := univ) (t := U)]
    exact congrArg (_ - ·) (sum_congr rfl fun C hc => mass C (mem_erase.mp hc).1)

private lemma available_gain (N : Network) (hc : N.contacts = firstNet.contacts) :
    ∀ C ∈ GainSets N, ∃ h e, GainOrConstant N h e C := by
  rintro C ⟨live,h,a,b,gen,sw,des⟩
  rw [switch_basic hc h] at sw
  exact ⟨(h (10,11), h (14,15)),some (a,b),.inr
    ⟨a,b,rfl,gen,sw,(descends_basic hc h b C).mp des,live⟩⟩

theorem gain_collision (same : GainSets firstNet = GainSets secondNet) :
    ∃ p q : JointGain, PositiveJointGain firstNet p ∧ PositiveJointGain secondNet q ∧
      ∀ C, ObservedGain firstNet p C = ObservedGain secondNet q C := by
  have cap : ((firstNet.leaves.powerset.erase ∅).card : ℚ) * (1/2000) < 1/9 := by
    rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)), card_powerset]
    norm_num [firstNet]
  obtain ⟨p,hp,liveP,emptyP⟩ := gain_allocation firstNet (available_gain firstNet rfl)
    (1/2000) (by norm_num) cap
  obtain ⟨q,hq,liveQ,emptyQ⟩ := gain_allocation secondNet (available_gain secondNet rfl)
    (1/2000) (by norm_num) cap
  refine ⟨p,q,hp,hq,?_⟩
  intro C
  by_cases ne : C = ∅
  · subst C
    rw [emptyP,emptyQ,same]
    rfl
  rw [liveP C ne,liveQ C ne,same]

end LevelTwoWern
