module

public import BlockParsimony.Options
public import BlockParsimony.Charge

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {A V R : Type} {g : Net V} {S : Finset V} {d : R → A → A → ℕ}
variable {L : R → V → A → Prop} {s : R → Switch V} {X : R → V → A}

theorem pick (f : Bool → ℕ) : f (decide (f true < f false)) = mn f := by
  refine Nat.le_antisymm (le_mn fun b => ?_) (mn_le _ _)
  by_cases h : f true < f false
  · rw [decide_eq_true h]
    cases b <;> omega
  · rw [decide_eq_false h]
    cases b <;> omega

theorem separate_choice (h : batchWitness g S d L s X) (i : R) :
    energy g (d i) S (s i) (X i) = ∑ v ∈ S, mn (offer g d X v i) := by
  choose t ht using fun v => attain (offer g d X v i)
  apply Nat.le_antisymm
  · refine ((h i).2 t _ (h i).1).trans ?_
    exact (sum_congr rfl (fun v _ => ht v)).le
  · exact sum_le_sum fun v _ => mn_le (offer g d X v i) (s i v)

variable [Fintype R]

theorem cost_at_vote (F : R → Bool → ℕ) :
    ∑ i, F i (decide ((∑ j, F j true) < ∑ j, F j false)) =
      (∑ i, mn (F i)) + mn (fun b => ∑ i, regret (F i) b) := by
  let t := decide ((∑ j, F j true) < ∑ j, F j false)
  have he (b : Bool) : (∑ i, F i b) = (∑ i, mn (F i)) + ∑ i, regret (F i) b := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.add_sub_of_le (mn_le _ b)).symm
  apply Nat.le_antisymm
  · obtain ⟨a,ha⟩ := attain (fun b => ∑ i, regret (F i) b)
    rw [←ha,←he a]
    exact (pick (fun b => ∑ i, F i b)).le.trans (mn_le _ a)
  · exact (Nat.add_le_add_left (mn_le _ t) _).trans_eq (he t).symm

theorem conflict_value (h : batchWitness g S d L s X) :
    commonCost g S d (merge g d X) X = privateCost g S d s X + discord g S d X := by
  unfold commonCost privateCost discord
  have he (i : R) := separate_choice h i
  simp_rw [he]
  unfold energy
  rw [sum_comm,sum_comm (s:=univ),←sum_add_distrib]
  exact sum_congr rfl fun v _ => cost_at_vote (offer g d X v)

theorem cheaper (g : Net V) (S : Finset V) (d : R → A → A → ℕ)
    (X : R → V → A) (u : Switch V) :
    commonCost g S d (merge g d X) X ≤ commonCost g S d u X := by
  unfold commonCost privateCost energy
  rw [sum_comm,sum_comm (s:=univ)]
  exact sum_le_sum fun v _ =>
    (pick (fun b => ∑ i, offer g d X v i b)).le.trans (mn_le _ (u v))

theorem no_excess (g : Net V) (v : V) (d : R → A → A → ℕ)
    (X : R → V → A) (hv : ¬g.retic v) :
    tension g d X v = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (mn_le _ false).trans ?_
  have hh (i : R) : regret (offer g d X v i) false = 0 := by
    apply Nat.sub_eq_zero_of_le
    exact le_mn fun b => by simp [offer,arc,parent_eq hv b]
  simp [hh]

theorem discord_vertex (hd : 0 < discord g S d X) :
    ∃ v ∈ S, g.retic v ∧ 0 < tension g d X v := by
  by_contra! h
  have he : discord g S d X = 0 := by
    refine sum_eq_zero fun v hv => ?_
    by_cases hr : g.retic v
    · exact Nat.eq_zero_of_le_zero (h v hv hr)
    exact no_excess _ _ _ _ hr
  omega

theorem conflict_upper (h : batchWitness g S d L s X) (t : Switch V)
    (Y : R → V → A) (hy : ∀ r, admissible S (L r) (Y r)) :
    privateCost g S d s X ≤ commonCost g S d t Y ∧
    commonCost g S d (merge g d X) X ≤ commonCost g S d t Y + discord g S d X := by
  have he : privateCost g S d s X ≤ commonCost g S d t Y :=
    sum_le_sum fun i _ => (h i).2 t _ (hy i)
  exact ⟨he,by rw [conflict_value h];exact Nat.add_le_add_right he _⟩

end
end BlockParsimony
