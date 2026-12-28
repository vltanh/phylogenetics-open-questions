module

public import StickyStar.Product
public import StickyStar.Levels

@[expose] public section
namespace StickyStar
open Finset
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

open scoped Classical

private theorem subfamily {Y : Type*} [DecidableEq Y] (D : Finset Y)
    (S : Finset (Finset Y)) (g : Finset Y → Finset Y)
    (h : ∀ A ∈ S, g A ⊆ D ∧ (g A).Nonempty) (inj : Set.InjOn g ↑S)
    (z : ℝ) (hz : 0 ≤ z) : ∑ A ∈ S, z ^ (g A).card ≤ (1+z)^D.card-1 := by
  have ss : S.image g ⊆ D.powerset.erase ∅ := by
    intro C hc
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hc
    exact mem_erase.mpr ⟨(h A ha).2.ne_empty,mem_powerset.mpr (h A ha).1⟩
  have eq : (∑ A ∈ D.powerset, z ^ A.card) = (1+z)^D.card := by
    simpa using (prod_one_add (f := fun _ => z) D).symm
  have pos : (∅ : Finset Y) ∈ D.powerset := by simp
  rw [← sum_image (f := fun C => z ^ C.card) inj, ← eq,
    ← sum_erase_add _ _ pos]
  simp only [card_empty,pow_zero,add_sub_cancel_right]
  exact sum_le_sum_of_subset_of_nonneg ss fun _ _ _ => by positivity

theorem pack_cuts (z : ℝ) (hz : 0 ≤ z) :
    ∑ A ∈ properCuts X, z ^ min A.card (coords X \ A).card ≤
      2*((1+z)^(coords X).card - 1) := by
  let D := coords X
  let S := properCuts X
  have val : ∀ A ∈ S, A ⊆ D ∧ A.Nonempty ∧ (D \ A).Nonempty := by
    intro A ha
    obtain ⟨p,q,r,_⟩ := mem_filter.mp ha
    exact ⟨mem_powerset.mp p,q,r⟩
  have inj : Set.InjOn (fun A => D \ A) ↑S := by
    intro A ha B hb e
    change D \ A = D \ B at e
    rw [← Finset.sdiff_sdiff_eq_self (val A ha).1,e, Finset.sdiff_sdiff_eq_self (val B hb).1]
  calc
    _ ≤ ∑ A ∈ S, (z^A.card + z^(D \ A).card) := by
      apply sum_le_sum
      intro A _
      unfold D
      rw [min_def]
      split
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib, two_mul]
      exact add_le_add
        (subfamily D S id (fun A ha => ⟨(val A ha).1,(val A ha).2.1⟩) (fun _ _ _ _ e => e) z hz)
        (subfamily D S (fun A => D \ A) (fun A ha =>
          ⟨sdiff_subset,(val A ha).2.2⟩) inj z hz)

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem all_cuts [Nonempty (Frame X)] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (t : I → Frame X)
    (bad : (I → Equiv.Perm X) → Prop)
    (hbad : ∀ σ, bad σ → ∃ A ∈ properCuts X,
      supportScore w (fun i => frameAction (σ i) (t i)) (cutArray A) ≤ 0) :
    risk bad ≤
      2*((1+Real.exp (-(∑ i, w i)/(32*((coords X).card : ℝ))))^(coords X).card - 1) := by
  refine (risk_union (properCuts X) bad
    (fun A σ => supportScore w (fun i => frameAction (σ i) (t i)) (cutArray A) ≤ 0) hbad).trans ?_
  apply le_trans _ (pack_cuts _ (Real.exp_pos _).le)
  apply sum_le_sum
  intro A ha
  obtain ⟨p,_,_,s⟩ := mem_filter.mp ha
  exact single_cut A (mem_powerset.mp p) s w hw h1 t

end
end StickyStar
