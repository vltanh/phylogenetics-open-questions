module

public import BlockParsimony.Assemble

set_option autoImplicit false

@[expose] public section

namespace BlockParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V A I R C B : Type} {g : Net V} {vs : List V}
variable {p : Plan V R C} {fixed : V → Prop}

theorem finish {α : Type} (step : α → α → Prop) (price : α → ℕ)
    (P : α → Prop) (a : α) (ha : P a)
    (dec : ∀ u v, step u v → price v < price u)
    (keep : ∀ u v, step u v → P u → P v) :
    let b := descend step a (price a)
    P b ∧ price b ≤ price a ∧ ¬∃ c, step b c := by
  have go (n : ℕ) : let b := descend step a n
      P b ∧ price b ≤ price a ∧ (price b + n ≤ price a ∨ ¬∃ c, step b c) := by
    induction n with
    | zero => exact ⟨ha,le_rfl,Or.inl le_rfl⟩
    | succ n ih =>
      let u := descend step a n
      change P u ∧ price u ≤ _ ∧ (price u + n ≤ _ ∨ _) at ih
      simp only [descend]
      split
      · rename_i h
        have hd : price h.choose < price u := dec _ _ h.choose_spec
        have old := ih.2.2.resolve_right (not_not.mpr h)
        exact ⟨keep _ _ h.choose_spec ih.1,hd.le.trans ih.2.1, Or.inl (by omega)⟩
      · exact ⟨ih.1,ih.2.1,Or.inr (by assumption)⟩
  obtain ⟨hp,hu,hh⟩ := go (price a)
  refine ⟨hp,hu,?_⟩
  rintro ⟨c,hc⟩
  have hd := dec _ _ hc
  have hs := hh.resolve_right (not_not.mpr ⟨c,hc⟩)
  omega

variable [Fintype I] [Fintype C] [Nonempty A]

theorem improves (ho : g.Ordered vs) (hs : p.sealed g vs.toFinset)
    (w : I → ℕ) (fixed : V → Prop) (s : Switch V) (X : V → I → A) :
    let b := improve g p vs fixed w s X
    agrees fixed X b.2 ∧ energy g (distance w) vs.toFinset b.1 b.2 ≤
      energy g (distance w) vs.toFinset s X ∧
    stable p g (distance w) vs.toFinset fixed b.1 b.2 := by
  let step := advance (A:=A) g p vs fixed w
  let price : Switch V × (V → I → A) → ℕ := fun u =>
    energy g (distance w) vs.toFinset u.1 u.2
  let P : Switch V × (V → I → A) → Prop := fun u => agrees fixed X u.2
  have hk : ∀ u v, step u v → P u → P v := by
    rintro u v ⟨⟨r,hr⟩,_⟩ h v' hv
    exact (h _ hv).trans (hr.1 _ (Or.inl hv))
  obtain ⟨ha,hl,he⟩ := finish step price P (s,X) (fun _ _ => rfl) (fun _ _ h => h.2) hk
  refine ⟨ha,hl,?_⟩
  let b := improve g p vs fixed w s X
  change ¬∃ c, step b c at he
  intro r t Y hy
  obtain ⟨u,Z,hz⟩ := solve_shift ho hs w fixed r b.2
  have lower : price b ≤ price (u,Z) :=
    le_of_not_gt fun h => he ⟨(u,Z),⟨r,hz⟩,h⟩
  refine lower.trans ?_
  dsimp only [price]
  rw [←regroup _ (p.zone r) _ _ t,←regroup _ (p.zone r) _ _ u]
  exact sum_le_sum fun c _ => exact_shift ho hs w hz c t Y hy

omit [Fintype C] in
theorem stable_ratio [Fintype R] [Fintype B] {P : Partition V B} {k : ℕ}
    (H : Normal P g vs k fixed) (hs : p.sparse vs.toFinset)
    (w : I → ℕ) (s : Switch V) (X : V → I → A)
    (hc : stable p g (distance w) vs.toFinset fixed s X) (a : ℕ)
    (hh : scale k * (2*a+1) ≤ Fintype.card R) (Y : V → I → A)
    (he : agrees fixed Y X) :
    a * energy g (distance w) vs.toFinset s X ≤
      (a+1) * BlockOpt g (distance w) vs.toFinset fixed Y := by
  unfold BlockOpt
  obtain ⟨t,ht⟩ := attain fun t => mn fun y =>
    energy g (distance w) vs.toFinset t (patch fixed Y y)
  obtain ⟨y,hy⟩ := attain fun y =>
    energy g (distance w) vs.toFinset t (patch fixed Y y)
  rw [←ht,←hy]
  have ok : agrees fixed X (patch fixed Y y) := by
    intro v hv
    simp [patch,hv,he _ hv]
  exact rearrange (by unfold scale widthLoss;omega) hh (H.gap hs w s t X _ ok hc)

theorem approximate [Fintype R] [Fintype B] {P : Partition V B} {k : ℕ}
    (H : Normal P g vs k fixed) (hs : p.sparse vs.toFinset)
    (he : p.sealed g vs.toFinset) (w : I → ℕ) (s : Switch V) (X : V → I → A)
    (a : ℕ) (hh : scale k * (2*a+1) ≤ Fintype.card R) :
    let b := improve g p vs fixed w s X
    agrees fixed X b.2 ∧ energy g (distance w) vs.toFinset b.1 b.2 ≤
      energy g (distance w) vs.toFinset s X ∧
    a * energy g (distance w) vs.toFinset b.1 b.2 ≤
      (a+1) * BlockOpt g (distance w) vs.toFinset fixed X := by
  obtain ⟨ha,hl,hc⟩ := improves H.ordered he w fixed s X
  exact ⟨ha,hl,stable_ratio H hs w _ _ hc a hh X ha⟩

end
end BlockParsimony
