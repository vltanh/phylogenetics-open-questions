module

public import TomCompletion.IntervalDefs
public import TomCompletion.Order

@[expose] public section
namespace TomCompletion

noncomputable section

theorem vertex_bound {V : Type*} [SemilatticeInf V] [Fintype V] [OrderBot V]
    {X : Set V} [Fintype X] (hb : BreadthTwo (V := V)) (hx : Base X) :
    Fintype.card V ≤ (Fintype.card X).choose 2 + 1 := by
  classical
  let r : X := ⟨⊥, hx.1⟩
  let Y := {x : X // x ≠ r}
  let f : Sym2 Y → V := Sym2.lift ⟨fun a b => a.val.val ⊓ b.val.val, fun _ _ => inf_comm _ _⟩
  let g : Option (Sym2 Y) → V := (Option.elim · ⊥ f)
  have hs : Function.Surjective g := by
    intro v
    by_cases hv : v = ⊥
    · exact ⟨none, hv.symm⟩
    obtain ⟨⟨a, b⟩, he⟩ := pair_coverage hb hx v
    change a.val ⊓ b.val = v at he
    have ha : a ≠ r := by
      rintro rfl
      exact hv (he.symm.trans (bot_inf_eq _))
    have hb' : b ≠ r := by
      rintro rfl
      exact hv (he.symm.trans (inf_bot_eq _))
    exact ⟨some s(⟨a, ha⟩, ⟨b, hb'⟩), he⟩
  have hc : Fintype.card Y + 1 = Fintype.card X := by
    rw [← Fintype.card_option]
    exact Fintype.card_congr (Equiv.optionSubtypeNe r)
  simpa only [Fintype.card_option, Sym2.card, hc] using Fintype.card_le_of_surjective g hs

variable {n : ℕ}

theorem segment_eq {x y : Segment n} : x = y ↔ x.lo = y.lo ∧ x.hi = y.hi := by
  cases x
  cases y
  simp

theorem extremes_bijective (n : ℕ) : Function.Bijective (extremes (n := n)) := by
  constructor
  · intro x y h
    simp only [extremes, Sym2.eq_iff, Fin.ext_iff] at h
    have hx := x.valid
    have hy := y.valid
    rw [segment_eq]
    omega
  · intro z
    refine Sym2.inductionOn z ?_
    intro i j
    rcases le_total i.val j.val with h | h
    · exact ⟨⟨i.val, j.val, h, j.isLt⟩, rfl⟩
    · exact ⟨⟨j.val, i.val, h, i.isLt⟩, Sym2.eq_swap⟩

theorem endpoint_injective (n : ℕ) : Function.Injective (endpoint (n := n)) := by
  intro i j h
  cases i <;> cases j <;> simp [endpoint, segment_eq, Fin.ext_iff] at h ⊢
  exact h

theorem hull_size (n : ℕ) :
    Fintype.card (Hull n) = (n + 1).choose 2 + 1 ∧
    Fintype.card (Set.range (endpoint (n := n))) = n + 1 := by
  constructor
  · have h := Fintype.card_congr (Equiv.ofBijective _ (extremes_bijective n))
    change Fintype.card (Option (Segment n)) = _
    rw [Fintype.card_option, h, Sym2.card, Fintype.card_fin]
  · rw [← Fintype.card_congr (Equiv.ofInjective _ (endpoint_injective n)),
      Fintype.card_option, Fintype.card_fin]

theorem segment_breadth (n : ℕ) : BreadthTwo (V := Segment n) := by
  intro x y z
  simp only [segment_eq]
  change min (min x.lo y.lo) z.lo = min x.lo y.lo ∧
      max (max x.hi y.hi) z.hi = max x.hi y.hi ∨
    min (min x.lo y.lo) z.lo = min x.lo z.lo ∧
      max (max x.hi y.hi) z.hi = max x.hi z.hi ∨
    min (min x.lo y.lo) z.lo = min y.lo z.lo ∧
      max (max x.hi y.hi) z.hi = max y.hi z.hi
  omega

theorem hull_breadth (n : ℕ) : BreadthTwo (V := Hull n) := by
  intro x y z
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe <;>
    induction z using WithBot.recBotCoe <;> simp only [bot_inf_eq, inf_bot_eq, true_or,
      or_true, ← WithBot.coe_inf, WithBot.coe_eq_coe, eq_self]
  exact segment_breadth n _ _ _

theorem segment_order {x y : Segment n} : x ≤ y ↔ x.lo ≤ y.lo ∧ y.hi ≤ x.hi := Iff.rfl

theorem segment_cover {x y : Segment n} :
    x ⋖ y ↔ (x.lo + 1 = y.lo ∧ x.hi = y.hi) ∨ (x.lo = y.lo ∧ x.hi = y.hi + 1) := by
  constructor
  · intro h
    have hle := segment_order.mp h.le
    have hne := mt segment_eq.mpr h.ne
    have hv := y.valid
    by_cases hl : x.lo < y.lo
    · let z : Segment n := ⟨y.lo - 1, y.hi, by omega, y.bound⟩
      have hxz : x ≤ z := by rw [segment_order]; dsimp [z]; omega
      have hzy : z ≤ y := by rw [segment_order]; dsimp [z]; omega
      have he := h.eq_or_eq hxz hzy
      simp only [segment_eq, z] at he
      omega
    · have ht := x.bound
      let z : Segment n := ⟨y.lo, y.hi + 1, by omega, by omega⟩
      have hxz : x ≤ z := by rw [segment_order]; dsimp [z]; omega
      have hzy : z ≤ y := by rw [segment_order]; dsimp [z]; omega
      have he := h.eq_or_eq hxz hzy
      simp only [segment_eq, z] at he
      omega
  · intro h
    refine covBy_of_eq_or_eq ?_ ?_
    · rw [lt_iff_le_not_ge, segment_order, segment_order]
      omega
    · intro z
      rw [segment_order, segment_order, segment_eq, segment_eq]
      omega

theorem hull_base (n : ℕ) : Base (Set.range (endpoint (n := n))) := by
  refine ⟨⟨none, rfl⟩, ?_⟩
  intro v hv
  induction v using WithBot.recBotCoe with
  | bot => exact False.elim (hv ⟨none, rfl⟩)
  | coe x =>
    have hne : x.lo ≠ x.hi := by
      intro h
      apply hv
      refine ⟨some ⟨x.hi, x.bound⟩, ?_⟩
      simp [endpoint, segment_eq, h]
    have hl := x.valid
    have hr := x.bound
    let y : Segment n := ⟨x.lo+1, x.hi, by omega, hr⟩
    let z : Segment n := ⟨x.lo, x.hi-1, by omega, by omega⟩
    refine ⟨↑y, ↑z, ?_, ?_, ?_⟩
    · exact WithBot.coe_covBy_coe.mpr (segment_cover.mpr (.inl ⟨rfl, rfl⟩))
    · exact WithBot.coe_covBy_coe.mpr (segment_cover.mpr (.inr ⟨rfl, by dsimp [z]; omega⟩))
    · intro he
      have hl := segment_eq.mp (WithBot.coe_injective he)
      dsimp [y, z] at hl
      omega

theorem hull_root_parent {x : Segment n} :
    (⊥ : Hull n) ⋖ (x : Hull n) ↔ x.lo = 0 ∧ x.hi + 1 = n := by
  rw [WithBot.bot_covBy_coe]
  constructor
  · intro h
    have hx := x.bound
    let z : Segment n := ⟨0, n-1, Nat.zero_le _, by omega⟩
    have hz : z ≤ x := by rw [segment_order]; dsimp [z]; omega
    have he := segment_order.mp (h hz)
    dsimp [z] at he
    omega
  · rintro ⟨hl, hr⟩ y _
    have hy := y.bound
    rw [segment_order]
    omega

theorem hull_parent {x : Segment n} {y : Hull n} :
    y ⋖ (x : Hull n) ↔
    (y = ⊥ ∧ x.lo = 0 ∧ x.hi + 1 = n) ∨
    (∃ z : Segment n, y = ↑z ∧ z.lo + 1 = x.lo ∧ z.hi = x.hi) ∨
    (∃ z : Segment n, y = ↑z ∧ z.lo = x.lo ∧ z.hi = x.hi + 1) := by
  induction y using WithBot.recBotCoe with
  | bot => rw [hull_root_parent]; simp
  | coe y => simp [WithBot.coe_covBy_coe, segment_cover]

theorem hull_tom (n : ℕ) : TomOrigins (unitWeight (n := n)) ∧
    PositiveGap (unitWeight (n := n)) 1 := by
  refine ⟨⟨by simp [unitWeight], ?_, ?_⟩, ?_⟩
  · intro v
    unfold unitWeight
    split <;> simp
  · intro v hv
    induction v using WithBot.recBotCoe with
    | bot => exact False.elim (hv rfl)
    | coe x =>
      have hpos : 0 < unitWeight (x : Hull n) := by simp [unitWeight]
      have hv := x.valid
      have hb := x.bound
      by_cases hl : x.lo = 0
      · by_cases hr : x.hi + 1 = n
        · left
          refine ⟨hpos, ⊥, hull_root_parent.mpr ⟨hl, hr⟩, ?_⟩
          intro y hy
          rcases hull_parent.mp hy with h | ⟨z, _, h⟩ | ⟨z, _, h⟩
          · exact h.1
          · omega
          · have := z.bound
            omega
        · let q : Segment n := ⟨x.lo, x.hi + 1, by omega, by omega⟩
          left
          refine ⟨hpos, ↑q, hull_parent.mpr (.inr (.inr ⟨q, rfl, rfl, rfl⟩)), ?_⟩
          intro y hy
          rcases hull_parent.mp hy with h | ⟨z, _, h⟩ | ⟨z, rfl, h⟩
          · omega
          · omega
          · exact congrArg WithBot.some (segment_eq.mpr h)
      · let p : Segment n := ⟨x.lo-1, x.hi, by omega, hb⟩
        have hp : (p : Hull n) ⋖ ↑x :=
          hull_parent.mpr (.inr (.inl ⟨p, rfl, by dsimp [p]; omega, rfl⟩))
        by_cases hr : x.hi + 1 = n
        · left
          refine ⟨hpos, ↑p, hp, ?_⟩
          intro y hy
          rcases hull_parent.mp hy with h | ⟨z, rfl, h⟩ | ⟨z, _, h⟩
          · omega
          · apply congrArg WithBot.some
            rw [segment_eq]
            dsimp [p]
            omega
          · have := z.bound
            omega
        · let q : Segment n := ⟨x.lo, x.hi+1, by omega, by omega⟩
          have hq : (q : Hull n) ⋖ ↑x :=
            hull_parent.mpr (.inr (.inr ⟨q, rfl, rfl, rfl⟩))
          right
          refine ⟨↑p, ↑q, ⟨?_, hp, hq, ?_⟩, by simp [unitWeight], by simp [unitWeight]⟩
          · intro he
            have hz := segment_eq.mp (WithBot.coe_injective he)
            dsimp [p, q] at hz
            omega
          · intro y hy
            rcases hull_parent.mp hy with h | ⟨z, rfl, h⟩ | ⟨z, rfl, h⟩
            · omega
            · left
              apply congrArg WithBot.some
              rw [segment_eq]
              dsimp [p]
              omega
            · exact .inr (congrArg WithBot.some (segment_eq.mpr h))
  · intro v
    unfold unitWeight
    split <;> simp

theorem sharp_size (n : ℕ) :
    BreadthTwo (V := Hull n) ∧ Base (Set.range (endpoint (n := n))) ∧
    TomOrigins (unitWeight (n := n)) ∧ PositiveGap (unitWeight (n := n)) 1 ∧
    Fintype.card (Set.range (endpoint (n := n))) = n + 1 ∧
    Fintype.card (Hull n) = (n + 1).choose 2 + 1 :=
  ⟨hull_breadth n, hull_base n, (hull_tom n).1, (hull_tom n).2,
    (hull_size n).2, (hull_size n).1⟩

theorem linear_bound_counterexample :
    BreadthTwo (V := Hull 6) ∧ Base (Set.range (endpoint (n := 6))) ∧
    TomOrigins (unitWeight (n := 6)) ∧
    3 * Fintype.card (Set.range (endpoint (n := 6))) - 2 < Fintype.card (Hull 6) := by
  obtain ⟨hb, hx, ht, _, h₁, h₂⟩ := sharp_size 6
  refine ⟨hb, hx, ht, ?_⟩
  rw [h₁, h₂]
  decide

end

end TomCompletion
