module

public import CompatibleOrderings.Defs
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace CompatibleOrderings

theorem zero_mem_leftRanks (a b : ℕ) (c : Bool) (s : Slots a b) :
    (⟨0, by omega⟩ : Fin (a + b + 2)) ∈ leftRanks a b c s ↔ c = true := by
  have hn : (⟨0, by omega⟩ : Fin (a + b + 2)) ∉ s.val.map (tailEmbedding a b) := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    have hv := congrArg Fin.val hi
    simp [tailEmbedding] at hv
  rw [leftRanks, Finset.mem_insert]
  simp only [hn, or_false, Fin.ext_iff]
  change (0 = if c then 0 else 1) ↔ c = true
  cases c <;> decide

theorem tail_mem_leftRanks (a b : ℕ) (c : Bool) (s : Slots a b)
    (i : Fin (a + b)) :
    tailEmbedding a b i ∈ leftRanks a b c s ↔ i ∈ s.val := by
  have hn : tailEmbedding a b i ≠ firstRank a b c := by
    intro hi
    have hv := congrArg Fin.val hi
    change i.val + 2 = (if c then 0 else 1) at hv
    cases c <;> simp at hv
  simp [leftRanks, hn]

theorem leftRanks_injective (a b : ℕ) :
    Function.Injective (fun z : Bool × Slots a b => leftRanks a b z.1 z.2) := by
  rintro ⟨c, s⟩ ⟨d, t⟩ h
  have hc : c = d := by
    have hz := congrArg (fun U => (⟨0, by omega⟩ : Fin (a + b + 2)) ∈ U) h
    have hz' : (c = true) = (d = true) := by
      simpa only [zero_mem_leftRanks] using hz
    cases c <;> cases d <;> simp_all
  have hs : s = t := by
    apply Subtype.ext
    ext i
    have hi := congrArg (fun U => tailEmbedding a b i ∈ U) h
    exact Iff.of_eq (by simpa only [tail_mem_leftRanks] using hi)
  exact Prod.ext hc hs

theorem range_labeling_left (l r : Tree) (c : Bool)
    (s : Slots l.internal r.internal) (x : Code l) (y : Code r) :
    Set.range (fun u : Tip l =>
      (labeling (.fork l r) ⟨c, s, x, y⟩ (.inl u) : Fin (l.internal + r.internal + 2))) =
      (leftRanks l.internal r.internal c s : Set (Fin (l.internal + r.internal + 2))) := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact Finset.orderEmbOfFin_mem _ (leftRanks_card l.internal r.internal c s) _
  · intro hz
    obtain ⟨i, hi⟩ := ((leftRanks l.internal r.internal c s).orderIsoOfFin
      (leftRanks_card l.internal r.internal c s)).surjective ⟨z, hz⟩
    obtain ⟨u, hu⟩ := (labeling l x).surjective i
    refine ⟨u, ?_⟩
    change (leftRanks l.internal r.internal c s).orderEmbOfFin
      (leftRanks_card l.internal r.internal c s) (labeling l x u) = z
    rw [hu]
    exact congrArg Subtype.val hi

/-- Distinct birth codes give distinct leaf permutations. In particular the
count is not inflated by multiple histories producing the same ordering. -/
theorem labeling_injective (t : Tree) : Function.Injective (labeling t) := by
  induction t with
  | tip =>
    intro x y _
    change Unit at x y
    exact Subsingleton.elim x y
  | fork l r ihl ihr =>
    rintro ⟨c, s, x, y⟩ ⟨d, u, z, w⟩ h
    have hrange : leftRanks l.internal r.internal c s =
        leftRanks l.internal r.internal d u := by
      apply Finset.coe_injective
      rw [← range_labeling_left l r c s x y, ← range_labeling_left l r d u z w]
      exact congrArg (fun p => Set.range (fun a : Tip l => p (Sum.inl a))) h
    have hparams : (c, s) = (d, u) := leftRanks_injective l.internal r.internal hrange
    have hc := congrArg Prod.fst hparams
    have hs := congrArg Prod.snd hparams
    dsimp at hc hs
    subst d
    subst u
    have hx : x = z := by
      apply ihl
      apply Equiv.ext
      intro a
      have ha := congrArg (fun p => p (Sum.inl a)) h
      change allocation l.internal r.internal c s (.inl (labeling l x a)) =
        allocation l.internal r.internal c s (.inl (labeling l z a)) at ha
      exact Sum.inl.inj ((allocation l.internal r.internal c s).injective ha)
    have hy : y = w := by
      apply ihr
      apply Equiv.ext
      intro a
      have ha := congrArg (fun p => p (Sum.inr a)) h
      change allocation l.internal r.internal c s (.inr (labeling r y a)) =
        allocation l.internal r.internal c s (.inr (labeling r w a)) at ha
      exact Sum.inr.inj ((allocation l.internal r.internal c s).injective ha)
    subst z
    subst w
    rfl

theorem compatible_iff_unique_code (t : Tree) (p : Tip t ≃ Fin (t.internal + 1)) :
    Compatible t p ↔ ∃! c : Code t, labeling t c = p := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc, fun d hd => labeling_injective t (hd.trans hc.symm)⟩
  · rintro ⟨c, hc, _⟩
    exact ⟨c, hc⟩

def codeEquiv (t : Tree) :
    Code t ≃ {p : Tip t ≃ Fin (t.internal + 1) // Compatible t p} :=
  Equiv.ofBijective (fun c => ⟨labeling t c, c, rfl⟩) (by
    constructor
    · intro c d h
      exact labeling_injective t (congrArg Subtype.val h)
    · rintro ⟨p, c, hc⟩
      exact ⟨c, Subtype.ext hc⟩)

theorem count_eq_card_code (t : Tree) : count t = Fintype.card (Code t) := by
  classical
  exact (Fintype.card_congr (codeEquiv t)).symm

theorem slots_card (a b : ℕ) : Fintype.card (Slots a b) = (a + b).choose a := by
  let e : Slots a b ≃ ↥((Finset.univ : Finset (Fin (a + b))).powersetCard a) :=
    Equiv.subtypeEquivRight (fun s => by simp [Finset.mem_powersetCard])
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

@[simp] theorem count_tip : count .tip = 1 := by
  rw [count_eq_card_code]
  exact Fintype.card_unit

/-- Exact shape-sensitive count, with no restriction on the number of tips. -/
theorem count_fork (l r : Tree) :
    count (.fork l r) =
      2 * (l.internal + r.internal).choose l.internal * count l * count r := by
  simp only [count_eq_card_code]
  change Fintype.card (Bool × Slots l.internal r.internal × Code l × Code r) = _
  simp only [Fintype.card_prod, Fintype.card_bool, slots_card]
  ring

theorem hooks_pos (t : Tree) : 0 < hooks t := by
  induction t with
  | tip => simp [hooks]
  | fork l r hl hr => exact Nat.mul_pos (Nat.mul_pos (by omega) hl) hr

/-- The hook-length formula, stated without division or divisibility assumptions. -/
theorem count_mul_hooks (t : Tree) :
    count t * hooks t = 2 ^ t.internal * t.internal.factorial := by
  induction t with
  | tip => simp [Tree.internal, hooks]
  | fork l r hl hr =>
    let a := l.internal
    let b := r.internal
    have hchoose : (a + b).choose a * a.factorial * b.factorial =
        (a + b).factorial := by
      simpa using (Nat.choose_mul_factorial_mul_factorial (show a ≤ a + b by omega))
    rw [count_fork]
    change (2 * (a + b).choose a * count l * count r) *
      ((a + b + 1) * hooks l * hooks r) = 2 ^ (a + b + 1) * (a + b + 1).factorial
    calc
      _ = 2 * (a + b).choose a * (a + b + 1) *
          (count l * hooks l) * (count r * hooks r) := by ring
      _ = 2 * (a + b).choose a * (a + b + 1) *
          (2 ^ a * a.factorial) * (2 ^ b * b.factorial) := by rw [hl, hr]
      _ = 2 ^ (a + b + 1) *
          ((a + b + 1) * ((a + b).choose a * a.factorial * b.factorial)) := by
            rw [pow_succ, pow_add]
            ring
      _ = _ := by rw [hchoose, Nat.factorial_succ]

/-- Exact count for every rooted binary topology. -/
theorem count_formula (t : Tree) :
    count t = (2 ^ t.internal * t.internal.factorial) / hooks t := by
  rw [← count_mul_hooks]
  exact (Nat.mul_div_cancel (count t) (hooks_pos t)).symm

theorem perfect_tips (h : ℕ) : (perfect h).internal + 1 = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [perfect, Tree.internal, pow_succ]
    omega

theorem perfect_hook_bound (h : ℕ) :
    hooks (perfect h) * ((perfect h).internal + 1) ≤ 4 ^ (perfect h).internal := by
  induction h with
  | zero => simp [perfect, hooks, Tree.internal]
  | succ h ih =>
    let m := (perfect h).internal
    let H := hooks (perfect h)
    change (m + m + 1) * H * H * (m + m + 1 + 1) ≤ 4 ^ (m + m + 1)
    change H * (m + 1) ≤ 4 ^ m at ih
    calc
      _ = ((m + m + 1) * (m + m + 2)) * (H * H) := by ring
      _ ≤ ((2 * (m + 1)) * (2 * (m + 1))) * (H * H) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ = 4 * ((H * (m + 1)) * (H * (m + 1))) := by ring
      _ ≤ 4 * (4 ^ m * 4 ^ m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ih ih)
      _ = _ := by rw [pow_succ, pow_add]; ring

/-- Quantified factorial growth for complete balanced trees: for `n = 2^h`,
`n! / 2^(n-1) ≤ count`. Together with the permutation upper bound this gives
logarithmic growth `n log n + O(n)`. -/
theorem perfect_factorial_lower_bound (h : ℕ) :
    ((perfect h).internal + 1).factorial ≤
      2 ^ (perfect h).internal * count (perfect h) := by
  let t := perfect h
  let m := t.internal
  have hbound := Nat.mul_le_mul_left (count t) (perfect_hook_bound h)
  change count t * (hooks t * (m + 1)) ≤ count t * 4 ^ m at hbound
  have hm : 2 ^ m * (m + 1).factorial ≤
      2 ^ m * (2 ^ m * count t) := by
    calc
      _ = (count t * hooks t) * (m + 1) := by
        rw [count_mul_hooks, Nat.factorial_succ]
        ring
      _ = count t * (hooks t * (m + 1)) := by ring
      _ ≤ count t * 4 ^ m := hbound
      _ = _ := by
        rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow]
        ring
  exact Nat.le_of_mul_le_mul_left hm (Nat.two_pow_pos m)

theorem count_le_factorial (t : Tree) : count t ≤ (t.internal + 1).factorial := by
  classical
  unfold count
  calc
    _ ≤ Fintype.card (Tip t ≃ Fin (t.internal + 1)) := Fintype.card_subtype_le _
    _ = (t.internal + 1).factorial := by
      let e : Tip t ≃ Fin (t.internal + 1) :=
        Fintype.equivOfCardEq (by simp)
      rw [Fintype.card_equiv e, card_tips]

theorem balanced_table :
    count (perfect 0) = 1 ∧ count (perfect 1) = 2 ∧ count (perfect 2) = 16 ∧
    count (perfect 3) = 10240 ∧ count (perfect 4) = 719742566400 := by
  simp only [count_formula]
  decide

end CompatibleOrderings
