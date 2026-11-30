module

public import UpperFacets.Defs

@[expose] public section
noncomputable section
namespace UpperFacets

/-- The six equations used in the pendant-cherry rank lift. -/
theorem four_label_flat (A B C D E F : ℝ)
    (h₁ : A / 2 + F = B / 2 + E) (h₂ : A / 2 + F = D / 2 + C)
    (h₃ : A / 2 + F = B + E / 2) (h₄ : A / 2 + F = D + C / 2)
    (h₅ : A + F / 2 = B / 2 + E) (h₆ : A + F / 2 = D + C / 2) :
    A = B ∧ A = C ∧ A = D ∧ A = E ∧ A = F := by
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> linarith

def star {α : Type} [DecidableEq α] (p : α) (g : Coeff α) : Coeff α :=
  fun i j => if i = p ∨ j = p then g i j / 2 else g i j

def NormalAt {α : Type} [DecidableEq α] (a b : α) (g : Coeff α) : Prop :=
  ∃ f : α → ℝ, ∃ t : ℝ, ∀ i j, i ≠ j →
    g i j = f i + f j + t * special a b i j

/-- Subtracting the new-leaf row potentials turns the pullback into star scaling. -/
theorem normalize_pull {α : Type} [DecidableEq α] (a b p : α)
    (A : Coeff (Option α)) (h : NormalAt a b (pull p A)) :
    NormalAt a b (star p (fun i j =>
      A (some i) (some j) - A none (some i) - A none (some j))) := by
  obtain ⟨f, t, hf⟩ := h
  refine ⟨fun i => f i - (if i = p then A none (some i) / 2 else A none (some i)),
    t, ?_⟩
  intro i j hij
  have H := hf i j hij
  by_cases hip : i = p
  · subst i
    have hjp : j ≠ p := Ne.symm hij
    simp [pull, star, hjp] at H ⊢
    linarith
  · by_cases hjp : j = p
    · subst j
      simp [pull, star, hip] at H ⊢
      linarith
    · simp [pull, star, hip, hjp] at H ⊢
      linarith

/-- Three ordinary pivots flatten all coefficients on a four-label restriction. -/
theorem local_flat {α : Type} [DecidableEq α] (a b p q r s : α) (g : Coeff α)
    (hp : p ≠ a ∧ p ≠ b) (hq : q ≠ a ∧ q ≠ b) (hr : r ≠ a ∧ r ≠ b)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (Hp : NormalAt a b (star p g)) (Hq : NormalAt a b (star q g))
    (Hr : NormalAt a b (star r g)) :
    g p q = g p r ∧ g p q = g q r ∧ g p q = g p s ∧
      g p q = g q s ∧ g p q = g r s := by
  obtain ⟨fp, tp, Hp⟩ := Hp
  obtain ⟨fq, tq, Hq⟩ := Hq
  obtain ⟨fr, tr, Hr⟩ := Hr
  have Ppq := Hp p q hpq
  have Ppr := Hp p r hpr
  have Pps := Hp p s hps
  have Pqr := Hp q r hqr
  have Pqs := Hp q s hqs
  have Prs := Hp r s hrs
  have Qpq := Hq p q hpq
  have Qpr := Hq p r hpr
  have Qps := Hq p s hps
  have Qqr := Hq q r hqr
  have Qqs := Hq q s hqs
  have Qrs := Hq r s hrs
  have Rpq := Hr p q hpq
  have Rpr := Hr p r hpr
  have Rps := Hr p s hps
  have Rqr := Hr q r hqr
  have Rqs := Hr q s hqs
  have Rrs := Hr r s hrs
  simp [star, special, hp.1, hp.2, hq.1, hq.2, hr.1, hr.2,
    hpq, hpr, hps, hqr, hqs, hrs, Ne.symm hpq, Ne.symm hpr,
    Ne.symm hps, Ne.symm hqr, Ne.symm hqs, Ne.symm hrs] at
    Ppq Ppr Pps Pqr Pqs Prs Qpq Qpr Qps Qqr Qqs Qrs Rpq Rpr Rps Rqr Rqs Rrs
  apply four_label_flat (g p q) (g p r) (g q r) (g p s) (g q s) (g r s) <;>
    linarith

/-- An injective five-label anchor supplies an ordinary label outside any two choices. -/
theorem third_ordinary {α : Type} (e : Fin 5 → α) (he : Function.Injective e)
    (p q : α) : ∃ r, (r ≠ e 0 ∧ r ≠ e 1) ∧ r ≠ p ∧ r ≠ q := by
  have H (i j : Fin 5) (hij : i ≠ j) : e i ≠ e j := fun h => hij (he h)
  have h20 := H 2 0 (by decide)
  have h21 := H 2 1 (by decide)
  have h30 := H 3 0 (by decide)
  have h31 := H 3 1 (by decide)
  have h40 := H 4 0 (by decide)
  have h41 := H 4 1 (by decide)
  have h23 := H 2 3 (by decide)
  have h24 := H 2 4 (by decide)
  have h34 := H 3 4 (by decide)
  by_cases h2 : e 2 = p ∨ e 2 = q
  · by_cases h3 : e 3 = p ∨ e 3 = q
    · refine ⟨e 4, ⟨h40, h41⟩, ?_, ?_⟩ <;> aesop
    · exact ⟨e 3, ⟨h30, h31⟩, by aesop, by aesop⟩
  · exact ⟨e 2, ⟨h20, h21⟩, by aesop, by aesop⟩

/-- Global form of the four-label calculation.  The only exceptional old edge is 01. -/
theorem flat_off_special {α : Type} [DecidableEq α]
    (e : Fin 5 → α) (he : Function.Injective e) (g : Coeff α)
    (hs : Symmetric g)
    (H : ∀ p, (p ≠ e 0 ∧ p ≠ e 1) → NormalAt (e 0) (e 1) (star p g)) :
    ∀ i j, i ≠ j → special (e 0) (e 1) i j = 0 → g i j = g (e 2) (e 0) := by
  have ha (i j : Fin 5) (hij : i ≠ j) : e i ≠ e j := fun h => hij (he h)
  have h₂ : e 2 ≠ e 0 ∧ e 2 ≠ e 1 := ⟨ha 2 0 (by decide), ha 2 1 (by decide)⟩
  have to_zero (p : α) (hp : p ≠ e 0 ∧ p ≠ e 1) :
      g p (e 0) = g (e 2) (e 0) := by
    by_cases hp2 : p = e 2
    · simpa [hp2]
    obtain ⟨q, hq, hqp, hq2⟩ := third_ordinary e he p (e 2)
    obtain ⟨_, _, h₁, h₂', _⟩ := local_flat (e 0) (e 1) p (e 2) q (e 0) g
      hp h₂ hq hp2 (Ne.symm hqp) hp.1 (Ne.symm hq2) h₂.1 hq.1
      (H p hp) (H (e 2) h₂) (H q hq)
    exact h₁.symm.trans h₂'
  have ordinary_pair (p q : α) (hp : p ≠ e 0 ∧ p ≠ e 1)
      (hq : q ≠ e 0 ∧ q ≠ e 1) (hpq : p ≠ q) :
      g p q = g (e 2) (e 0) := by
    obtain ⟨r, hr, hrp, hrq⟩ := third_ordinary e he p q
    obtain ⟨_, _, hp0, _, _⟩ := local_flat (e 0) (e 1) p q r (e 0) g
      hp hq hr hpq (Ne.symm hrp) hp.1 (Ne.symm hrq) hq.1 hr.1
      (H p hp) (H q hq) (H r hr)
    exact hp0.trans (to_zero p hp)
  have to_one (p : α) (hp : p ≠ e 0 ∧ p ≠ e 1) :
      g p (e 1) = g (e 2) (e 0) := by
    obtain ⟨q, hq, hqp, _⟩ := third_ordinary e he p p
    obtain ⟨r, hr, hrp, hrq⟩ := third_ordinary e he p q
    obtain ⟨_, _, hp1, _, _⟩ := local_flat (e 0) (e 1) p q r (e 1) g
      hp hq hr (Ne.symm hqp) (Ne.symm hrp) hp.2 (Ne.symm hrq) hq.2 hr.2
      (H p hp) (H q hq) (H r hr)
    exact hp1.symm.trans (ordinary_pair p q hp hq (Ne.symm hqp))
  intro i j hij hz
  by_cases hi0 : i = e 0
  · subst i
    have hj0 : j ≠ e 0 := Ne.symm hij
    have hj1 : j ≠ e 1 := by intro h; simp [h, special] at hz
    rw [hs]
    exact to_zero j ⟨hj0, hj1⟩
  by_cases hi1 : i = e 1
  · subst i
    have hj1 : j ≠ e 1 := Ne.symm hij
    have hj0 : j ≠ e 0 := by intro h; simp [h, special] at hz
    rw [hs]
    exact to_one j ⟨hj0, hj1⟩
  by_cases hj0 : j = e 0
  · subst j; exact to_zero i ⟨hi0, hi1⟩
  by_cases hj1 : j = e 1
  · subst j; exact to_one i ⟨hi0, hi1⟩
  exact ordinary_pair i j ⟨hi0, hi1⟩ ⟨hj0, hj1⟩ hij

/-- The full pendant-cherry affine-normal lift; no dimension or rank assumption
about the expanded point family occurs here. -/
theorem normal_lift {α : Type} [DecidableEq α]
    (e : Fin 5 → α) (he : Function.Injective e) (A : Coeff (Option α))
    (hs : Symmetric A)
    (H : ∀ p, (p ≠ e 0 ∧ p ≠ e 1) → NormalAt (e 0) (e 1) (pull p A)) :
    NormalAt (some (e 0)) (some (e 1)) A := by
  let g : Coeff α := fun i j =>
    A (some i) (some j) - A none (some i) - A none (some j)
  have hgs : Symmetric g := by intro i j; dsimp [g]; rw [hs (some i) (some j)]; ring
  have Hg : ∀ p, (p ≠ e 0 ∧ p ≠ e 1) → NormalAt (e 0) (e 1) (star p g) := by
    intro p hp; exact normalize_pull (e 0) (e 1) p A (H p hp)
  let c := g (e 2) (e 0)
  let t := g (e 0) (e 1) - c
  let f : Option α → ℝ := fun i => match i with
    | none => -c / 2
    | some i => A none (some i) + c / 2
  refine ⟨f, t, ?_⟩
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j => simp [f, special]; ring
  | some i =>
    cases j with
    | none => simp [f, special]; rw [hs (some i) none]; ring
    | some j =>
      have hne : i ≠ j := by intro h; exact hij (congrArg some h)
      have h01 : e 0 ≠ e 1 := fun h => (by decide : (0 : Fin 5) ≠ 1) (he h)
      by_cases hspec : (i = e 0 ∧ j = e 1) ∨ (i = e 1 ∧ j = e 0)
      · rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [special, f, t, c, g]; ring
        · simp [special, f, t, c, g]
          rw [hs (some (e 1)) (some (e 0))]
          ring
      · have hz : special (e 0) (e 1) i j = 0 := by simp [special, hspec]
        have hc := flat_off_special e he g hgs Hg i j hne hz
        simp [f, t, special, hspec]
        dsimp [g, c] at hc ⊢
        linarith

end UpperFacets
