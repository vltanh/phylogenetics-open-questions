module

public import CasterGTR.Speed

/-! # A fixed distribution of observed moments under different parameter mixtures -/

@[expose] public noncomputable section

open Filter Finset Topology Matrix Real
namespace CasterGTR.Speed

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E]

def order (i : ι) : ℕ := (Fintype.equivFin ι i).val

abbrev Outcome (ι : Type*) [Fintype ι] := Σ i : ι, Fin (order i) → Bool

def weights (w : ι → ℝ) (a : Outcome ι) := w a.1 / 2 ^ order a.1

def transform (δ : ℝ) (M : ℝ → ι → ℝ) : Matrix ι ι ℝ :=
  of fun i j => avg (order j) (fun s => M (speed δ s) i)

omit [DecidableEq ι] in
theorem compose (w : ι → ℝ) (δ : ℝ) (F : ℝ → ℝ) :
    ∑ a : Outcome ι, weights w a * F (speed δ a.2) =
      ∑ i, w i * avg (order i) (fun s => F (speed δ s)) := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  simp only [weights, avg, ← mul_sum]
  ring

omit [DecidableEq ι] in
theorem transform_limit {M : ℕ → ℝ → ι → ℝ} {δ ε : ℝ} (hd : 0 < δ)
    (he : (Fintype.card ι : ℝ) * δ < ε) (hε : ε < 1)
    {c x : ι → ℝ}
    (hM : ∀ g : ℝ, 0 < g → ∀ i, Tendsto (fun n => M n g i) atTop
      (𝓝 (c i * exp (-(g * x i))))) (i j : ι) :
    Tendsto (fun n => transform δ (M n) i j) atTop (𝓝 (limit c x δ i j)) := by
  have hlt : (order j : ℝ) * δ < ε :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Fintype.equivFin ι j).isLt) hd).trans he
  simp only [limit,transform, of_apply, order, ← laplace, avg]
  apply Tendsto.div_const
  exact tendsto_finsetSum _ fun s _ =>
    hM _ ((sub_pos.mpr hε).trans (within hd hlt s).1) i

/-- A common finite set of speeds, each in the specified interval.
All parameter choices have positive atom weights and mean speed one. Paper `lem:interpolate`. -/
theorem overlap [Nonempty ι] {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    {c x : ι → ℝ} (hc : ∀ i, c i ≠ 0) (hx : ∀ i, 0 ≤ x i) (hs : Function.Injective x)
    {M : E → ℕ → ℝ → ι → ℝ}
    (hM : ∀ e g, 0 < g → ∀ i, Tendsto (fun n => M e n g i) atTop
      (𝓝 (c i * exp (-(g * x i)))))
    (i₀ : ι) (hc₀ : c i₀ = 1) (hx₀ : x i₀ = 0) (hn : ∀ e n g, 0 < g → M e n g i₀ = 1) :
    ∃ (k : ℕ) (g : Fin k → ℝ), (∀ j, g j ∈ Set.Ioo (1-ε) (1+ε)) ∧
      ∀ᶠ n in atTop, ∃ w : E → Fin k → ℝ,
        (∀ e, (∀ j, 0 < w e j) ∧ ∑ j, w e j = 1 ∧ ∑ j, w e j * g j = 1) ∧
        ∀ e e' i, ∑ j, w e j * M e n (g j) i = ∑ j, w e' j * M e' n (g j) i := by
  let δ := ε / (Fintype.card ι + (1 : ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  have hlt : (Fintype.card ι : ℝ) * δ < ε := by
    unfold δ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  let p := fun _ : ι => (Fintype.card ι : ℝ)⁻¹
  have hp (i) : 0 < p i := by unfold p; positivity
  let f := (Fintype.equivFin (Outcome ι)).symm
  let G := fun a : Outcome ι => speed δ a.2
  have hG (a) : G a ∈ Set.Ioo (1-ε) (1+ε) :=
    within hd ((mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Fintype.equivFin ι a.1).isLt) hd).trans hlt) _
  refine ⟨_,G ∘ f,fun j => hG (f j),?_⟩
  have hA (e : E) := interpolate (nonsingular hd hc hx hs)
    (transform_limit hd hlt he' (hM e)) hp
  filter_upwards [eventually_all.mpr hA] with n hw
  choose W hW hWt using hw
  let w := fun e => weights (W e) ∘ f
  have calcRow (e : E) (i : ι) :
      ∑ j, w e j * M e n ((G ∘ f) j) i = (limit c x δ *ᵥ p) i := by
    rw [← hWt e]
    refine (Equiv.sum_comp f (fun a => weights (W e) a * M e n (G a) i)).trans ?_
    rw [show (∑ a, weights (W e) a * M e n (G a) i) = _ from compose (W e) δ (fun t => M e n t i)]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have norm (e : E) : ∑ j, w e j = 1 := by
    have ht := calcRow e i₀
    have h1 (j) : M e n (G (f j)) i₀ = 1 := hn _ _ _ ((sub_pos.mpr he').trans (hG _).1)
    simpa [h1, limit, hc₀, hx₀, mulVec, dotProduct,p,Fintype.card_ne_zero] using ht
  refine ⟨w,fun e => ⟨fun j => div_pos (hW e _) (by positivity),norm e,?_⟩,
    fun e e' i => (calcRow e i).trans (calcRow e' i).symm⟩
  refine (Equiv.sum_comp f (fun a => weights (W e) a * G a)).trans ?_
  have hsum := compose (W e) δ (fun _ => 1)
  simp only [mul_one,avg_const] at hsum
  refine (compose (W e) δ id).trans ?_
  simp only [id, centered,mul_one]
  exact hsum.symm.trans ((Equiv.sum_comp f (weights (W e))).symm.trans (norm e))

end CasterGTR.Speed
