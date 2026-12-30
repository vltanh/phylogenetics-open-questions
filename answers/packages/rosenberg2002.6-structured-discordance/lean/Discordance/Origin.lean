module

public import Discordance.JointDefs
public import Discordance.Bounds

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

variable {T : Type*} [Fintype T]

omit [Fintype T] in
lemma routes_sum (a b c : T → ℝ) (ρ γ : ℝ) (t : T) :
    ∑ r, routes a b c ρ γ r t = observedTruth ρ γ a b c t := by
  simp [Fin.sum_univ_three, routes, observedTruth, mandatory]
  ring

lemma routes_nonneg {a b c : T → ℝ} (ha : probLaw a) (hb : probLaw b) (hc : probLaw c)
    {ρ γ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hg : 0 ≤ γ ∧ γ ≤ 1) (r : Fin 3) (t : T) :
    0 ≤ routes a b c ρ γ r t := by
  have h₀ := sub_nonneg.mpr hρ.2
  have hg' := sub_nonneg.mpr hg.2
  unfold routes
  split
  · exact mul_nonneg (mul_nonneg h₀ hg') (ha.1 t)
  split
  · exact mul_nonneg (mul_nonneg h₀ hg.1) (hb.1 t)
  · exact mul_nonneg hρ.1 (hc.1 t)

lemma origin_total (x : Joint T) : ∑ r, originMass x r = ∑ y, marginal x y := by
  unfold originMass trueRow marginal jointCall
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]

lemma origin_prob {x : Joint T} (hx : ∀ r t y, 0 ≤ x r t y)
    (hs : ∑ y, marginal x y = 1) : probLaw (originMass x) :=
  ⟨fun r => sum_nonneg fun t _ => sum_nonneg fun y _ => hx r t y, (origin_total _).trans hs⟩

lemma split_rows (a b c p : T → ℝ) (hp : probLaw p) {ρ γ : ℝ} {u : T → T → ℝ}
    (hx : coupling u (observedTruth ρ γ a b c) p) :
    ∃ K : Joint T, (∀ r t, probLaw (K r t)) ∧
      jointCall (fun r t y => routes a b c ρ γ r t * K r t y) = u := by
  have h (t) := normalize_mass (u t) p (hx.1 t) hp (hx.2.1 t)
  choose k hk he using h
  refine ⟨fun _ => k, fun _ => hk, ?_⟩
  funext t y
  dsimp [jointCall]
  rw [← sum_mul, routes_sum, he]

lemma marginal_rows {x K : Joint T} {a b c : T → ℝ} {ρ γ : ℝ}
    (hk : ∀ r t, probLaw (K r t)) (hx : ∀ r t y, x r t y = routes a b c ρ γ r t * K r t y)
    (r : Fin 3) (t : T) : trueRow x r t = routes a b c ρ γ r t := by
  unfold trueRow
  simp_rw [hx]
  rw [← mul_sum, (hk r t).2, mul_one]

variable [DecidableEq T]

/-- `thm:table` The mandatory excess criterion is exact for disintegrated origin and call laws. -/
theorem sharp_joint (a b p : T → ℝ) (ha : probLaw a) (hb : probLaw b) (hp : probLaw p)
    {R γ E : ℝ} (hR : 0 ≤ R ∧ R < 1) (hγ : 0 ≤ γ ∧ γ ≤ 1) :
    (∃ x, generates a b p R E γ x) ↔ positiveExcess (mandatory R γ a b) p ≤ E := by
  rw [← sharp_bounded_exchange a b p ha hb hp hR hγ]
  constructor
  · rintro ⟨x, ρ, c, K, hρ, hc, hk, hx, hm, he⟩
    refine ⟨ρ, c, jointCall x, hρ, hc, ⟨?_, ?_, congrFun hm⟩, he⟩
    · intro t y
      refine sum_nonneg fun r _ => ?_
      rw [hx]
      exact mul_nonneg (routes_nonneg ha hb hc ⟨hρ.1, hρ.2.trans hR.2.le⟩ hγ r t)
        ((hk r t).1 y)
    · intro t
      unfold jointCall
      rw [sum_comm, ← routes_sum]
      exact sum_congr rfl (fun r _ => marginal_rows hk hx r t)
  · rintro ⟨ρ, c, u, hρ, hc, hx, he⟩
    obtain ⟨K, hk, hcall⟩ := split_rows _ _ _ _ hp hx
    refine ⟨fun r t y => routes a b c ρ γ r t * K r t y, ρ, c, K, hρ, hc, hk,
      fun _ _ _ => rfl, ?_, ?_⟩
    · funext y
      unfold marginal
      rw [hcall, hx.2.2]
    · rw [hcall]
      exact he

lemma fixed_bands {a b p : T → ℝ} {R E : ℝ} {x : Joint T}
    (hx : x ∈ band a b p p R E) : marginal x = p :=
  funext fun i => le_antisymm (hx.2.2.1 i).2 (hx.2.2.1 i).1

/-- `thm:table` Linear origin constraints characterize the full joint model at fixed exchange fraction. -/
theorem table_equivalence (a b p : T → ℝ) (ha : probLaw a) (hb : probLaw b) (hp : probLaw p)
    {R γ E : ℝ} (hR : R < 1) (hγ : 0 ≤ γ ∧ γ ≤ 1) (x : Joint T) :
    generates a b p R E γ x ↔ x ∈ band a b p p R E ∧ fixes γ x := by
  constructor
  · rintro ⟨ρ, c, K, hρ, hc, hk, hx, hm, he⟩
    have hrow := marginal_rows hk hx
    have h₀ : originMass x 0 = (1-ρ)*(1-γ) := by
      simp [originMass, hrow, routes, ← mul_sum, ha.2]
    have h₁ : originMass x 1 = (1-ρ)*γ := by
      simp [originMass, hrow, routes, ← mul_sum, hb.2]
    have h₂ : originMass x 2 = ρ := by
      simp [originMass, hrow, routes, ← mul_sum, hc.2]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, h₂.trans_le hρ.2, he⟩, ?_⟩
    · intro r t y
      rw [hx]
      exact mul_nonneg (routes_nonneg ha hb hc ⟨hρ.1, hρ.2.trans hR.le⟩ hγ r t)
        ((hk r t).1 y)
    · rw [hm]
      exact hp.2
    · simp [hm]
    · simp [hrow, routes, h₀]
    · simp [hrow, routes, h₁]
    · rw [fixes, h₁, h₂]
  · rintro ⟨hx, hfix⟩
    have hm := fixed_bands hx
    obtain ⟨hn, hs, _, h₀, h₁, h₂, he⟩ := hx
    have ho := origin_prob hn hs
    obtain ⟨c, hc, heq⟩ := normalize_mass (trueRow x 2) p
      (fun i => sum_nonneg fun j _ => hn 2 i j) hp (r := originMass x 2) rfl
    have ht : originMass x 0 + originMass x 1 + originMass x 2 = 1 :=
      (Fin.sum_univ_three _).symm.trans ho.2
    unfold fixes at hfix
    have ht' : originMass x 0 = (1-originMass x 2)*(1-γ) := by linarith
    have hrow (r : Fin 3) (t : T) : trueRow x r t = routes a b c (originMass x 2) γ r t := by
      fin_cases r
      · simp [h₀, ht', routes]
      · simp [h₁, hfix, routes]
      · simp [heq, routes]
    have hnorm (r t) := normalize_mass (x r t) p (hn r t) hp (hrow r t)
    choose K hk hx' using hnorm
    exact ⟨originMass x 2, c, K, ⟨ho.1 _, h₂⟩, hc, hk,
      fun r t y => (hx' r t y).symm, hm, he⟩

/-- `thm:table` Every free table determines its own exchange fraction among clean loci. -/
theorem table_fraction {a b lo hi : T → ℝ} {R E : ℝ} (hR : R < 1) {x : Joint T}
    (hx : x ∈ band a b lo hi R E) :
    ∃! γ, (0 ≤ γ ∧ γ ≤ 1) ∧ fixes γ x := by
  have ho := origin_prob hx.1 hx.2.1
  have hd := sub_pos.mpr (hx.2.2.2.2.2.1.trans_lt hR)
  have ht : originMass x 0 + originMass x 1 + originMass x 2 = 1 :=
    (Fin.sum_univ_three _).symm.trans ho.2
  refine ⟨originMass x 1 / (1 - originMass x 2), ⟨⟨div_nonneg (ho.1 _) hd.le,
    (div_le_iff₀ hd).mpr ?_⟩, (mul_div_cancel₀ _ hd.ne').symm⟩, ?_⟩
  · linarith [ho.1 0]
  · rintro γ ⟨_, h⟩
    rw [eq_div_iff hd.ne', mul_comm]
    exact h.symm

end Discordance.Proof
