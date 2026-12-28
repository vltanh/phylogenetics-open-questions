module

public import SpectralRecovery.Support

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery
noncomputable section
open scoped Classical

open Kernel

theorem inheritance_choice {γ β q p : ℝ} (hp : 0 < p) (hq : q < 1)
    (hb : (γ ≤ 1/2 ↔ β ≤ 1/2))
    (he : -(2 * p * crossMass γ q) = -(2 * p * crossMass β q)) : γ = β := by
  have hm := mul_left_cancel₀ (show (2:ℝ) * p ≠ 0 by positivity) (neg_inj.mp he)
  have hh : (1-q) * ((γ-β)*(1-γ-β)) = 0 := by
    unfold crossMass at hm
    linear_combination hm
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_pos.mpr hq).ne') with h | h
  · exact sub_eq_zero.mp h
  by_cases hn : γ ≤ 1/2
  · linarith [hb.mp hn]
  have : ¬ β ≤ 1/2 := mt hb.mpr hn
  linarith

namespace Dated

variable {E F : Type*} [Fintype E] [Fintype F] (G H : Dated E)

theorem known_split {q : ℝ} (hq : q < 1) (hg : G.Fixed q) (hh : H.Fixed q)
    (he : spectrum G.records = spectrum H.records)
    (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth) (hb : t ∈ ages H.birth)
    (hpre : G.pre t ht = H.pre t ht)
    (c l r : E) (γ β ρ σ : ℝ)
    (hs : G.event t = Event.split c l r γ ρ)
    (hs' : H.event t = Event.split c l r β σ)
    (hdir : γ ≤ 1/2 ↔ β ≤ 1/2) : G.event t = H.event t := by
  have hρ := hg t ha ht c l r γ ρ hs
  have hσ := hh t hb ht c l r β σ hs'
  subst ρ σ
  have hm := jump_mass_determined _ _ he t
  rw [G.split_jump t ht ha _ _ _ _ _ hs, H.split_jump t ht hb _ _ _ _ _ hs',
    ← hpre] at hm
  have hp := (G.pair_factors t ht ha _ _ _ _ _ hs).2.2
  rw [hs,hs',inheritance_choice hp hq hdir hm]

theorem known_event {q : ℝ} (hq : q < 1) (hg : G.Fixed q) (hh : H.Fixed q)
    (he : spectrum G.records = spectrum H.records)
    (t : ℝ) (ht : 0 < t) (ha : t ∈ ages G.birth) (hb : t ∈ ages H.birth)
    (hpre : G.pre t ht = H.pre t ht) (h₁ : G.birth = H.birth) (h₂ : G.death = H.death)
    (hdir : (G.event t).direction = (H.event t).direction) :
    G.event t = H.event t := by
  have hi : (G.event t).inputs = (H.event t).inputs := by
    rw [G.inputs t ha ht,H.inputs t hb ht,h₂]
  have ho : (G.event t).outputs = (H.event t).outputs := by
    rw [G.outputs t ha ht,H.outputs t hb ht,h₁]
  cases hs : G.event t <;> cases hs' : H.event t <;>
    rw [hs, hs'] at hi ho hdir
  · simp only [Event.direction,Option.some.injEq,Prod.mk.injEq,decide_eq_decide] at hdir
    obtain ⟨rfl,rfl,rfl,hdir⟩ := hdir
    rw [←hs,←hs']
    exact G.known_split H hq hg hh he t ht ha hb hpre _ _ _ _ _ _ _ hs hs' hdir
  · contradiction
  · contradiction
  simp only [Event.inputs] at hi
  simp only [Event.outputs, Finset.singleton_inj] at ho
  rw [hi,ho]

theorem same_prev (h : G.birth = H.birth) (t : ℝ) (ht : 0 < t) :
    G.prev t ht = H.prev t ht := by
  have ha : ages G.birth = ages H.birth := by rw [h]
  apply le_antisymm
  · exact H.prev_le t ht _ (ha ▸ (G.past_prev t ht).1) (G.past_prev t ht).2
  exact G.prev_le t ht _ (ha.symm ▸ (H.past_prev t ht).1) (H.past_prev t ht).2

/-- `thm:fiber` With a fixed noncommon pair correlation, the remaining choices after observing the signed spectrum are discrete. -/
theorem same_records {q : ℝ} (hq : q < 1) (hg : G.Fixed q) (hh : H.Fixed q)
    (he : spectrum G.records = spectrum H.records)
    (h₀ : G.leaf = H.leaf) (h₁ : G.birth = H.birth)
    (h₂ : G.death = H.death) (h₃ : G.rate = H.rate)
    (hdir : ∀ t ∈ ages G.birth, (G.event t).direction = (H.event t).direction) :
    G.records = H.records := by
  have hpost : ∀ t, 0 ≤ t → G.post t = H.post t := by
    apply G.chronological_induction
    · rw [G.seed,H.seed,h₀]
    intro u hu ih
    have hp : G.pre u hu = H.pre u hu := by
      rw [pre,pre,ih,h₃,G.same_prev H h₁]
    by_cases ha : u ∈ ages G.birth
    · have hb : u ∈ ages H.birth := h₁ ▸ ha
      rw [G.event_post u hu ha,H.event_post u hu hb,hp,
        G.known_event H hq hg hh he u hu ha hb hp h₁ h₂ (hdir u ha)]
    have hb : u ∉ ages H.birth := h₁ ▸ ha
    rw [G.advance u hu,H.advance u hu,hp,step,step,ite_eq_right ha,ite_eq_right hb]
  funext i
  dsimp only [records, History.edgeFromBirth]
  rw [hpost _ (G.start i),h₁,h₂,h₃]

end Dated

namespace Dated
variable {E F : Type*} [Fintype E] [Fintype F]

theorem exists_choices (G : Dated E) (A R : Finset ℝ)
    (hA : ages G.birth ⊆ A) (hR : profileRates G.records ⊆ R) :
    ∃ c : Choices E A R, G.Described c := by
  have hd (i : E) : ∃ d : Option ↥A, G.death i = d.map Subtype.val := by
    cases h : G.death i with
    | none => exact ⟨none,rfl⟩
    | some d => exact ⟨some ⟨d,hA (G.attached i d h)⟩,rfl⟩
  choose d hd' using hd
  exact ⟨⟨G.leaf,fun i => ⟨G.birth i,hA (G.birth_age i)⟩,d,
    fun i => ⟨G.rate i,hR (rate_mem_profileRates G.records i)⟩,
    fun u => (G.event u).direction⟩,rfl,rfl,funext hd',rfl,fun _ => rfl⟩

/-- `thm:fiber` A known fixed correlation below one leaves finitely many candidate edge records. -/
theorem finite_fiber (G : Dated F) (E : Type*) [Fintype E]
    (q : ℝ) (hq : q < 1) (hr : G.Reduced) (hf : G.Fixed q) :
    (G.Alternatives q E).Finite ∧
      ((G.Alternatives q E).Nonempty → Fintype.card F = Fintype.card E) := by
  have ages_eq (H : Dated E) (hr' : H.Reduced) (hf' : H.Fixed q)
      (he : spectrum G.records = spectrum H.records) :=
    G.same_size H (G.fixed_mixing hq hf) (H.fixed_mixing hq hf') hr hr' he
  constructor
  · let family := fun c : Choices E (ages G.birth) (profileRates G.records) =>
      {x | ∃ H : Dated E, H.Reduced ∧ H.Fixed q ∧ spectrum G.records = spectrum H.records ∧
        H.Described c ∧ x = H.records}
    have hsmall (c : Choices E (ages G.birth) (profileRates G.records)) :
        (family c).Subsingleton := by
      rintro _ ⟨H,hH,hqH,heH,hdH,rfl⟩ _ ⟨K,_,hqK,heK,hdK,rfl⟩
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hdH
      obtain ⟨g₁,g₂,g₃,g₄,g₅⟩ := hdK
      apply H.same_records K hq hqH hqK (heH.symm.trans heK)
        (h₁.trans g₁.symm) (h₂.trans g₂.symm) (h₃.trans g₃.symm) (h₄.trans g₄.symm)
      intro t ha
      let u : ↥(ages G.birth) := ⟨t, (ages_eq H hH hqH heH).1.symm ▸ ha⟩
      exact (h₅ u).trans (g₅ u).symm
    apply (Set.finite_iUnion (f := family) (fun c => (hsmall c).finite)).subset
    rintro _ ⟨H,hH,hqH,heH,rfl⟩
    obtain ⟨c,hc⟩ := H.exists_choices (ages G.birth) (profileRates G.records)
      (ages_eq H hH hqH heH).1.ge
      (same_rates _ _ G.record_valid H.record_valid heH).ge
    exact Set.mem_iUnion.mpr ⟨c,H,hH,hqH,heH,hc,rfl⟩
  rintro ⟨_,H,hH,hqH,heH,_⟩
  exact (ages_eq H hH hqH heH).2

end Dated

end
end SpectralRecovery
