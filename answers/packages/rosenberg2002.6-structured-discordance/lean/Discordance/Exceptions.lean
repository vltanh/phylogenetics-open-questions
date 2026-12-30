module

public import Discordance.TripletPosterior

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace Discordance.Proof

lemma hidden_reverse (c b u v s : ℝ) (hc : 0 < c) (hb : 0 ≤ b) (hs : 0 < s) :
    tripletCurve c 0 b u v s = u + 2*c*v/(3*(s+c)) := by
  unfold tripletCurve
  field_simp
  ring

lemma hidden_pole (c b u v s : ℝ) (hc : 0 < c) (hb : 0 ≤ b) (hs : 0 < s) :
    tripletCurve c (2*b) b u v s =
      tripletCurve (c+3*b) 0 0 u (c*v/(c+3*b)) s := by
  rw [hidden_reverse _ _ _ _ _ (by positivity) le_rfl hs]
  unfold tripletCurve
  field_simp
  ring

/-- `thm:criterion` The exchange rates are unique precisely off the flat and cancellation cases. -/
theorem exchange_criterion {I : Type*} [Fintype I]
    (c a b u v ρ : ℝ) (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : calibration u v ρ)
    (s : I → ℝ) (hs : ∀ i, 0 < s i) (hi : Function.Injective s)
    (hn : 5 ≤ Fintype.card I) :
    (∀ c' a' b' u' v' ρ' : ℝ, 0 < c' → 0 ≤ a' → 0 ≤ b' → calibration u' v' ρ' →
      (∀ i, tripletCurve c a b u v (s i) = tripletCurve c' a' b' u' v' (s i)) →
      a = a' ∧ b = b') ↔ 0 < v ∧ 0 < a ∧ a ≠ 2*b := by
  constructor
  · intro h
    obtain ⟨hv, hlo, hup⟩ := (calibration_range _ _ _).mp hk
    have hv' : 0 < v := by
      rcases hv.eq_or_lt with he | he
      · have hz := (h c a (b+1) u v ρ hc ha (by linarith) hk
          (fun _ => by simp [tripletCurve, ← he])).2
        linarith
      exact he
    have ha' : 0 < a := by
      rcases ha.eq_or_lt with he | he
      · have hz := (h c a (b+1) u v ρ hc ha (by linarith) hk
          (fun i => by rw [← he, hidden_reverse _ _ _ _ _ hc hb (hs i),
            hidden_reverse _ _ _ _ _ hc (by linarith) (hs i)])).2
        linarith
      exact he
    refine ⟨hv', ha', fun he => ?_⟩
    have hc' : 0 < c+3*b := by positivity
    have hk' : calibration u (c*v/(c+3*b)) ρ := by
      have he' : c*v/(c+3*b) ≤ v := (div_le_iff₀ hc').mpr (by nlinarith)
      exact (calibration_range _ _ _).mpr ⟨by positivity, hlo, by linarith⟩
    have hz := (h _ 0 0 _ _ _ hc' le_rfl le_rfl hk'
      (fun i => by rw [he, hidden_pole c b u v (s i) hc hb (hs i)])).1
    exact ha'.ne hz.symm
  · rintro ⟨hv', ha', hg⟩ c' a' b' u' v' _ hc' ha'' hb' _ h
    obtain ⟨_, haa, hbb, _, _⟩ := triplet_recovery _ _ _ _ _ _ _ _ _ _
      hc ha' hb hv'.ne' hg hc' ha'' hb' s hs hi hn h
    exact ⟨haa, hbb⟩

end Discordance.Proof
