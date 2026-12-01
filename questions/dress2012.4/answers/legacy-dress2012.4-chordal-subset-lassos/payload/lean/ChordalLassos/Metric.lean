import ChordalLassos.Shelling

namespace ChordalLassos

universe u v
variable {X : Type u} {I : Type v} [DecidableEq X]

/-- A strict displayed quartet and the other five distances force the sixth
in every four-point metric, even before its topology is known. -/
theorem quartet_value_forced {d e : X → X → ℝ} {a b c w : X}
    (he : SymmetricDistance e) (hf : FourPoint e)
    (hstrict : d a b + d c w < d a w + d b c)
    (hequal : d a c + d b w = d a w + d b c)
    (hab : e a b = d a b) (hcw : e c w = d c w)
    (haw : e a w = d a w) (hbc : e b c = d b c)
    (hbw : e b w = d b w) : e a c = d a c := by
  have upper : e a c + d b w ≤ max (d a b + d c w) (d a w + d b c) := by
    simpa only [he c b, hab, hcw, haw, hbc, hbw] using hf a c b w
  have lower : d a w + d b c ≤ max (d a b + d c w) (e a c + d b w) := by
    simpa only [he w c, he w b, hab, hcw, haw, hbc, hbw] using hf a w b c
  rw [max_eq_right (le_of_lt hstrict)] at upper
  have lower' : d a w + d b c ≤ e a c + d b w := by
    rcases le_max_iff.mp lower with h | h
    · linarith
    · exact h
  linarith

theorem derivable_agreement {Q : X → X → X → X → Prop} {E : X → X → Prop}
    {d e : X → X → ℝ} (hd : SymmetricDistance d) (he : SymmetricDistance e)
    (hf : FourPoint e) (hq : StrictQuartets Q d)
    (hobs : ∀ a b, E a b → e a b = d a b) {a b : X}
    (h : Derivable Q E a b) : e a b = d a b := by
  induction h with
  | observed h => exact hobs _ _ h
  | @flip a b _ ih =>
      calc
        e b a = e a b := he b a
        _ = d a b := ih
        _ = d b a := (hd b a).symm
  | @quartet a b c w hq' _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
      obtain ⟨hstrict, hequal⟩ := hq a b c w hq'
      exact quartet_value_forced he hf hstrict hequal ih1 ih2 ih3 ih4 ih5

theorem complete_closure_unique {Q : X → X → X → X → Prop}
    {E : X → X → Prop} {S : Finset X} (hc : CompleteClosure Q E S)
    {d e : X → X → ℝ} (hd : SymmetricDistance d) (he : SymmetricDistance e)
    (hf : FourPoint e) (hq : StrictQuartets Q d)
    (hobs : ∀ a b, E a b → e a b = d a b) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → e a b = d a b := by
  intro a ha b hb hab
  exact derivable_agreement hd he hf hq hobs (hc a ha b hb hab)

/-- The complete formal constructive metric conclusion.  Interpreting the
branch system and four-point distances as graph trees is explicit external input. -/
theorem tight_distance_certificate (B : BinaryBranchSystem X I) (G : CordGraph X)
    (S : Finset X) (hsize : 3 ≤ S.card) (hch : ChordalOn G S)
    (hc : Covers B G S) :
    ∃ H : Finset (X × X), EdgesOn H S ∧ EdgesIn H G ∧ NoReverse H ∧
      H.card = 2 * S.card - 3 ∧
      ∀ d e : X → X → ℝ, SymmetricDistance d → SymmetricDistance e →
        FourPoint e → StrictQuartets (Quartet B) d →
        (∀ a b, CordRel H a b → e a b = d a b) →
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → e a b = d a b := by
  obtain ⟨H, hOn, hIn, hNo, hcard, hClosure⟩ := tight_shelling B G S hsize hch hc
  refine ⟨H, hOn, hIn, hNo, hcard, ?_⟩
  intro d e hd he hf hq hobs
  exact complete_closure_unique hClosure hd he hf hq hobs

/-- Algebraic certificate behind the quartet-family sharpness construction.
When neighboring macro-leaves have opposite signs, adding the signed amount
to their attachment lengths leaves every cross-cluster distance unchanged. -/
theorem opposite_attachment_invariance (a b middle t sa sb : ℝ)
    (hopposite : sa + sb = 0) :
    (a + t * sa) + middle + (b + t * sb) = a + middle + b := by
  calc
    (a + t * sa) + middle + (b + t * sb) = a + middle + b + t * (sa + sb) := by ring
    _ = a + middle + b := by rw [hopposite]; ring

end ChordalLassos
