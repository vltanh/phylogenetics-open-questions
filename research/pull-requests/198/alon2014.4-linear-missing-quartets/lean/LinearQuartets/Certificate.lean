module
public import LinearQuartets.Defs

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false


theorem contextMatches_update {k : ℕ} (q : Fin k → Fin 3)
    (p : Fin k → Option (Fin 3)) (i : Fin k) (v : Fin 3)
    (hp : contextMatches q p) (hv : q i = v) :
    contextMatches q (Function.update p i (some v)) := by
  intro j w hw
  by_cases hji : j = i
  · subst j
    have hwv : v = w := by simpa only [Function.update_same, Option.some.injEq] using hw
    exact hv.trans hwv
  · exact hp j w (by simpa only [Function.update_noteq hji] using hw)

/-- Soundness of the finite case certificates. It is independent of all
quartet-specific enumerations. -/
theorem certificate_sound {k m : ℕ} (R : Fin m → Fin k → Fin 3)
    (D : Finset (Fin k)) (C : Finset (Finset (Fin k)))
    (q : Fin k → Fin 3) (hlocal : LocalFits R C q)
    (cert : Certificate k m) (p : Fin k → Option (Fin 3))
    (hp : contextMatches q p) (hc : checkCertificate R D C p cert = true) :
    Fits R D q := by
  induction cert generalizing p with
  | leaf r =>
      have h : ∀ i ∈ D, p i = some (R r i) := by
        simpa only [checkCertificate, decide_eq_true_eq] using hc
      exact ⟨r, fun i hi => (hp i _ (h i hi)).symm⟩
  | bad S =>
      have h : S ∈ C ∧ ¬ compatibleContext R S p := by
        simpa only [checkCertificate, decide_eq_true_eq] using hc
      obtain ⟨r,hr⟩ := hlocal S h.1
      exfalso
      apply h.2
      refine ⟨r, fun i hi => ?_⟩
      cases he : p i with
      | none => exact Or.inl he
      | some v =>
          have hv : v = R r i := (hp i v he).symm.trans (hr i hi).symm
          exact Or.inr (by simpa only [hv] using he)
  | split i z o t ihz iho iht =>
      have h : checkCertificate R D C (Function.update p i (some 0)) z = true ∧
          checkCertificate R D C (Function.update p i (some 1)) o = true ∧
          checkCertificate R D C (Function.update p i (some 2)) t = true := by
        simpa only [checkCertificate, Bool.and_eq_true, and_assoc] using hc
      have hv : q i = 0 ∨ q i = 1 ∨ q i = 2 := by omega
      rcases hv with hv | hv | hv
      · exact ihz _ (contextMatches_update q p i 0 hp hv) h.1
      · exact iho _ (contextMatches_update q p i 1 hp hv) h.2.1
      · exact iht _ (contextMatches_update q p i 2 hp hv) h.2.2

end LinearQuartets
