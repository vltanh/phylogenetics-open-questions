module
public import LinearQuartets.Defs

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

theorem contextFits_iff {k m : ℕ} (R : Fin m → Fin k → Fin 3)
    (S : Finset (Fin k)) (p : Fin k → Option (Fin 3)) :
    contextFits R S p = true ↔ compatibleContext R S p := by
  simp [contextFits, compatibleContext, List.any_eq_true, List.all_eq_true, Bool.or_eq_true]
  apply exists_congr
  intro r
  constructor
  · exact fun h i hi => (h i).resolve_left (fun hn => hn hi)
  · intro h i
    by_cases hi : i ∈ S
    · exact Or.inr (h i hi)
    · exact Or.inl hi

theorem contextMatches_update {k : ℕ} (q : Fin k → Fin 3)
    (p : Fin k → Option (Fin 3)) (i : Fin k) (v : Fin 3)
    (hp : contextMatches q p) (hv : q i = v) :
    contextMatches q (Function.update p i (some v)) := by
  intro j w hw
  by_cases hji : j = i
  · subst j
    have hwv : v = w := by simpa only [Function.update_self, Option.some.injEq] using hw
    exact hv.trans hwv
  · exact hp j w (by simpa only [Function.update_of_ne hji] using hw)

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
      have h : ∀ i, i ∉ D ∨ p i = some (R r i) := by
        simpa [checkCertificate, checkCertificateUsing, List.all_eq_true] using hc
      exact ⟨r, fun i hi => (hp i _ ((h i).resolve_left (fun hn => hn hi))).symm⟩
  | bad S =>
      have h : S ∈ C ∧ contextFits R S p = false := by
        simpa [checkCertificate, checkCertificateUsing] using hc
      have noFit : ¬ compatibleContext R S p := by
        intro hfit
        have yes := (contextFits_iff R S p).2 hfit
        simp [h.2] at yes
      obtain ⟨r,hr⟩ := hlocal S h.1
      exfalso
      apply noFit
      refine ⟨r, fun i hi => ?_⟩
      cases he : p i with
      | none => exact Or.inl rfl
      | some v =>
          have hv : v = R r i := (hp i v he).symm.trans (hr i hi).symm
          exact Or.inr (by simpa only [hv] using he)
  | split i z o t ihz iho iht =>
      have h : checkCertificate R D C (Function.update p i (some 0)) z = true ∧
          checkCertificate R D C (Function.update p i (some 1)) o = true ∧
          checkCertificate R D C (Function.update p i (some 2)) t = true := by
        simpa only [checkCertificate, checkCertificateUsing, Bool.and_eq_true, and_assoc] using hc
      have hv : q i = 0 ∨ q i = 1 ∨ q i = 2 := by omega
      rcases hv with hv | hv | hv
      · exact ihz _ (contextMatches_update q p i 0 hp hv) h.1
      · exact iho _ (contextMatches_update q p i 1 hp hv) h.2.1
      · exact iht _ (contextMatches_update q p i 2 hp hv) h.2.2

theorem checkCertificate_triples {k m : ℕ} (R : Fin m → Fin k → Fin 3)
    (D : Finset (Fin k)) (p : Fin k → Option (Fin 3)) (cert : Certificate k m) :
    checkCertificate R D (triples D) p cert =
      checkCertificateUsing R D (fun S => decide (S ⊆ D ∧ S.card = 3)) p cert := by
  unfold checkCertificate
  congr 1
  funext S
  simp [triples, Finset.mem_powersetCard]

end LinearQuartets
