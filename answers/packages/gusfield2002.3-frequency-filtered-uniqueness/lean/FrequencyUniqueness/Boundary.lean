module

public import FrequencyUniqueness.Envelope

@[expose] public section
noncomputable section

namespace FrequencyUniqueness

theorem relocate_compatible {X C : Type*} [DecidableEq X] [DecidableEq C]
    (H : X → C → Bool) (hH : Compatible H) (c : C) (v : X) :
    Compatible (relocate H c v) := by
  intro d e
  by_cases hd : d = c
  · subst d
    by_cases he : e = c
    · subst e
      exact ⟨false, true, by intro x; simp [relocate]⟩
    · refine ⟨true, !(H v e), ?_⟩
      intro x hx
      have hxv : x = v := by simpa [relocate] using hx.1
      subst x
      have hh : H v e = !(H v e) := by simpa [relocate, he] using hx.2
      cases h : H v e <;> simp [h] at hh
  · by_cases he : e = c
    · subst e
      refine ⟨!(H v d), true, ?_⟩
      intro x hx
      have hxv : x = v := by simpa [relocate] using hx.2
      subst x
      have hh : H v d = !(H v d) := by simpa [relocate, hd] using hx.1
      cases h : H v d <;> simp [h] at hh
    · obtain ⟨a, b, hab⟩ := hH d e
      exact ⟨a, b, by simpa [relocate, hd, he] using hab⟩

theorem private_pair_ambiguous {n m : ℕ} (H : Matrix n m) (hH : Compatible H)
    (i : Fin n) (c d : Fin m) (hcd : c ≠ d)
    (hc : PrivateAt H c (i, false)) (hd : PrivateAt H d (i, true)) :
    ¬UniquePhase H := by
  classical
  let K := relocate H d (i, false)
  have hchar (x : Copy n) : H x d = decide (x = (i, true)) := by
    have hh := hd x
    cases h : H x d <;> by_cases hx : x = (i, true) <;> simp_all
  have hgen : SameGenotypes H K := by
    intro j e
    by_cases he : e = d
    · subst e
      rw [hchar (j, false), hchar (j, true)]
      by_cases hji : j = i
      · subst j
        simp [K, relocate, dosage]
      · simp [K, relocate, dosage, hji]
    · simp [K, relocate, he]
  intro hu
  have hphase := hu K (relocate_compatible H hH d (i, false)) hgen i
  have hc0 : H (i, false) c = true := (hc _).mpr rfl
  have hc1 : H (i, true) c = false := by
    have hh := hc (i, true)
    cases h : H (i, true) c <;> simp_all
  have hd0 : H (i, false) d = false := by simpa using hchar (i, false)
  rcases hphase with hstraight | hreverse
  · have hh := congrFun hstraight.1 d
    simp [K, relocate, hd0] at hh
  · have hh := congrFun hreverse.1 c
    simp [K, relocate, hcd, hc0, hc1] at hh

end FrequencyUniqueness
