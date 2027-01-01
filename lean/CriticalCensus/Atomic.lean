module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

structure FinLaw (α : Type) where
  support : Finset α
  weight : α → ℝ
  pos : ∀ x ∈ support, 0 < weight x
  mass : ∑ x ∈ support, weight x = 1

def FinLaw.avg {α : Type} (P : FinLaw α) (g : α → ℝ) : ℝ :=
  ∑ x ∈ P.support, P.weight x * g x

def FinLaw.cavg {α : Type} (P : FinLaw α) (g : α → ℂ) : ℂ :=
  ∑ x ∈ P.support, (P.weight x : ℂ) * g x

def describes {d : ℕ} (P : FinLaw (Level (d+1))) (F : Family d) (h : ℕ)
    (xs : Level (d+1)) : Prop := ∀ g, F h xs g = P.avg g

private theorem list_expectation {d b H h : ℕ} {F : Family d}
    (hp : independent F b H) (hh : H ≤ h) (xs : Level (d+1)) :
    (∀ c, F h xs (fun _ => c) = c) ∧
    (∀ a f g, F h xs (fun t => a * f t + g t) = a * F h xs f + F h xs g) ∧
    ∀ f g, (∀ t : Level (d+1), t.length = b^h * xs.length → f t ≤ g t) →
      F h xs f ≤ F h xs g := by
  obtain ⟨hnil, happ, hsingle⟩ := hp h hh
  induction xs with
  | nil =>
    refine ⟨fun _ => hnil _, fun _ _ _ => by simp only [hnil], fun f g hfg => ?_⟩
    rw [hnil, hnil]
    exact hfg [] (by simp)
  | cons i xs ih =>
    obtain ⟨hc, hl, hm⟩ := ih
    obtain ⟨hc', hl', hm'⟩ := hsingle i
    have hcons (f) : F h (i :: xs) f =
        F h [i] (fun u => F h xs (fun v => f (u ++ v))) := happ [i] xs f
    refine ⟨fun c => ?_, fun a f g => ?_, fun f g hfg => ?_⟩
    · simp only [hcons, hc, hc']
    · simp only [hcons, hl, hl']
    · rw [hcons, hcons]
      refine hm' _ _ fun u hu => hm _ _ fun v hv => hfg (u ++ v) ?_
      rw [List.length_append, hu, hv, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem finite_representation {d b H h : ℕ} {F : Family d}
    (hp : independent F b H) (hh : H ≤ h) (xs : Level (d+1)) :
    ∃ P, describes P F h xs := by
  obtain ⟨hc, hl, hm⟩ := list_expectation hp hh xs
  let s := Finset.univ.image
    (fun y : List.Vector (Fin (d+1)) (b^h * xs.length) => y.toList)
  let δ := fun (y t : Level (d+1)) => if t = y then (1 : ℝ) else 0
  let w := fun y => F h xs (δ y)
  have hw (y) : 0 ≤ w y := by
    refine (hc 0).symm.le.trans (hm _ _ fun t _ => ?_)
    unfold δ
    split <;> simp
  have hsum (g : Level (d+1) → ℝ) (A : Finset (Level (d+1))) :
      F h xs (fun t => ∑ y ∈ A, g y * δ y t) = ∑ y ∈ A, w y * g y := by
    induction A using Finset.induction_on with
    | empty => simp [hc]
    | @insert y A hy ih =>
      simp only [Finset.sum_insert hy, hl, ih]
      rw [mul_comm (g y)]
  let S := s.filter (fun y => 0 < w y)
  have he (g : Level (d+1) → ℝ) : F h xs g = ∑ y ∈ S, w y * g y := by
    let e := fun t => ∑ y ∈ s, g y * δ y t
    have heq (t : Level (d+1)) (ht : t.length = b^h * xs.length) : e t = g t := by
      have ht' : t ∈ s := Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩
      simp [e, δ, mul_ite, ht']
    calc
      _ = F h xs e := le_antisymm (hm _ _ fun t ht => (heq t ht).ge)
        (hm _ _ fun t ht => (heq t ht).le)
      _ = ∑ y ∈ s, w y * g y := hsum g s
      _ = _ := by
        symm
        refine Finset.sum_filter_of_ne fun y _ hy => (hw y).lt_of_ne ?_
        exact fun h => hy (by rw [← h, zero_mul])
  have hmass := he (fun _ => 1)
  simp only [hc, mul_one] at hmass
  exact ⟨⟨S, w, fun _ hy => (Finset.mem_filter.mp hy).2, hmass.symm⟩, he⟩

theorem occurrence_iff {d h : ℕ} {F : Family d} {i : Fin (d+1)}
    {P : FinLaw (Level (d+1))} (hP : describes P F h [i]) (y : Level (d+1)) :
    occurs F h i y ↔ y ∈ P.support := by
  rw [occurs, hP, FinLaw.avg]
  by_cases hy : y ∈ P.support
  · simp [mul_ite, hy, P.pos y hy]
  · simp [mul_ite, hy]

end CriticalCensus
