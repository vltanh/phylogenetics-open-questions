import IncrementGap.Witness

namespace IncrementGapChallenge
open IncrementGap

theorem gap_soundness {V C : Type*} [DecidableEq V] [DecidableEq C]
    (G : Geometry (Label V C)) (cl : C → Fin 3 → V × Bool)
    (rooted : G.h Label.root = 0) (δ : ℝ) (hδ : 0 ≤ δ) (gap : δ < 1/8)
    (other : ∀ i : V, ∃ j : V, i ≠ j)
    (distinct : ∀ c k l, k ≠ l → (cl c k).1 ≠ (cl c l).1)
    (H : Fits (lower cl) G (4+δ)) : ∃ f, Satisfies cl f :=
  IncrementGap.gap_soundness G cl rooted δ hδ gap other distinct H

theorem witness_table {V C : Type*} [DecidableEq V] [DecidableEq C]
    (cl : C → Fin 3 → V × Bool) (f : V → Bool) (p : C → Fin 3)
    (same : ∀ x y, branch cl f p x = branch cl f p y →
      lower cl x y ≤ |depth f p x - depth f p y| ∧
      |depth f p x - depth f p y| ≤ lower cl x y + 4)
    (diff : ∀ x y, branch cl f p x ≠ branch cl f p y →
      lower cl x y ≤ depth f p x + depth f p y ∧
      depth f p x + depth f p y ≤ lower cl x y + 4) :
    Fits (lower cl) (witness cl f p) 4 :=
  IncrementGap.witness_table cl f p same diff

theorem centered_interval {a t d : ℝ} :
    (d ≤ a ∧ a ≤ d+t) ↔ |a-(d+t/2)| ≤ t/2 := IncrementGap.centered_interval

theorem shift_gap {d a s t : ℝ} (hs : 0 ≤ s)
    (h : d+s ≤ a ∧ a ≤ d+s+t) : d ≤ a ∧ a ≤ d+(t+s) := IncrementGap.shift_gap hs h

theorem witness_complete {V C : Type*} [DecidableEq V] [DecidableEq C]
    (cl : C → Fin 3 → V × Bool) (f : V → Bool)
    (p : C → Fin 3) (pivot : ∀ c, (cl c (p c)).2 ≠ f (cl c (p c)).1)
    (distinct : ∀ c k l, k ≠ l → (cl c k).1 ≠ (cl c l).1) :
    Fits (lower cl) (witness cl f p) 4 :=
  IncrementGap.witness_complete cl f p pivot distinct

theorem gap_characterization {V C : Type*} [DecidableEq V] [DecidableEq C]
    (cl : C → Fin 3 → V × Bool)
    (other : ∀ i : V, ∃ j : V, i ≠ j)
    (distinct : ∀ c k l, k ≠ l → (cl c k).1 ≠ (cl c l).1)
    (δ : ℝ) (hδ : 0 ≤ δ) (gap : δ < 1/8) :
    (∃ f, Satisfies cl f) ↔
      ∃ G : Geometry (Label V C), G.h .root = 0 ∧ Fits (lower cl) G (4+δ) :=
  IncrementGap.gap_characterization cl other distinct δ hδ gap

end IncrementGapChallenge
