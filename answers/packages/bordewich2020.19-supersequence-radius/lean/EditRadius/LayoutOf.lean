module

public import EditRadius.Index
public import EditRadius.Draw

@[expose] public noncomputable section

namespace EditRadius

open Finset

private theorem slot_layout {W : Word} {r q n : ℕ} {J : Finset Start} {s : Slot}
    {U A : Fin q → Word} (h : n < q) (hu : U ⟨n,h⟩ = periodAt W r J n s)
    (ha : A ⟨n,h⟩ = valueAt J n s) :
    Layout U A {⟨n,h⟩} s.value (fun c => pureSlot W r J n s (extendCounts c n)) := by
  classical
  let fixed := if freeAt J n s then [] else s.value
  have value : A ⟨n,h⟩ ++ fixed = s.value := by
    rw [ha]
    by_cases free : freeAt J n s <;> simp [fixed, valueAt, free]
  have piece := Layout.piece (U := U) (A := A) ⟨n,h⟩
  have both := Layout.cat (disjoint_empty_right _) piece (.fixed fixed)
  rw [union_empty, value] at both
  simpa only [pureSlot, at_slot _ h, hu, fixed] using both

theorem layout_of {W : Word} {r q i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    {U A : Fin q → Word} (d : Descriptors W r J ss U A) (h : placed W r J i ss xs) :
    Layout U A (initial q ss.length) (inst W i ss xs)
      (fun c => draw W r J (extendCounts c) i ss xs) := by
  induction ss generalizing i xs with
  | nil =>
    simpa [initial, inst, draw] using Layout.fixed (U := U) (A := A) (W.drop i)
  | cons s ss ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [placed] at h
      obtain ⟨hq, hu, ha, tail⟩ := d.step
      obtain ⟨step, disjoint⟩ := initial_step hq
      have lead := Layout.cat (disjoint_empty_left _) (.fixed (sl W i x)) (slot_layout hq hu ha)
      rw [empty_union] at lead
      simpa only [List.length_cons, step, inst, draw] using
        Layout.cat disjoint lead (ih tail h.2)

/-- **Lemma 26** (`lem:canonical`). A greedy placement yields the required layout for the auxiliary words. -/
theorem node_layout {I : Type} {W : Word} {r : ℕ} {z : I → List Event} {ss : List Slot}
    {J : Finset Start} {xs : List ℕ} (h : placed W r J 0 ss xs) :
    let N := nodeFor W r z ss J
    Layout N.U N.A univ (inst W 0 ss xs) N.Z ∧ Layout N.U N.A univ N.Y N.Z := by
  have hy : placed W r J 0 ss ((greedy W r J 0 ss).getD []) := by
    obtain ⟨ys, eq⟩ := greedy_complete h
    rw [eq]
    exact greedy_sound eq
  have d := full_description W r z ss J
  have first := layout_of (q := ss.length) d h
  have second := layout_of (q := ss.length) d hy
  rw [initial_all] at first second
  have same := funext (fun c : Fin ss.length → ℕ => draw_same h hy (extendCounts c))
  rw [same] at first
  exact ⟨first, second⟩

end EditRadius
