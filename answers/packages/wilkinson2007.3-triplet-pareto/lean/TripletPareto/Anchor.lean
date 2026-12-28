module

public import TripletPareto.Main
public import TripletPareto.AnchorCertificate
public import TripletPareto.Refine

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem flag_le {t : Triple → Bool} {s : Tree}
    (h : ∀ q, t q = true → Displays s q) (q : Triple) :
    flag t q ≤ hits s q := by
  unfold flag
  split
  · exact h _ (by assumption)
  omega

theorem anchor_sum (t : Tree) :
    (pivotRows.map fun r => penalty r * hits t r.1).sum = anchorRaw t := by
  induction t with
  | empty => simp [pivotRows,hits,anchorRaw,weights,anchored]
  | leaf a => simp [pivotRows,hits,anchorRaw,weights,anchored]
  | fork l r il ir =>
    simp only [hits,Nat.mul_add,sum_map_add,il,ir,anchorRaw,anchorCross]

/-- `lem:adjusted` The adjusted anchor score of every subcollection of displayed triples is bounded by the mask certificate. -/
theorem adjusted_bound (t : Tree) (ht : Valid t) (u : Triple → Bool)
    (h : ∀ q, u q = true → Displays t q) : adjusted u ≤ anchorUpper (leaves t) := by
  have b : anchorRaw t ≤ anchorUpper (leaves t) := by
    clear h
    induction t with
    | empty => exact Nat.zero_le _
    | leaf _ => exact Nat.zero_le _
    | fork l r il ir =>
      obtain ⟨vl,vr,d⟩ := ht
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (il vl) (ir vr)) _)
        (anchor_certificate _ _ d)
  apply Nat.le_trans _ b
  rw [← anchor_sum]
  exact list_sum_le _ _ _ fun r _ => Nat.mul_le_mul_left _ (flag_le h _)

theorem anchor_identity (u : Triple → Bool) :
    11 * gain pivotRows u + missing u = adjusted u + 10 := by
  have add (xs : List Row) (pd : ∀ r ∈ xs, 0 < r.2) :
      11 * gain xs u + (xs.map fun r => if u r.1 then 0 else flag (mark witness) r.1).sum =
      (xs.map fun r => penalty r * flag u r.1).sum +
      (xs.map fun r => flag (mark witness) r.1).sum := by
    induction xs with
    | nil => simp [gain]
    | cons r xs ih =>
      have p := pd r (by simp)
      have e := ih (fun z hz => pd z (by simp [hz]))
      simp only [gain,List.map_cons,List.sum_cons] at e ⊢
      have a : 11 * (r.2 * flag u r.1) + (if u r.1 then 0 else flag (mark witness) r.1) =
          penalty r * flag u r.1 + flag (mark witness) r.1 := by
        unfold penalty flag
        split <;> split <;> simp <;> omega
      omega
  have pd : ∀ r ∈ pivotRows, 0 < r.2 := by decide +kernel
  have c : (pivotRows.map fun r => flag (mark witness) r.1).sum = 10 := by decide +kernel
  exact (add pivotRows pd).trans (by rw [c]; rfl)

theorem by_parts (t : Triple → Bool) : gain coreRows t + gain pivotRows t = gain weights t := by
  have e (xs : List Row) : gain (xs.filter (fun r => !(anchored r.1))) t +
      gain (xs.filter (fun r => anchored r.1)) t = gain xs t := by
    induction xs with
    | nil => rfl
    | cons r xs ih =>
      unfold gain at *
      cases b : anchored r.1 <;> simp [b] <;> omega
  exact e weights

variable {X : Type} {H : Family X}

theorem projected_implies {s : Tree} {a : Taxon → X}
    (ref : ∀ q, Restricts H a q → Displays s q) :
    ∀ q, projected H a q = true → Displays s q := by
  simpa [projected] using ref

/-- `thm:anchor` A projected hierarchy scores at most thirty-six overall and satisfies the sharpened anchor inequality. -/
theorem projected_bounds (l : Laminar H) (a : Taxon → X) :
    gain coreRows (projected H a) + gain pivotRows (projected H a) ≤ 36 ∧
    11 * gain pivotRows (projected H a) + missing (projected H a) ≤ 220 := by
  obtain ⟨t,v,e,s⟩ := six_refinement l a
  have h := projected_implies s
  constructor
  · rw [by_parts]
    apply Nat.le_trans _ (fitScore_le_36 t v e)
    rw [fitScore_eq_score]
    apply list_sum_le
    intro r _
    apply Nat.mul_le_mul_left
    unfold flag
    split
    · rw [ite_eq_left (h _ (by assumption))]
      exact Nat.le_refl _
    omega
  have b := adjusted_bound t v _ h
  rw [e,show anchorUpper 63 = 210 by decide +kernel] at b
  rw [anchor_identity]
  omega

end
end TripletPareto
