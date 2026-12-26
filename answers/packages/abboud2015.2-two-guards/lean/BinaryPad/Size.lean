module
public import BinaryPad.Payload
@[expose] public noncomputable section
namespace BinaryPad
open scoped Classical
open Finset

open Letter
variable {k : ℕ}

theorem reserve_linear (f : Frame k) (D N : ℕ) :
    reserveSize f D N = reserveSize f 1 1 * N * D := by
  simp only [reserveSize,sum_mul]
  apply sum_congr rfl
  intro i _
  unfold slack
  split <;> ring

theorem tape_length (a n : ℕ) : (tape a n).length = n * (a+1) := by
  rw [tape,repeated_length]
  simp [run]

theorem row_bound (a d B D : ℕ) (l : List Word) (h : d ≤ D)
    (u : ∀ w ∈ l, w.length ≤ D) :
    (row a d B l).length ≤ l.length*(2*B + D*(a+1) + D) := by
  induction l with
  | nil => simp [row]
  | cons w l ih =>
    change (chunk a d B w ++ row a d B l).length ≤ _
    have b := u w (by simp)
    have t := ih (fun a h => u a (by simp [h]))
    have z := Nat.mul_le_mul_right (a+1) h
    simp only [chunk,List.length_append,List.length_replicate,tape_length,List.length_cons]
    rw [Nat.succ_mul]
    omega

theorem linear_length (f : Frame k) (D N : ℕ) (ls : Fin k → List Word)
    (len : ∀ i, (ls i).length = N) (ok : ∀ i, ∀ w ∈ ls i, w.length ≤ D) (i : Fin k) :
    (instanceRow f D ((k+1)*D) (reserveSize f D N) (cycleRows ls) i).length ≤
      factor f i * N * D := by
  have g : gap i D ≤ D := by unfold gap;split <;> omega
  have h : (cycleRows ls i).length ≤ 3*N := by
    rw [cycleRows,copy_len,len]
    unfold slack
    split <;> omega
  have v := row_bound (f.a i) _ ((k+1)*D) D (cycleRows ls i) g
    (fun w z => ok i w ((copy_mem _ _ _).mp z))
  have m := v.trans (Nat.mul_le_mul_right _ h)
  simp only [instanceRow,guarded,List.length_append,tape_length]
  rw [reserve_linear]
  refine (Nat.add_le_add_right (Nat.add_le_add_left m _) _).trans ?_
  exact le_of_eq (by unfold factor;ring)

theorem filler_free (f : Frame k) (D B T : ℕ) (ls : Fin k → List Word)
    (ok : ∀ i, ∀ w ∈ ls i, Clean w) (i : Fin k) :
    filler ∉ instanceRow f D B T (cycleRows ls) i := by
  have z (a m : ℕ) : filler ∉ tape a m := by
    intro h
    have := tape_mem h
    simp at this
  have u : filler ∉ row (f.a i) (gap i D) B (cycleRows ls i) := by
    intro h
    obtain ⟨w,g,j⟩ := List.mem_flatMap.mp h
    have b : filler ∉ w := by
      intro t
      have := ok i w ((copy_mem _ _ _).mp g) filler t
      contradiction
    simp [chunk,b,z] at j
  simp [instanceRow,guarded,u,z]

theorem equalize_ok (r : Fin k → Word) (j : Fin k)
    (big : ∀ i, (r i).length ≤ (r j).length) (free : filler ∉ r j) (s : ℕ) :
    (∀ i, (equalize r (r j).length i).length = (r j).length) ∧
    (beats (equalize r (r j).length) s ↔ beats r s) := by
  refine ⟨fun i => by simp [equalize,Nat.add_sub_of_le (big i)],?_,?_⟩
  · rintro ⟨w,v,h⟩
    have a : w.Sublist (r j) := by simpa [equalize] using h j
    refine ⟨w,v,fun i => (h i).of_sublist_append_left ?_⟩
    intro c u p
    obtain rfl := (List.mem_replicate.mp p).2
    exact free (a.subset u)
  rintro ⟨w,v,h⟩
  exact ⟨w,v,fun i => List.sublist_append_of_sublist_left (h i)⟩

end BinaryPad
