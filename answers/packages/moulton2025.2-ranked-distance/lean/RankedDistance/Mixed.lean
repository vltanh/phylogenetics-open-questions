module
public import RankedDistance.Threshold
@[expose] public noncomputable section
namespace RankedDistance
open scoped Classical
open Finset
variable {n : ℕ} {X Y : Chain n} {C D P Q : Cover n} {A B H : Cluster n} {a b c : Fin n}

variable {I : Ranks n} {d : Tally n} {Z : Chain n}

theorem Route.cross (r : Route I X d Y) (i j : Fin n) (e : j.val = i.val+1)
    (l : i ∈ I) (k : j ∈ I) (u : d i ≤ 1) (v : d j ≤ 1) (s : X i ≠ Y i) (t : X j ≠ Y j) :
    Step (X i) (Y j) ∨ Step (Y i) (X j) := by
  induction r with
  | nil _ z => exact (s (z i l)).elim
  | @snoc d V W a p m w ih =>
    have ne : i ≠ j := by omega
    by_cases o : i = a
    · subst a
      simp [unitAt] at u
      left
      rw [p.zero l u,← m.2.2 j k ne.symm]
      exact p.last i l j k e
    by_cases b : j = a
    · subst a
      simp [unitAt] at v
      right
      rw [p.zero k v,← m.2.2 i l ne]
      exact p.last i l j k e
    rw [← m.2.2 i l o] at s ⊢
    rw [← m.2.2 j k b] at t ⊢
    simp [unitAt,o,b] at u v
    exact ih u v s t

theorem mixed_of_min (v : valid X) (w : valid Y) (h : dist valid X Y = hamming X Y) :
    mixed X Y := by
  obtain ⟨d,r,_,e⟩ := (shortest v w).route
  rw [r.cost,h] at e
  have zero : ∑ i, surplus X Y d i = 0 := by omega
  have l (i) : d i ≤ 1 := by
    have y := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero i (mem_univ _)
    unfold surplus mismatch at y
    split at y <;> omega
  exact fun i j t => r.cross i j t (mem_univ _) (mem_univ _) (l i) (l j)

theorem Route.advance (r : Route I X d Z) (y : localPath I Y) (l : a ∈ I)
    (t : ∀ i ∈ I, i ≠ a → Z i = Y i) :
    ∃ e, Route I X e Y ∧ ∀ i, e i ≤ d i + unitAt a i := by
  by_cases h : Z a = Y a
  · refine ⟨d,r.changeEnd ?_,fun _ => Nat.le_add_right _ _⟩
    intro i m
    by_cases e : i = a
    · exact e.symm ▸ h
    exact t i m e
  exact ⟨_,r.snoc ⟨l,h,t⟩ y,fun _ => le_rfl⟩

theorem paid.via {p q : ℕ} (x : valid X) (y : valid Y)
    (z : localPath (window n p q) Z)
    (u : a ∈ window n p q) (v : b ∈ window n p q) (ne : a ≠ b)
    (f : ∀ i ∈ window n p q, i ≠ a → X i = Z i)
    (g : ∀ i ∈ window n p q, i ≠ b → Z i = Y i) : paid p q X Y 0 := by
  have start : Route (window n p q) X 0 X := .nil (fun i _ j _ => x.2.2 i j) (fun _ _ => rfl)
  obtain ⟨d,r,k⟩ := start.advance z u f
  obtain ⟨e,s,m⟩ := r.advance (fun i _ j _ => y.2.2 i j) v g
  have t (i) : e i ≤ 1 := by
    have a1 := k i
    have a2 := m i
    simp only [Pi.zero_apply,zero_add,unitAt] at a1 a2
    split at a1 <;> split at a2 <;> omega
  exact ⟨e,s,fun i _ => t i,sum_eq_zero (fun i h => s.free h (t i))⟩

end RankedDistance
