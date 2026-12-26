module
public import WernQuartets.ForcedChecks
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets.Masked

theorem input_distinct : input.Nodup := by
  apply List.Nodup.of_map (fun q : ℕ × ℕ => 2048 * q.1 + q.2)
  apply List.Pairwise.nodup (r := (· < ·))
  apply List.IsChain.pairwise
  decide +kernel

private lemma direct_gain {n A x k : ℕ} {Q : Data} {xs : List ℕ}
    (w : direct n Q A x) (h : Legal n Q A 0 xs) (hk : 1 ≤ k) :
    ImprovesBy Q A xs k := by
  obtain ⟨hx, hgain⟩ := w
  cases xs with
  | nil =>
    rw [Legal] at h
    simp [h] at hx
  | cons y ys =>
    rw [Legal] at h
    exact ⟨1, le_rfl, hk, Nat.succ_le_succ (Nat.zero_le _), hgain.trans_le (h.2.1 x hx)⟩

private lemma indirect_gain {A x : ℕ} {xs : List ℕ}
    (w : indirect A x) (h : Legal 11 input A 0 xs) :
    ImprovesBy input A xs 2 := by
  obtain ⟨hx, hgain⟩ := w
  cases xs with
  | nil =>
    rw [Legal] at h
    simp [h] at hx
  | cons y ys =>
    rw [Legal] at h
    obtain ⟨hy, top, rest⟩ := h
    obtain ⟨hm, hg⟩ := (hgain y hy).resolve_left (not_lt.mpr (top x hx))
    rw [Nat.zero_or] at rest
    cases ys with
    | nil =>
      rw [Legal] at rest
      simp [rest] at hm
    | cons z zs =>
      rw [Legal] at rest
      exact ⟨2, by decide, le_rfl, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)),
        hg.trans_le (rest.2.1 _ hm)⟩

theorem root_improvement (r : Fin 8) (e A : ℕ) (xs : List ℕ) (he : e ∈ edges r)
    (hne : e ≠ 127) (hor : A = e ∨ A = other 11 e) (h : Legal 11 input A 0 xs) :
    ImprovesBy input A xs (if e ∈ [3, 96, 384, 511] then 2 else 1) := by
  rcases split_checks r e he with exc | fast | slow
  · exact (hne exc.1).elim
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp fast
    have w := direct_checks z hz
    apply direct_gain (x := z.2) _ h (by split <;> decide)
    rcases hor with rfl | rfl
    · exact w.1
    · exact w.2
  · have mem : e ∈ [3, 96, 384, 511] := slow
    rw [ite_eq_left mem]
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp slow
    have w := indirect_checks z hz
    apply indirect_gain (x := z.2) _ h
    rcases hor with rfl | rfl
    · exact w.1
    · exact w.2

private lemma rotations : ∀ t : Fin 8, 127 ∈ edges t → t = 5 ∨ t = 7 := by
  decide +kernel

theorem child_improvement (deduplicate : Bool) (r : Fin 8) (e A : ℕ) (xs : List ℕ)
    (hr : 127 ∈ edges r) (he : e ∈ childEdges r) (hor : A = e ∨ A = other 8 e)
    (h : Legal 8 (childData deduplicate) A 0 xs) :
    ImprovesBy (childData deduplicate) A xs 1 := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (child_split_checks r (rotations r hr) e he)
  have w := child_checks deduplicate z hz
  apply direct_gain (x := z.2) _ h le_rfl
  rcases hor with rfl | rfl
  · exact w.1
  · exact w.2

private lemma stationarity {n A : ℕ} {Q : Data} (s : Stationary n Q A)
    (gain : ∀ xs, Legal n Q A 0 xs → ∃ k, ImprovesBy Q A xs k) : False := by
  obtain ⟨xs, valid, bad⟩ := s
  obtain ⟨_, j, pos, _, len, inc⟩ := gain xs valid
  exact bad ⟨j, pos, len, len, inc⟩

theorem unmarked_obstruction (r : Fin 8) (e A : ℕ) (he : e ∈ edges r)
    (hor : A = e ∨ A = other 11 e) (s : Stationary 11 input A) :
    e = 127 ∧ (r = 5 ∨ r = 7) ∧
    ∀ (deduplicate : Bool) (f B : ℕ), f ∈ childEdges r → (B = f ∨ B = other 8 f) →
      ¬ Stationary 8 (childData deduplicate) B := by
  have eq : e = 127 := by
    by_contra ne
    exact stationarity s fun xs h => ⟨_, root_improvement r e A xs he ne hor h⟩
  subst e
  refine ⟨rfl, rotations r he, ?_⟩
  intro b f B hf hb t
  exact stationarity t fun xs h => ⟨_, child_improvement b r f B xs he hf hb h⟩

end WernQuartets.Masked
