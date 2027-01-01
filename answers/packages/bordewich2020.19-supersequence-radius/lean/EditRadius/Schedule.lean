module

public import EditRadius.Slices

@[expose] public noncomputable section

namespace EditRadius

open Finset

structure Track (X T : Word) (n : ℕ) where
  f : ℕ → ℕ
  u : ℕ → ℕ
  lim : ∀ i, i ≤ X.length → f i ≤ T.length ∧ u i ≤ n
  left : ∀ i, i ≤ X.length → Path (u i) (X.take i) (T.take (f i))
  right : ∀ i, i ≤ X.length → Path (n - u i) (X.drop i) (T.drop (f i))
  between : ∀ i j, i ≤ j → j ≤ X.length →
    f i ≤ f j ∧ u i ≤ u j ∧ Path (u j - u i) (sl X i j) (sl T (f i) (f j))

/-- An initial insertion lies before every cut, including the cut at source position zero. -/
private theorem insert_track {X T : Word} {n : ℕ} (a : Track X T n) (b : ℕ) :
    Nonempty (Track X (b::T) (n+1)) := by
  refine ⟨⟨fun i => a.f i + 1, fun i => a.u i + 1, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨hf, hu⟩ := a.lim i hi
    exact ⟨Nat.succ_le_succ hf, Nat.succ_le_succ hu⟩
  · intro i hi
    exact (a.left i hi).add b
  · intro i hi
    simpa using a.right i hi
  · intro i j hij hj
    obtain ⟨hf, hu, path⟩ := a.between i j hij hj
    exact ⟨Nat.succ_le_succ hf, Nat.succ_le_succ hu, by simpa [sl] using path⟩

private def shift_cuts (d : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => d + g i

/-- A column consuming the first source letter places a cut at the origin.
The column's target length and cost shift the cuts of the remaining path. -/
private theorem consume_track {X T Y : Word} {n k b : ℕ} (a : Track X T n)
    (path : Path n X T) (first : Path k [b] Y) :
    Nonempty (Track (b::X) (Y++T) (k+n)) := by
  let f := shift_cuts Y.length a.f
  let u := shift_cuts k a.u
  have left : ∀ i, i ≤ (b::X).length → Path (u i) ((b::X).take i) ((Y++T).take (f i)) := by
    rintro (_ | i) hi
    · exact .nil
    · simpa only [u, f, shift_cuts, List.take_succ_cons, List.take_length_add_append,
        List.singleton_append] using first.append (a.left i (Nat.le_of_succ_le_succ hi))
  refine ⟨⟨f, u, ?_, left, ?_, ?_⟩⟩
  · rintro (_ | i) hi
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · obtain ⟨hf, hu⟩ := a.lim i (Nat.le_of_succ_le_succ hi)
      simp [u, f, shift_cuts, hf, hu]
  · rintro (_ | i) hi
    · exact first.append path
    · simpa only [u, f, shift_cuts, Nat.add_sub_add_left, List.drop_succ_cons,
        List.drop_length_add_append] using a.right i (Nat.le_of_succ_le_succ hi)
  · rintro (_ | i) j hij hj
    · refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
      simpa [sl, f, u, shift_cuts] using left j hj
    · cases j with
      | zero => omega
      | succ j =>
        obtain ⟨hf, hu, span⟩ := a.between i j (Nat.le_of_succ_le_succ hij)
          (Nat.le_of_succ_le_succ hj)
        refine ⟨Nat.add_le_add_left hf _, Nat.add_le_add_left hu _, ?_⟩
        simpa only [sl, f, u, shift_cuts, Nat.add_sub_add_left, List.take_succ_cons,
          List.drop_succ_cons, List.take_length_add_append, List.drop_length_add_append] using span

/-- **Lemma 8** (`lem:quiet`). A comparison admits consistent cuts with cumulative costs. -/
theorem path_track {X T : Word} {n : ℕ} (h : Path n X T) : Nonempty (Track X T n) := by
  induction h with
  | nil =>
    refine ⟨⟨fun _ => 0, fun _ => 0, by simp, ?_, ?_, ?_⟩⟩
    · intro i hi
      simp
      exact .nil
    · intro i hi
      simp
      exact .nil
    · intro i j hij hj
      simp [sl]
      exact .nil
  | @drop n X T b path ih =>
    obtain ⟨a⟩ := ih
    rw [Nat.add_comm n 1]
    exact consume_track a path (Path.drop b (.nil (n:=0)))
  | add b _ ih =>
    obtain ⟨a⟩ := ih
    exact insert_track a b
  | @pair n k X T b c cost path ih =>
    obtain ⟨a⟩ := ih
    rw [Nat.add_comm n k]
    have first : Path k [b] [c] := by
      simpa using Path.pair cost (.nil (n:=0))
    exact consume_track a path first

theorem Track.band {X T : Word} {n i : ℕ} (a : Track X T n) (hi : i ≤ X.length) :
    i ≤ a.f i + n ∧ a.f i ≤ i + n := by
  obtain ⟨hf, hu⟩ := a.lim i hi
  have h := (a.left i hi).band
  rw [List.length_take, List.length_take, min_eq_left hi, min_eq_left hf] at h
  omega

end EditRadius
