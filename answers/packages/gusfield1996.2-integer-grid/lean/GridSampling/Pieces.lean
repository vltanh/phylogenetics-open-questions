module
public import GridSampling.Blocks

/-! Aligned and shifted witnesses for ordinary blocks. -/
@[expose] public noncomputable section
namespace GridSampling
open Letter

theorem diag_rows (w : List Letter) : valid (diag w) w w := by
  induction w with
  | nil => simp [diag, valid]
  | cons c w ih => simp [valid,diag,pair] at *

theorem gap_diag (x y : ℝ) (w : List Letter) (z : Alignment) :
    gapScore x y .aligned (diag w ++ z) = gapScore x y .aligned z := by
  induction w with
  | nil => rfl
  | cons c w ih => simpa [diag,pair,gapScore,kind] using ih

theorem gap_join (x y : ℝ) (w : List Letter) (hw : w ≠ []) (z r : Alignment) (g : Gap) :
    gapScore x y g (z ++ (diag w ++ r)) = gapScore x y g z + gapScore x y .aligned r := by
  induction z generalizing g with
  | nil =>
    cases w with
    | nil => contradiction
    | cons c w =>
      change gapScore x y g (pair c c :: (diag w ++ r)) = _
      simp [gapScore,kind,gap_diag]
  | cons c z ih => simp only [List.cons_append,gapScore,ih,add_assoc]

theorem gap_repeat (x y : ℝ) (c : Col) (n : ℕ) (he : kind c ≠ .aligned) (z : Alignment) :
    gapScore x y (kind c) (List.replicate n c ++ z) = n*x + gapScore x y (kind c) z := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ,gapScore,he,ih]
    ring

theorem gap_run (x y : ℝ) (c : Col) (n : ℕ) (hn : 0<n) (he : kind c ≠ .aligned)
    (z : Alignment) :
    gapScore x y .aligned (List.replicate n c ++ z) = n*x+y + gapScore x y (kind c) z := by
  cases n with
  | zero => omega
  | succ n =>
    simp [List.replicate_succ,gapScore,he,Ne.symm he,gap_repeat x y c n he]
    ring

def shift (a b : Letter) (k : ℕ) (w : List Letter) : Alignment :=
  List.replicate k (some a,none) ++ diag w ++ List.replicate k (none,some b)

theorem shift_ok (a b : Letter) (k : ℕ) (w : List Letter) :
    valid (shift a b k w) (List.replicate k a ++ w) (w ++ List.replicate k b) := by
  obtain ⟨hl,hr,hg⟩ := diag_rows w
  simp [valid,shift,hl,hr,hg]

theorem shift_score (m : Bool) (x y : ℝ) (a b : Letter) (k : ℕ) (hk : 0 < k)
    (w : List Letter) (hw : w ≠ []) :
    net m x y (shift a b k w) false false = (raw m (diag w):ℝ) - 2*k*x - 2*y := by
  let l : Col := (some a,none)
  let r : Col := (none,some b)
  have h1 : raw m (shift a b k w) = raw m (diag w) := by
    cases m <;> simp [shift,raw,reward,pamPair,«matches»]
  have h2 : gapScore x y .aligned (shift a b k w) = 2*k*x + 2*y := by
    change gapScore x y .aligned ((List.replicate k l ++ diag w) ++ List.replicate k r) = _
    rw [List.append_assoc,gap_join _ _ _ hw]
    have fr : ∀ c : Col, kind c ≠ .aligned → gapScore x y .aligned (List.replicate k c) = k*x+y := by
      intro c hc
      simpa [gapScore] using gap_run x y c k hk hc []
    rw [fr l (by simp [l,kind]),fr r (by simp [r,kind])]
    ring
  change (raw m (shift a b k w):ℝ) - gapScore x y .aligned (shift a b k w) = _
  rw [h1,h2]
  ring

theorem alternating_witness (j : ℕ) (hj : 0<j) (x y : ℝ) :
    ∃ z, valid z (word j true) (word j false) ∧
      net false x y z false false = peak false x y j := by
  let w := (List.replicate j [B,A]).flatten
  have lw : w.length = 2*j := by simp [w,List.length_flatten]; omega
  have hw : w ≠ [] := by intro h; rw [h] at lw; simp at lw; omega
  have eq : word j true = A :: w := by
    unfold w
    clear lw hw hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show word (j+1) true = A::B::word j true by simp [word,List.replicate_succ],ih]
      simp [List.replicate_succ]
  rcases le_total 0 (2*((j:ℝ)-x-y)) with h|h
  · refine ⟨shift A B 1 w, ?_, ?_⟩
    · rw [eq]
      exact shift_ok A B 1 w
    have r : raw false (diag w) = w.length := by
      suffices ∀ t : List Letter, raw false (diag t) = t.length from this w
      intro t
      induction t with
      | nil => rfl
      | cons c t ih =>
        change raw false (pair c c :: diag t) = _
        rw [raw_cons,ih]
        simp [reward,«matches»,add_comm]
    rw [shift_score _ _ _ _ _ _ (by decide) _ hw,r,lw]
    simp [peak,max_eq_right h]; ring
  let z := List.zipWith pair (word j true) (word j false)
  have zip : ∀ u v : List Letter, u.length = v.length →
      valid (List.zipWith pair u v) u v ∧ gapScore x y .aligned (List.zipWith pair u v) = 0 := by
    intro u
    induction u with
    | nil => intro v he; cases v <;> simp [valid,gapScore] at *
    | cons a u ih =>
      intro v he
      cases v with
      | nil => simp at he
      | cons b v =>
        have hh := ih v (by simpa using he)
        simpa [valid,pair,gapScore,kind] using hh
  obtain ⟨g,r⟩ := zip (word j true) (word j false) (by simp [alternating_length])
  refine ⟨z,g,?_⟩
  change (raw false (List.zipWith pair (word j true) (word j false)):ℝ) -
    gapScore x y .aligned (List.zipWith pair (word j true) (word j false)) = _
  rw [(word_aux j).2.2.2.2,r]
  simp [peak,max_eq_left h]
end GridSampling
