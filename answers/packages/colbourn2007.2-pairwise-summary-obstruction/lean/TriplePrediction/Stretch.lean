import TriplePrediction.Interpolation

namespace TriplePrediction

/-- Concatenation of ordinary alignment paths. -/
theorem Trace.trans {n t : ℕ} {mode : Mode} {w : Words}
    {p q r : Point} {a b : ℤ}
    (h : Trace n t mode w p q a) (h' : Trace n t mode w q r b) :
    Trace n t mode w p r (a+b) := by
  induction h with
  | nil p => simpa using h'
  | cons p m hm hp hp' tail ih =>
    simpa [add_assoc] using Trace.cons p m hm hp hp' (ih h')

private theorem walk_zero (p : Point) (m : Mask) : walk p m 0 = p := by
  cases p; simp [walk,plus,scale]

private theorem walk_succ (p : Point) (m : Mask) (r : ℕ) :
    advance (walk p m r) m = walk p m (r+1) := by
  simp only [advance,walk,plus,scale,maskPoint]
  congr 1 <;> ring

/-- Repeating a column is proved from primitive one-column steps. -/
theorem constant_segment (n t : ℕ) (mode : Mode) (w : Words)
    (p : Point) (m : Mask) (k : ℕ) (c : ℤ) (hm : nonempty m)
    (h : ∀ r<k, within n t (walk p m r) ∧ within n t (walk p m (r+1)) ∧
      stepCost mode w t (walk p m r) m = c) :
    Trace n t mode w p (walk p m k) ((k:ℤ)*c) := by
  have hh : ∀ r, r≤k → Trace n t mode w p (walk p m r) ((r:ℤ)*c) := by
    intro r
    induction r with
    | zero => intro _; simpa [walk_zero] using (Trace.nil (n:=n) (t:=t) (mode:=mode) (w:=w) p)
    | succ r ih =>
      intro hr
      obtain ⟨hp,hp',hc⟩ := h r (by omega)
      have h1 : Trace n t mode w (walk p m r) (walk p m (r+1)) c := by
        have hh := Trace.cons (mode:=mode) (w:=w) (walk p m r) m hm hp
          (by simpa [walk_succ] using hp')
          (Trace.nil (advance (walk p m r) m))
        simpa [walk_succ,hc] using hh
      have h2 := (ih (by omega)).trans h1
      convert h2 using 1 <;> push_cast <;> ring
  exact hh k le_rfl

private theorem stretched_letter (f : ℕ→Bool) (t a r : ℕ) (b : Bool)
    (ht : 0<t) (hr : r<t) :
    letter f ((t*a+r*δ b)/t) b = letter f a b := by
  cases b
  · rfl
  · simp only [δ,if_true,mul_one,letter]
    have hd : (t*a+r)/t=a := by
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    rw [hd]

/-- Every base column can be replaced by t identical columns. -/
theorem stretch_column (n t : ℕ) (mode : Mode) (w : Words) (p : Point) (m : Mask)
    (ht : 0<t) (hm : nonempty m) (hp : within n 1 p)
    (hp' : within n 1 (advance p m)) :
    Trace n t mode w (scale t p) (scale t (advance p m))
      ((t:ℤ)*columnCost mode w p m) := by
  have hb : ∀ r<t, within n t (walk (scale t p) m r) ∧
      within n t (walk (scale t p) m (r+1)) ∧
      stepCost mode w t (walk (scale t p) m r) m = columnCost mode w p m := by
    intro r hr
    have hd (b : Bool) : δ b=0 ∨ δ b=1 := by cases b <;> simp [δ]
    have hw (a d : ℕ) (ha : a+d≤n) (hd' : d=0 ∨ d=1) :
        t*a+r*d≤n*t ∧ t*a+(r+1)*d≤n*t := by
      rw [Nat.mul_comm n t]
      have hm := Nat.mul_le_mul_left t ha
      rcases hd' with rfl | rfl
      · simpa using hm
      · simp only [Nat.mul_add, Nat.mul_one] at hm
        simp only [Nat.mul_one]
        omega
    have hx := hw p.x (δ m.x) (by simpa [within,advance,plus,maskPoint] using hp'.1) (hd _)
    have hy := hw p.y (δ m.y) (by simpa [within,advance,plus,maskPoint] using hp'.2.1) (hd _)
    have hz := hw p.z (δ m.z) (by simpa [within,advance,plus,maskPoint] using hp'.2.2) (hd _)
    refine ⟨⟨hx.1,hy.1,hz.1⟩,⟨hx.2,hy.2,hz.2⟩,?_⟩
    dsimp only [stepCost, columnCost, blockIndex, walk, scale, plus, maskPoint]
    rw [stretched_letter w.x t p.x r m.x ht hr,
      stretched_letter w.y t p.y r m.y ht hr,
      stretched_letter w.z t p.z r m.z ht hr]
  have hh := constant_segment n t mode w (scale t p) m t
    (columnCost mode w p m) hm hb
  have he : walk (scale t p) m t = scale t (advance p m) := by
    simp only [walk,scale,advance,plus,maskPoint]
    congr 1 <;> ring
  simpa [he] using hh


theorem stretch_witness (n t : ℕ) (mode : Mode) (w : Words)
    (p : Point) (ms : List Mask) (ht : 0<t) (hs : safe n p ms = true) :
    Trace n t mode w (scale t p) (scale t (finish p ms))
      ((t:ℤ)*score mode w p ms) := by
  induction ms generalizing p with
  | nil => simpa [finish,score] using (Trace.nil (n:=n) (t:=t) (mode:=mode) (w:=w) (scale t p))
  | cons m ms ih =>
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨hm,hp,hp'⟩,htail⟩ := hs
    have h1 := stretch_column n t mode w p m ht hm hp hp'
    have h2 := ih (advance p m) htail
    have h3 := h1.trans h2
    simpa [finish,score,mul_add] using h3

end TriplePrediction
