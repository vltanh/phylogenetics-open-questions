module

public import ComparableLadder.Projection

@[expose] public section

namespace ComparableLadder

private def digit (v : Bool × Bool × Bool) :=
  v.1.toNat + 2*v.2.1.toNat + 4*v.2.2.toNat

private def code (m : Bool) (s : Slot) :=
  let d (x y : Fin 4) := digit (profile m s 4 x y)
  d 0 1 * 100000 + d 0 2 * 10000 + d 0 3 * 1000 +
    d 1 2 * 100 + d 1 3 * 10 + d 2 3

private def rows : Slot → ℕ × ℕ
  | .stem => (111111,111111)
  | .rootP => (332333,554555)
  | .rootQ => (554555,332333)
  | .pA => (222333,554544)
  | .pV => (662333,554566)
  | .qV => (554767,762733)
  | .qT => (554545,322333)
  | .vS => (466323,546562)
  | .tD => (554544,222333)
  | .tU => (554546,622333)
  | .sB => (466223,546462)
  | .sU => (466623,546662)
  | .uC => (546462,466223)

set_option maxHeartbeats 800000 in
private theorem check_rows (s : Slot) : (code false s,code true s) = rows s := by
  cases s <;> decide +kernel

private theorem rows_match (s t : Slot) : (rows s).1 = (rows t).2 ↔ matchSlot s = some t := by
  cases s <;> cases t <;> decide

private theorem found_eq (m : Bool) (s : Slot) (a b c d e u v w : ℕ)
    (h : ∀ i, i < 4 → atomT a b c i = atomT u v w i)
    (hd : atomT a b c d = atomT u v w e) :
    found m a b c (probe s a b c d) = found m u v w (probe s u v w e) := by
  have he : probe s a b c d = probe s u v w e := by funext j q; simp only [probe,hd]
  rw [he]
  have ht (i j : Bool) : traceSwitch m a b c (probe s u v w e) i j =
      traceSwitch m u v w (probe s u v w e) i j := by
    cases m <;> simp [traceSwitch,h]
  simp only [found,ht]

theorem profile_eq (m : Bool) (s : Slot) (e : ℕ) (he : 4 ≤ e) (x y : Fin 4) :
    profile m s e x y = profile m s 4 x y := by
  have k (i : Fin 4) : (e == i.val) = (4 == i.val) := by
    simp [show e ≠ i.val by omega,show 4 ≠ i.val by omega]
  simp only [profile]
  congr 1
  · apply found_eq <;> simp [atomT,k]
    omega
  congr 1
  · apply found_eq <;> simp [atomT,k]
    omega
  · apply found_eq <;> simp [atomT,k]
    omega

theorem label_forced {f g : Extension} (hf : Valid f) (hg : Valid g)
    {s t : Slot} {e : ℕ} (hs : e ∈ extra (f s)) (ht : e ∈ extra (g t))
    (h : R false f = R true g) : matchSlot s = some t := by
  have he := old_bound hf hs
  have one (a b c : ℕ) (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b)
      (w : ∀ i, 4 ≤ i → i ≠ e → atomT a b c i = nilT) :
      found false a b c (probe s a b c e) = found true a b c (probe t a b c e) := by
    rw [← probe_eq hf hs w, ← probe_eq hg ht w]
    exact eq_found h hab hca hcb
  have equal (x y : Fin 4) (hxy : x < y) : profile false s 4 x y = profile true t 4 x y := by
    rw [← profile_eq _ s e he,← profile_eq _ t e he]
    simp only [profile]
    congr 1
    · apply one <;> first | omega | intros; apply atom_empty <;> omega
    congr 1
    · apply one <;> first | omega | intros; apply atom_empty <;> omega
    · apply one <;> first | omega | intros; apply atom_empty <;> omega
  rw [← rows_match,← check_rows s,← check_rows t]
  change code false s = code true t
  simp only [code,equal 0 1 (by decide),equal 0 2 (by decide),equal 0 3 (by decide),
    equal 1 2 (by decide),equal 1 3 (by decide),equal 2 3 (by decide)]

end ComparableLadder
