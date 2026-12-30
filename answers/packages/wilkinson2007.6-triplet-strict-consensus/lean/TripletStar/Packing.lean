module

public import TripletStar.FiveCertificate

public section
namespace TripletStar

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem head_digit (f : Triple → Bool) (q : Triple) (qs : List Triple) :
    pack f (q :: qs) = pack f qs * 32 + (f q).toNat := by
  have h : (f q).toNat < 2 ^ 5 := by cases f q <;> decide
  rw [pack, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

private theorem pack_or (f g : Triple → Bool) (qs : List Triple) :
    pack (fun q => f q || g q) qs = pack f qs ||| pack g qs := by
  induction qs with
  | nil => simp [pack]
  | cons q qs ih =>
    simp only [pack, ih]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases f q <;> cases g q <;> simp [Bool.toNat] <;> grind

private theorem pack_and (f g : Triple → Bool) (qs : List Triple) :
    pack (fun q => f q && g q) qs = pack f qs &&& pack g qs := by
  induction qs with
  | nil => simp [pack]
  | cons q qs ih =>
    simp only [pack, ih]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => cases f q <;> cases g q <;> simp
    | succ i =>
      have h : Nat.testBit 1 (i+1) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
        omega
      cases f q <;> cases g q <;> simp [Bool.toNat, h] <;> grind

theorem pack_count (f : Triple → Bool) (qs : List Triple) (h : qs.length < 31) :
    pack f qs % 31 = qs.countP f := by
  induction qs with
  | nil => simp [pack]
  | cons q qs ih =>
    rw [List.length_cons] at h
    have hc : qs.countP f ≤ qs.length := List.countP_le_length
    have ht := ih (by omega)
    rw [head_digit, List.countP_cons]
    cases f q <;> simp <;> omega

theorem agreement_eq (t u : Tree) : agreement t u = commonDigits (signatureOf t) (signatureOf u) := by
  unfold agreement commonDigits signatureOf
  rw [← pack_and]
  exact (pack_count _ _ (by decide +kernel)).symm

private theorem split_signatures (l r : Tree) :
    signatureOf (.fork l r) = signatureOf l ||| signatureOf r ||| atSplit (leaves l) (leaves r) := by
  have he : resolves (.fork l r) = fun q =>
      (resolves l q || resolves r q || decide (Cross q (leaves l) (leaves r))) := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simp only [resolves, decide_eq_true_eq, Displays, hits, Bool.or_eq_true]
    split <;> grind
  unfold signatureOf atSplit
  rw [he, pack_or, pack_or]

theorem covered (t : Tree) (ht : Valid t) (ha : (leaves t).val < 32) :
    signatureOf t ∈ cover (leaves t) := by
  induction t with
  | empty => decide +kernel
  | leaf a =>
    have h : ∀ a : Taxon, (leaves (.leaf a)).val < 32 →
      signatureOf (.leaf a) ∈ cover (leaves (.leaf a)) := by decide +kernel
    exact h a ha
  | fork l r il ir =>
    rcases ht with ⟨hl, hr, hd⟩
    have both : ∀ A B : Mask, (union A B).val < 32 → A.val < 32 ∧ B.val < 32 := by decide +kernel
    rw [leaves] at ha
    obtain ⟨al, ar⟩ := both _ _ ha
    rw [split_signatures]
    exact cover_split _ _ hd ha _ (il hl al) _ (ir hr ar)

theorem read_resolution (t : Tree) (ht : Valid t) (ha : leaves t ∈ ([7,15,31] : List Mask)) :
    (Displays t (1, 2, 0) ↔ signatureOf t % 32768 = 1) ∧
    (Displays t (0, 2, 1) ↔ signatureOf t % 32768 = 32) ∧
    (Displays t (0, 1, 2) ↔ signatureOf t % 32768 = 1024) := by
  have c : ∀ A ∈ ([7,15,31] : List Mask), ∀ x ∈ cover A,
      x % 32768 = 1 ∨ x % 32768 = 32 ∨ x % 32768 = 1024 := by decide +kernel
  have lt : ∀ A ∈ ([7,15,31] : List Mask), A.val < 32 := by decide +kernel
  have h := c _ ha _ (covered _ ht (lt _ ha))
  have e : signatureOf t % 32768 =
      (resolves t (1, 2, 0)).toNat + 32 * (resolves t (0, 2, 1)).toNat +
      1024 * (resolves t (0, 1, 2)).toNat := by
    unfold signatureOf fiveList
    rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      head_digit, head_digit, head_digit]
    cases resolves t (1, 2, 0) <;> cases resolves t (0, 2, 1) <;> cases resolves t (0, 1, 2) <;>
      simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
  unfold resolves at e
  by_cases ha : Displays t (1, 2, 0) <;> by_cases hb : Displays t (0, 2, 1) <;>
    by_cases hc : Displays t (0, 1, 2) <;> simp [ha,hb,hc] at e ⊢ <;> omega

private theorem excess (f g h v : Triple → Bool) (qs : List Triple) :
    qs.countP (fun q => f q && v q) + qs.countP (fun q => g q && v q) +
      qs.countP (fun q => h q && v q) + qs.countP (fun q => f q && g q && h q) ≤
    qs.countP (fun q => v q && v q) + qs.countP (fun q => f q && g q) +
      qs.countP (fun q => f q && h q) + qs.countP (fun q => g q && h q) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.countP_cons]
    cases f q <;> cases g q <;> cases h q <;> cases v q <;>
      simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false] <;> omega

private theorem tail_pack (t : Tree) : signatureOf t >>> 15 = pack (resolves t) (fiveList.drop 3) := by
  unfold signatureOf fiveList
  rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append, head_digit, head_digit,
    head_digit, Nat.shiftRight_eq_div_pow]
  change _ / 32768 = _
  have first : (resolves t (1, 2, 0)).toNat ≤ 1 := by cases resolves t (1,2,0) <;> decide
  have second : (resolves t (0, 2, 1)).toNat ≤ 1 := by cases resolves t (0,2,1) <;> decide
  have third : (resolves t (0, 1, 2)).toNat ≤ 1 := by cases resolves t (0,1,2) <;> decide
  rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
  omega

theorem tail_bound (a b c w : Tree) :
    let x := signatureOf a >>> 15
    let y := signatureOf b >>> 15
    let z := signatureOf c >>> 15
    let t := signatureOf w >>> 15
    commonDigits x t + commonDigits y t + commonDigits z t + (x &&& y &&& z) % 31 ≤
      commonDigits t t + commonDigits x y + commonDigits x z + commonDigits y z := by
  have h : (fiveList.drop 3).length < 31 := by decide +kernel
  simp only [commonDigits, tail_pack, ← pack_and, pack_count _ _ h]
  exact excess _ _ _ _ _

end TripletStar
