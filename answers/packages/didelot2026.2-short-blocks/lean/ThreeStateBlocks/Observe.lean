module

public import ThreeStateBlocks.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Matrix

namespace ThreeStateBlocks

variable {K : Type*} [Field K] {n : ℕ} {m : ℕ}

lemma observeNil (pi : Vec K n) (P : Mat K n) (p : Vec K n) :
    observe pi P p [] = prob pi P p [] := by
  simp [observe, forecast, prob]

lemma observeStep (pi : Vec K n) (P : Mat K n) (p : Vec K n)
    (x : Option K) (xs : List (Option K)) :
    observe pi P p (x::xs) =
      bitProbe x false * observe (advance P p pi false) P p xs +
      bitProbe x true * observe (advance P p pi true) P p xs := by
  have he (i : Fin n) :
      testRow p x i = bitProbe x false * density p false i + bitProbe x true * density p true i := by
    cases x <;> simp [testRow, density, bitProbe]
    ring
  unfold observe advance
  simp only [sum_mul]
  rw [sum_comm (s := univ) (f := fun j i => pi i * density p false i * P i j * forecast P p xs j),
    sum_comm (s := univ) (f := fun j i => pi i * density p true i * P i j * forecast P p xs j)]
  simp only [forecast, Matrix.mulVec, dotProduct, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [he]
  ring

lemma probCons (pi : Vec K n) (P : Mat K n) (p : Vec K n) (y : Bool) (ys : List Bool) :
    prob pi P p (y::ys) = prob (advance P p pi y) P p ys := rfl

lemma probMarginal (pi : Vec K n) (P : Mat K n) (p : Vec K n)
    (hP : unitRows P) (ys : List Bool) :
    prob pi P p (ys ++ [false]) + prob pi P p (ys ++ [true]) = prob pi P p ys := by
  unfold unitRows at hP
  simp only [prob, List.foldl_append, List.foldl_cons, List.foldl_nil, advance]
  rw [sum_comm, sum_comm (f := fun j i =>
    ys.foldl (advance P p) pi i * density p true i * P i j)]
  simp only [← mul_sum, hP, mul_one, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [density]
  ring

lemma prefixLaw (pi : Vec K n) (P : Mat K n) (p : Vec K n)
    (rho : Vec K m) (Q : Mat K m) (q : Vec K m)
    (hP : unitRows P) (hQ : unitRows Q) (k : ℕ)
    (he : ∀ ys : List Bool, ys.length = k → prob pi P p ys = prob rho Q q ys)
    (ys : List Bool) (hl : ys.length ≤ k) : prob pi P p ys = prob rho Q q ys := by
  induction k generalizing ys with
  | zero => exact he ys (by omega)
  | succ k ih =>
    by_cases h : ys.length = k+1
    · exact he ys h
    apply ih _ ys (by omega)
    intro zs len
    rw [← probMarginal pi P p hP, ← probMarginal rho Q q hQ, he _ (by simp [len]), he _ (by simp [len])]

lemma sameProbes (pi : Vec K n) (P : Mat K n) (p : Vec K n)
    (rho : Vec K m) (Q : Mat K m) (q : Vec K m) (xs : List (Option K))
    (he : ∀ ys : List Bool, ys.length = xs.length → prob pi P p ys = prob rho Q q ys) :
    observe pi P p xs = observe rho Q q xs := by
  induction xs generalizing pi rho with
  | nil => rw [observeNil, observeNil, he _ rfl]
  | cons x xs ih =>
    have step (y : Bool) : observe (advance P p pi y) P p xs =
        observe (advance Q q rho y) Q q xs := by
      apply ih
      intro ys hl
      exact he (y::ys) (by simp [hl])
    rw [observeStep, observeStep rho, step, step]

/-- `lem:observe` A fixed word law determines all shorter products of shifted or skipped bits. -/
theorem observable (pi : Vec K n) (P : Mat K n) (p : Vec K n)
    (rho : Vec K m) (Q : Mat K m) (q : Vec K m)
    (hP : unitRows P) (hQ : unitRows Q) (k : ℕ)
    (he : ∀ ys : List Bool, ys.length = k → prob pi P p ys = prob rho Q q ys)
    (xs : List (Option K)) (hl : xs.length ≤ k) :
    observe pi P p xs = observe rho Q q xs :=
  sameProbes pi P p rho Q q xs fun ys hy =>
    prefixLaw pi P p rho Q q hP hQ k he ys (hy ▸ hl)

lemma selectBit (pi : Vec K n) (P : Mat K n) (p : Vec K n)
    (u : K) (xs : List (Option K)) (y : Bool) :
    observe (advance P p pi y) P p xs =
      if y then observe pi P p (some u::xs) + u * observe pi P p (none::xs)
      else (1-u) * observe pi P p (none::xs) - observe pi P p (some u::xs) := by
  cases y <;> simp [observeStep, bitProbe] <;> ring

/-- `lem:observe` Products of centred and skipped bits determine the entire word law. -/
theorem fromProbes (pi : Vec K n) (P : Mat K n) (p : Vec K n)
    (rho : Vec K m) (Q : Mat K m) (q : Vec K m) (u : K)
    (ys : List Bool)
    (he : ∀ bs : List Bool, bs.length = ys.length →
      let xs := bs.map fun b => if b then some u else none
      observe pi P p xs = observe rho Q q xs) :
    prob pi P p ys = prob rho Q q ys := by
  induction ys generalizing pi rho with
  | nil => rw [← observeNil, ← observeNil]; exact he [] rfl
  | cons y ys ih =>
    rw [probCons, probCons rho]
    apply ih
    intro bs hl
    dsimp
    rw [selectBit pi P p u, selectBit rho Q q u]
    have ht := he (true::bs) (by simp [hl])
    have hf := he (false::bs) (by simp [hl])
    simp at ht hf
    rw [ht, hf]

end ThreeStateBlocks
