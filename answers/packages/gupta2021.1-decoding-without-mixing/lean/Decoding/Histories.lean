module
public import Decoding.BlockLaw

@[expose] public noncomputable section

namespace Decoding
open Modes

private lemma mean_cons {A : Type} (a : A) (w : ℝ) (d : Dist A) (f : A → ℝ) :
    mean ((a,w) :: d) f = w * f a + mean d f := by
  simp [mean]

private lemma mean_add_mul {A : Type} (d : Dist A) (f g : A → ℝ) (w : ℝ) :
    mean d (fun x => w * f x + g x) = w * mean d f + mean d g := by
  induction d with
  | nil => simp [mean]
  | cons a d ih =>
    obtain ⟨x,t⟩ := a
    rw [mean_cons, mean_cons, mean_cons, ih]
    ring

private lemma exchange_mean {A B : Type} (d : Dist A) (e : Dist B) (f : A → B → ℝ) :
    mean d (fun a => mean e (f a)) = mean e (fun b => mean d (fun a => f a b)) := by
  induction d with
  | nil => simp [mean]
  | cons a d ih =>
    obtain ⟨x,t⟩ := a
    simp only [mean_cons,ih]
    rw [mean_add_mul]

/-- The law of the emitted trace is a mixture over consecutive mode histories. -/
theorem traceMixture (b m : ℕ) (δ : ℝ) (start : Bool) (f : List (Fin b → Bool) → ℝ) :
    mean (traceLaw b δ m start) f =
      mean (modeHistory δ m start) (fun zs => mean (fixedTrace b zs) f) := by
  induction m generalizing start f with
  | zero => simp [traceLaw, modeHistory, fixedTrace, mean_atom]
  | succ m ih =>
    rw [traceLaw, modeHistory, mean_bind, mean_bind]
    congr 1
    funext z
    simp only [mean_bind, mean_atom, ih, fixedTrace]
    exact exchange_mean _ _ (fun x zs => mean (fixedTrace b zs) (fun ys => f (x :: ys)))

theorem markovExact (b m : ℕ) (δ : ℝ) (start : Bool) (blocks : 1 ≤ b) :
    mass (traceLaw b δ m start) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) =
      mean (modeHistory δ m start) (fun zs => blockWin zs ^ b) := by
  unfold mass
  rw [traceMixture]
  congr 1
  funext zs
  exact exactSuccess b zs blocks

private lemma history_le (m : ℕ) (δ : ℝ) (start : Bool) (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (r : ℝ) (f : List Bool → ℝ) (h : ∀ zs, zs.length = m → r ≤ f zs) :
    r ≤ mean (modeHistory δ m start) f := by
  induction m generalizing start f with
  | zero => rw [modeHistory,mean_atom]; exact h [] rfl
  | succ m ih =>
    simp only [modeHistory,mean_bind,mean_atom,mean_step]
    have hs (z : Bool) := ih z (fun zs => f (z :: zs))
      (fun zs hz => h _ (by simp [hz]))
    exact le_trans (by ring_nf; exact le_refl _ : r ≤ (1-δ)*r + δ*r)
      (add_le_add (mul_le_mul_of_nonneg_left (hs start) (by linarith))
        (mul_le_mul_of_nonneg_left (hs (!start)) hδ))

theorem markovUniform (b m : ℕ) (δ : ℝ) (start : Bool) (blocks : 1 ≤ b)
    (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    1 - (b : ℝ) * (4801/4900 : ℝ)^m ≤ mass (traceLaw b δ m start) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  rw [markovExact _ _ _ _ blocks]
  apply history_le m δ start hδ h1
  intro zs hzs
  rw [← exactSuccess _ _ blocks, ← hzs]
  exact conditionalSuccess _ _ blocks

theorem detailedBalance (b : ℕ) (δ : ℝ) (z y : Bool) (x u : Fin b → Bool) :
    (1/2) * mass (blockLaw b z) (· = x) * mass (step δ z) (· = y) *
      mass (blockLaw b y) (· = u) =
    (1/2) * mass (blockLaw b y) (· = u) * mass (step δ y) (· = z) *
      mass (blockLaw b z) (· = x) := by
  have h : mass (step δ z) (· = y) = mass (step δ y) (· = z) := by
    cases z <;> cases y <;> simp [mass,mean_step]
  rw [h]
  ring

private lemma history_step (δ : ℝ) (z y : Bool) (zs : List Bool) :
    mass (modeHistory δ (zs.length+1) z) (· = y :: zs) =
    (if z = y then 1-δ else δ) * mass (modeHistory δ zs.length y) (· = zs) := by
  have h0 (d : Dist (List Bool)) : mean d (fun _ => 0) = 0 := by simp [mean]
  cases z <;> cases y <;>
    simp [mass,modeHistory,mean_bind,mean_atom,mean_step,h0] <;>
    left <;> congr 1 <;> funext xs <;> split_ifs <;> rfl

private lemma history_run (δ : ℝ) (z : Bool) (m : ℕ) (zs : List Bool) :
    mass (modeHistory δ (List.replicate m z ++ zs).length z) (· = List.replicate m z ++ zs) =
      (1-δ)^m * mass (modeHistory δ zs.length z) (· = zs) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, List.length_cons, history_step, ih,
      ite_eq_left rfl, pow_succ]
    ring

private lemma history_flip (δ : ℝ) (z : Bool) (m : ℕ) (zs : List Bool) (hm : 1 ≤ m) :
    mass (modeHistory δ (List.replicate m z ++ zs).length (!z)) (· = List.replicate m z ++ zs) =
      δ * (1-δ)^(m-1) * mass (modeHistory δ zs.length z) (· = zs) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [hk, List.replicate_succ, List.cons_append, List.length_cons, history_step, history_run,
    ite_eq_right (by cases z <;> decide)]
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one]
  ring

theorem pulseProbability (s : ℕ) (δ : ℝ) (hs : 1 ≤ s) :
    mass (modeHistory δ (20*s) false) (· = pulseModes s) = δ^2 * (1-δ)^(20*s-2) := by
  conv_lhs => rw [← (pulseModesIndex s).1, pulseModes, List.append_assoc, history_run]
  have last := history_flip δ false (5*s) [] (by omega)
  have middle := history_flip δ true (10*s) (List.replicate (5*s) false) (by omega)
  rw [List.append_nil, Bool.not_false] at last
  rw [Bool.not_true] at middle
  rw [middle,last]
  rw [show mass (modeHistory δ ([] : List Bool).length false) (· = ([] : List Bool)) = 1 by
      simp [modeHistory,mass,mean_atom]]
  rw [show 20*s-2 = 5*s+(10*s-1)+(5*s-1) by omega, pow_add, pow_add]
  ring

end Decoding
