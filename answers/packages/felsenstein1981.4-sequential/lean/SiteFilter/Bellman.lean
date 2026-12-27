module
public import SiteFilter.Fixed
@[expose] public noncomputable section
namespace SiteFilter
open Finset
open scoped Classical

variable {X A : Type} [Fintype X] [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem reweight (K : A → X → ℝ) (law : ∀ a, Law (K a))
    (p : A → ℝ) (hp : Law p) (f : X → ℝ) (keep : X → ℝ)
    (positive : 0 < expect p (fun a => expect (K a) keep))
    (nonneg : ∀ x, 0 ≤ keep x) (bound : ℝ)
    (component : ∀ a, 0 < expect (K a) keep →
      expect (K a) (fun x => keep x * f x) ≤ bound * expect (K a) keep) :
    expect p (fun a => expect (K a) (fun x => keep x * f x)) /
      expect p (fun a => expect (K a) keep) ≤ bound := by
  rw [div_le_iff₀ positive]
  unfold expect
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [mul_left_comm bound]
  apply mul_le_mul_of_nonneg_left _ (hp.pos a)
  by_cases h : 0 < expect (K a) keep
  · exact component a h
  have z (x : X) : K a x * keep x = 0 := by
    have n (t : X) := mul_nonneg ((law a).pos t) (nonneg t)
    exact le_antisymm ((single_le_sum (s := univ) (fun t _ => n t) (mem_univ x)).trans
      (le_of_not_gt h)) (n x)
  simp only [← mul_assoc,z,zero_mul,sum_const_zero,mul_zero,le_refl]

theorem upperPolicy (K : A → X → ℝ) (law : ∀ a, Law (K a)) (pay : List X → ℝ)
    (policy : ℕ → List X → A → ℝ) (hp : ∀ n s, Law (policy n s))
    (n : ℕ) (s : List X) :
    play K pay policy n s ≤ value K pay n s := by
  induction n generalizing s with
  | zero => simp [play,value]
  | succ n ih =>
    rw [play,value]
    apply le_trans _ (fixed (hp n s) _).le
    apply smaller (hp n s)
    intro a
    apply le_trans (smaller (law a) (fun x => ih (x::s)))
    exact le_sup' (fun a => expect (K a) (fun x => value K pay n (x::s))) (mem_univ a)

theorem optimalPolicy (K : A → X → ℝ) (pay : List X → ℝ) :
    ∃ choice : ℕ → List X → A, ∀ n s,
      play K pay (fun t l a => if a = choice t l then 1 else 0) n s = value K pay n s := by
  let f := fun (n : ℕ) (s : List X) a => expect (K a) (fun x => value K pay n (x::s))
  have ex (n : ℕ) (s : List X) : ∃ a : A, f n s a = worst (f n s) := by
    obtain ⟨a,_,h⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty (f n s)
    exact ⟨a,h.symm⟩
  let choice n s := Classical.choose (ex n s)
  refine ⟨choice,?_⟩
  intro n
  induction n with
  | zero => intro s; simp [play,value]
  | succ n ih =>
    intro s
    rw [play,value]
    simp only [ih]
    have h := Classical.choose_spec (ex n s)
    change f n s (choice n s) = worst (f n s) at h
    unfold f at h
    simpa [expect,ite_mul] using h

end SiteFilter
