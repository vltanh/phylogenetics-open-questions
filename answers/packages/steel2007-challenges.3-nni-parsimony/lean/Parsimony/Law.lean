module
public import Parsimony.Defs
@[expose] public noncomputable section
namespace Parsimony
open scoped Classical
open Finset

variable {α β : Type}

def E (xs : Law α) (f : α → ℝ) := (xs.map fun y => f y.1 * y.2).sum

theorem E_map (xs : Law α) (g : α → β) (f : β → ℝ) :
    E (xs.map fun x => (g x.1, x.2)) f = E xs (fun x => f (g x)) := by
  simp [E, Function.comp_def]

theorem E_mul (xs : Law α) (f : α → ℝ) (c : ℝ) :
    E xs (fun x => c * f x) = c * E xs f := by
  induction xs with
  | nil => simp [E]
  | cons x xs ih => simp only [E, List.map_cons, List.sum_cons] at *; rw [ih]; ring

theorem E_add (xs : Law α) (f g : α → ℝ) :
    E xs (fun x => f x + g x) = E xs f + E xs g := by
  induction xs with
  | nil => simp [E]
  | cons x xs ih => simp only [E, List.map_cons, List.sum_cons] at *; rw [ih]; ring

theorem E_bind (xs : Law α) (g : α → Law β) (f : β → ℝ) :
    E (bindLaw xs g) f = E xs (fun x => E (g x) f) := by
  have scale (ys : Law β) (c : ℝ) :
      E (ys.map fun x => (x.1,c*x.2)) f = E ys f * c := by
    induction ys with
    | nil => simp [E]
    | cons y ys ih => simp only [E, List.map_cons, List.sum_cons] at *; rw [ih]; ring
  induction xs with
  | nil => simp [E, bindLaw]
  | cons x xs ih =>
    have h := scale (g x.1) x.2
    simp only [E, bindLaw, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at *
    rw [h, ih]

theorem E_flip (p : ℝ) (b : Bool) (f : Bool → ℝ) :
    E (flip p b) f = f b * (1-p) + f (!b) * p := by simp [E,flip]

theorem mass_eq (xs : Law α) (g : α → Bool) :
    mass xs g = E xs (fun x => if g x then 1 else 0) := by
  simp [mass, E, ite_mul]

def Positive (xs : Law α) := ∀ f : α → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ E xs f

theorem Positive.map {xs : Law α} (h : Positive xs) (g : α → β) :
    Positive (xs.map fun x => (g x.1,x.2)) := by
  intro f hf
  rw [E_map]
  exact h _ (fun x => hf _)

theorem Positive.bind {xs : Law α} (h : Positive xs) {g : α → Law β}
    (hg : ∀ x, Positive (g x)) : Positive (bindLaw xs g) := by
  intro f hf
  rw [E_bind]
  exact h _ fun x => hg x _ hf

theorem Positive.mono {xs : Law α} (h : Positive xs) {f g : α → ℝ}
    (hle : ∀ x, f x ≤ g x) : E xs f ≤ E xs g := by
  have p := h (fun x => g x + -1 * f x) (by intro x; linarith [hle x])
  rw [E_add, E_mul] at p
  linarith

theorem pos_flip {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (b : Bool) :
    Positive (flip p b) := by
  intro f hf
  rw [E_flip]
  exact add_nonneg (mul_nonneg (hf _) (by linarith)) (mul_nonneg (hf _) hp)

theorem pos_outcome {t : Fringe} (h : within 0 (1/2) t) (b : Bool) :
    Positive (outcome t b) := by
  induction t generalizing b with
  | tip p => rw [outcome]; exact (pos_flip h.1 h.2 b).map single
  | fork p t u ih jh =>
    rw [outcome]
    exact (pos_flip h.1 h.2.1 b).bind fun z =>
      (ih h.2.2.1 z).bind fun x => (jh h.2.2.2 z).map (combine x)

theorem pos_site {v : EdgeView} (h : bounded v 0 (1/2)) : Positive (site v) := by
  obtain ⟨h₁,h₂,ha,hb,hc,hd⟩ := h
  exact (pos_flip h₁ h₂ false).bind fun r =>
    (pos_outcome ha false).bind fun a => (pos_outcome hb false).bind fun b =>
      (pos_outcome hc r).bind fun c =>
        (pos_outcome hd r).map (fun d => quartet a c b d - quartet a b c d)

theorem pos_alignment {v : EdgeView} (h : bounded v 0 (1/2)) (m : ℕ) :
    Positive (alignment v m) := by
  induction m with
  | zero => intro f hf; simpa [alignment, E] using hf 0
  | succ m ih =>
    rw [alignment]
    exact ih.bind fun s => (pos_site h).map (fun d => s+d)

theorem weaken {t : Fringe} {l P : ℝ} (ht : within l P t) (hl : 0 ≤ l)
    (hP : P ≤ 1/2) : within 0 (1/2) t := by
  induction t with
  | tip => exact ⟨hl.trans ht.1,ht.2.trans hP⟩
  | fork _ _ _ ih jh =>
    exact ⟨hl.trans ht.1,ht.2.1.trans hP,ih ht.2.2.1,jh ht.2.2.2⟩

theorem valid {v : EdgeView} {l P : ℝ} (hv : bounded v l P) (hl : 0 ≤ l)
    (hP : P ≤ 1/2) : bounded v 0 (1/2) := by
  obtain ⟨h₁,h₂,ha,hb,hc,hd⟩ := hv
  exact ⟨hl.trans h₁,h₂.trans hP,weaken ha hl hP,weaken hb hl hP,
    weaken hc hl hP,weaken hd hl hP⟩

end Parsimony
