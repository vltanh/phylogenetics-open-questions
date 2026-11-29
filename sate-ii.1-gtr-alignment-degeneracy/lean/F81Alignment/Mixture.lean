module
public import F81Alignment.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
@[expose] public section
noncomputable section
namespace F81Alignment
inductive Mix (α : Type) where
  | pure : α → Mix α
  | choice : ℝ → Mix α → Mix α → Mix α
namespace Mix
variable {α β : Type}
def Valid : Mix α → Prop
  | .pure _ => True
  | .choice p l r => 0 ≤ p ∧ p ≤ 1 ∧ l.Valid ∧ r.Valid

def All (P : α → Prop) : Mix α → Prop
  | .pure x => P x
  | .choice _ l r => l.All P ∧ r.All P

def mean (f : α → ℝ) : Mix α → ℝ
  | .pure x => f x
  | .choice p l r => p * l.mean f + (1 - p) * r.mean f

def bind (m : Mix α) (f : α → Mix β) : Mix β :=
  match m with
  | .pure x => f x
  | .choice p l r => .choice p (l.bind f) (r.bind f)

theorem all_mono {P Q : α → Prop} {m : Mix α} (h : m.All P)
    (hPQ : ∀ x, P x → Q x) : m.All Q := by
  induction m with
  | pure x => exact hPQ x h
  | choice p l r il ir => exact ⟨il h.1, ir h.2⟩

theorem valid_bind {m : Mix α} {f : α → Mix β} (hm : m.Valid)
    (hf : m.All (fun x => (f x).Valid)) : (m.bind f).Valid := by
  induction m with
  | pure x => exact hf
  | choice p l r il ir => exact ⟨hm.1, hm.2.1, il hm.2.2.1 hf.1, ir hm.2.2.2 hf.2⟩

theorem all_bind {m : Mix α} {f : α → Mix β} {P : β → Prop}
    (h : m.All (fun x => (f x).All P)) : (m.bind f).All P := by
  induction m with
  | pure x => exact h
  | choice p l r il ir => exact ⟨il h.1, ir h.2⟩

theorem mean_bind (m : Mix α) (f : α → Mix β) (g : β → ℝ) :
    (m.bind f).mean g = m.mean (fun x => (f x).mean g) := by
  induction m with
  | pure x => rfl
  | choice p l r il ir => simp only [bind, mean, il, ir]

theorem mean_congr (m : Mix α) {f g : α → ℝ} (h : m.All (fun x => f x = g x)) :
    m.mean f = m.mean g := by
  induction m with
  | pure x => exact h
  | choice p l r il ir => simp only [mean, il h.1, ir h.2]

theorem mean_const (m : Mix α) (c : ℝ) : m.mean (fun _ => c) = c := by
  induction m with
  | pure x => rfl
  | choice p l r il ir => simp only [mean, il, ir]; ring

theorem mean_add (m : Mix α) (f g : α → ℝ) :
    m.mean (fun x => f x + g x) = m.mean f + m.mean g := by
  induction m with
  | pure x => rfl
  | choice p l r il ir => simp only [mean, il, ir]; ring

theorem mean_mul_left (m : Mix α) (c : ℝ) (f : α → ℝ) :
    m.mean (fun x => c * f x) = c * m.mean f := by
  induction m with
  | pure x => rfl
  | choice p l r il ir => simp only [mean, il, ir]; ring

theorem mean_mul_right (m : Mix α) (f : α → ℝ) (c : ℝ) :
    m.mean (fun x => f x * c) = m.mean f * c := by
  simpa only [mul_comm] using mean_mul_left m c f

theorem mean_sum {ι : Type} (s : Finset ι) (m : Mix α) (f : ι → α → ℝ) :
    m.mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m.mean (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [mean_const]
  | cons a s ha ih => simp only [Finset.sum_cons, mean_add, ih]

theorem mean_le {m : Mix α} {f : α → ℝ} {c : ℝ}
    (hm : m.Valid) (hf : m.All (fun x => f x ≤ c)) : m.mean f ≤ c := by
  induction m with
  | pure x => exact hf
  | choice p l r il ir =>
      have hl := il hm.2.2.1 hf.1
      have hr := ir hm.2.2.2 hf.2
      dsimp [mean]
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) hm.1,
        mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hm.2.1)]

theorem mean_nonneg {m : Mix α} {f : α → ℝ}
    (hm : m.Valid) (hf : m.All (fun x => 0 ≤ f x)) : 0 ≤ m.mean f := by
  induction m with
  | pure x => exact hf
  | choice p l r il ir =>
      exact add_nonneg (mul_nonneg hm.1 (il hm.2.2.1 hf.1))
        (mul_nonneg (sub_nonneg.mpr hm.2.1) (ir hm.2.2.2 hf.2))
end Mix
end F81Alignment
