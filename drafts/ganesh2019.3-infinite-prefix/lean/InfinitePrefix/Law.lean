import Mathlib

/-! Finite coin trees.  Every law below is a literal finite experiment, with independent
fresh draws represented by `bind`.  No measure-theoretic or asymptotic bridge is assumed. -/
noncomputable section

namespace InfinitePrefix

inductive Law (α : Type) where
  | atom : α → Law α
  | coin : ℝ → Law α → Law α → Law α

namespace Law
variable {α β γ : Type}

def expect : Law α → (α → ℝ) → ℝ
  | .atom x, f => f x
  | .coin p a b, f => (1-p) * expect a f + p * expect b f

def Valid : Law α → Prop
  | .atom _ => True
  | .coin p a b => 0 ≤ p ∧ p ≤ 1 ∧ Valid a ∧ Valid b

def Holds : Law α → (α → Prop) → Prop
  | .atom x, P => P x
  | .coin _ a b, P => Holds a P ∧ Holds b P

def bind : Law α → (α → Law β) → Law β
  | .atom x, k => k x
  | .coin p a b, k => .coin p (bind a k) (bind b k)

def map (f : α → β) (d : Law α) : Law β := bind d (fun x => .atom (f x))

@[simp] theorem expect_atom (x : α) (f : α → ℝ) :
    expect (.atom x) f = f x := rfl
@[simp] theorem expect_coin (p : ℝ) (a b : Law α) (f : α → ℝ) :
    expect (.coin p a b) f = (1-p)*expect a f + p*expect b f := rfl

@[simp] theorem expect_bind (d : Law α) (k : α → Law β) (f : β → ℝ) :
    expect (bind d k) f = expect d (fun x => expect (k x) f) := by
  induction d with
  | atom x => rfl
  | coin p a b ha hb => simp only [bind, expect, ha, hb]

@[simp] theorem expect_map (d : Law α) (g : α → β) (f : β → ℝ) :
    expect (map g d) f = expect d (fun x => f (g x)) := by
  simp [map]

theorem holds_mono (d : Law α) {P Q : α → Prop}
    (h : Holds d P) (hpq : ∀ x, P x → Q x) : Holds d Q := by
  induction d with
  | atom x => exact hpq x h
  | coin p a b ha hb => exact ⟨ha h.1, hb h.2⟩

theorem holds_and (d : Law α) {P Q : α → Prop}
    (hp : Holds d P) (hq : Holds d Q) : Holds d (fun x => P x ∧ Q x) := by
  induction d with
  | atom x => exact ⟨hp, hq⟩
  | coin p a b ha hb => exact ⟨ha hp.1 hq.1, hb hp.2 hq.2⟩

theorem holds_all (d : Law α) {P : α → Prop} (h : ∀ x, P x) : Holds d P := by
  induction d with
  | atom x => exact h x
  | coin p a b ha hb => exact ⟨ha, hb⟩

theorem holds_bind (d : Law α) (k : α → Law β) {P : β → Prop}
    (h : Holds d (fun x => Holds (k x) P)) : Holds (bind d k) P := by
  induction d with
  | atom x => exact h
  | coin p a b ha hb => exact ⟨ha h.1, hb h.2⟩

theorem holds_map (d : Law α) (g : α → β) {P : β → Prop}
    (h : Holds d (fun x => P (g x))) : Holds (map g d) P := by
  exact holds_bind d _ h

theorem valid_bind (d : Law α) (k : α → Law β) (hd : Valid d)
    (hk : Holds d (fun x => Valid (k x))) : Valid (bind d k) := by
  induction d with
  | atom x => exact hk
  | coin p a b ha hb => exact ⟨hd.1,hd.2.1,ha hd.2.2.1 hk.1,hb hd.2.2.2 hk.2⟩

theorem valid_map (d : Law α) (g : α → β) (hd : Valid d) : Valid (map g d) := by
  exact valid_bind d _ hd (holds_all d (by intro x; trivial))

theorem expect_const (d : Law α) (c : ℝ) : expect d (fun _ => c) = c := by
  induction d with
  | atom x => rfl
  | coin p a b ha hb => simp only [expect, ha, hb]; ring

theorem expect_add (d : Law α) (f g : α → ℝ) :
    expect d (fun x => f x + g x) = expect d f + expect d g := by
  induction d with
  | atom x => rfl
  | coin p a b ha hb => simp only [expect, ha, hb]; ring

theorem expect_mul (d : Law α) (c : ℝ) (f : α → ℝ) :
    expect d (fun x => c * f x) = c * expect d f := by
  induction d with
  | atom x => rfl
  | coin p a b ha hb => simp only [expect, ha, hb]; ring

theorem expect_sub (d : Law α) (f g : α → ℝ) :
    expect d (fun x => f x - g x) = expect d f - expect d g := by
  induction d with
  | atom x => rfl
  | coin p a b ha hb => simp only [expect, ha, hb]; ring

theorem expect_eq (d : Law α) {f g : α → ℝ}
    (h : Holds d (fun x => f x = g x)) : expect d f = expect d g := by
  induction d with
  | atom x => exact h
  | coin p a b ha hb => simp only [expect, ha h.1, hb h.2]

theorem expect_mono (d : Law α) (hd : Valid d) {f g : α → ℝ}
    (h : Holds d (fun x => f x ≤ g x)) : expect d f ≤ expect d g := by
  induction d with
  | atom x => exact h
  | coin p a b ha hb =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ha hd.2.2.1 h.1) (by linarith [hd.2.1]))
      (mul_le_mul_of_nonneg_left (hb hd.2.2.2 h.2) hd.1)

theorem expect_nonneg (d : Law α) (hd : Valid d) {f : α → ℝ}
    (h : Holds d (fun x => 0 ≤ f x)) : 0 ≤ expect d f := by
  have hm := expect_mono d hd h
  simpa only [expect_const] using hm

theorem expect_finset_sum (d : Law α) {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    expect d (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expect_const]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, expect_add, ih]

theorem bind_assoc (d : Law α) (k : α → Law β) (l : β → Law γ) :
    bind (bind d k) l = bind d (fun x => bind (k x) l) := by
  induction d with
  | atom x => rfl
  | coin p a b ha hb => simp only [bind, ha, hb]

theorem expect_comm (d : Law α) (e : Law β) (f : α → β → ℝ) :
    expect d (fun x => expect e (f x)) = expect e (fun y => expect d (fun x => f x y)) := by
  induction d with
  | atom x => rfl
  | coin p a b ha hb =>
    simp only [expect, ha, hb, expect_add, expect_mul]

def prob (d : Law α) (P : α → Prop) [DecidablePred P] : ℝ :=
  expect d (fun x => if P x then 1 else 0)

end Law
end InfinitePrefix

namespace InfinitePrefix.Law
variable {α : Type}

def Selects (d : Law α) (q : ℝ) (x : α) : Prop :=
  ∀ f : α → ℝ, (∀ y, 0 ≤ f y) → q*f x ≤ expect d f

theorem select_two (d : Law α) (x : α) (q : ℝ) (hd : Valid d) (hq : 0 ≤ q)
    (hs : Selects d q x) (F : α → α → ℝ) (hF : ∀ a b, 0 ≤ F a b) :
    q^2*F x x ≤ expect d (fun a => expect d (F a)) := by
  have hinner := hs (F x) (hF x)
  have houter := hs (fun a => expect d (F a))
    (fun a => expect_nonneg d hd (holds_all d (hF a)))
  calc
    _ = q*(q*F x x) := by ring
    _ ≤ q*expect d (F x) := mul_le_mul_of_nonneg_left hinner hq
    _ ≤ _ := houter

theorem select_four (d : Law α) (x : α) (q : ℝ) (hd : Valid d) (hq : 0 ≤ q)
    (hs : Selects d q x) (F : α → α → α → α → ℝ)
    (hF : ∀ a b c e, 0 ≤ F a b c e) :
    q^4*F x x x x ≤ expect d (fun a => expect d (fun b =>
      expect d (fun c => expect d (F a b c)))) := by
  have hinner := select_two d x q hd hq hs (F x x) (hF x x)
  have houter := select_two d x q hd hq hs
    (fun a b => expect d (fun c => expect d (F a b c)))
    (fun a b => expect_nonneg d hd (holds_all d (fun c =>
      expect_nonneg d hd (holds_all d (hF a b c)))))
  calc
    _ = q^2*(q^2*F x x x x) := by ring
    _ ≤ q^2*expect d (fun c => expect d (F x x c)) :=
      mul_le_mul_of_nonneg_left hinner (sq_nonneg q)
    _ ≤ _ := houter

end InfinitePrefix.Law
