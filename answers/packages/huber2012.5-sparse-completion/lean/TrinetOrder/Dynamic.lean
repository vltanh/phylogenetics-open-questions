module
public import TrinetOrder.Construction
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TrinetOrder
open Finset
open scoped Classical

variable {A C T I : Type*}

theorem route (q : Charge A C T) (a : A) (b : C) :
    q.node (q.left a) (q.right b) = q.localCost + q.payL a + q.payR b := by
  have h := q.cap
  by_cases l : q.nl < 2
  · rw [q.smallL l a]
    by_cases r : q.nr < 2
    · rw [q.smallR r b]
      simp [Charge.localCost,Charge.payL,Charge.payR,l,r,l.not_ge,r.not_ge]
    · simp [Charge.localCost,Charge.payL,Charge.payR,l,r,l.not_ge,le_of_not_gt r]
  · have r : q.nr < 2 := by omega
    rw [q.smallR r b]
    simp [Charge.localCost,Charge.payL,Charge.payR,l,r.not_ge,le_of_not_gt l]

theorem decompose (s : Finset I) (q : I → Charge A C T) (a : A) (b : C) :
    ∑ i ∈ s, (q i).node ((q i).left a) ((q i).right b) =
      (∑ i ∈ s, (q i).localCost) + (∑ i ∈ s, (q i).payL a) +
      ∑ i ∈ s, (q i).payR b := by
  simp only [route, sum_add_distrib]

theorem combine (f : A → ℕ) (g : C → ℕ) (w u v k l : ℕ)
    (h : Exact f u k) (j : Exact g v l) :
    Exact (fun p : A × C => w + f p.1 + g p.2) (w+u+v) (k*l) := by
  obtain ⟨hf, ⟨⟨a,ha⟩⟩, kf⟩ := h
  obtain ⟨hg, ⟨⟨b,hb⟩⟩, kg⟩ := j
  have parts (p : A × C) (e : w + f p.1 + g p.2 = w+u+v) :
      f p.1 = u ∧ g p.2 = v := by
    have := hf p.1
    have := hg p.2
    omega
  refine ⟨fun p => Nat.add_le_add (Nat.add_le_add_left (hf _) _) (hg _),
    ⟨⟨(a,b),by simp [ha,hb]⟩⟩,?_⟩
  let e : Winners (fun p : A × C => w + f p.1 + g p.2) (w+u+v) ≃
      Winners f u × Winners g v :=
    { toFun := fun p => (⟨p.val.1,(parts _ p.property).1⟩,⟨p.val.2,(parts _ p.property).2⟩)
      invFun := fun p => ⟨(p.1.val,p.2.val), by simp [p.1.property,p.2.property]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, kf, kg]

theorem alternatives [Fintype I] {D : I → Type*} [∀ i, Finite (D i)]
    (f : ∀ i, D i → ℕ) (v k : I → ℕ) (h : ∀ i, Exact (f i) (v i) (k i))
    (w : ℕ) (lb : ∀ i, w ≤ v i) (hit : ∃ i, w = v i) :
    Exact (fun a : Σ i, D i => f a.1 a.2) w (∑ i, if v i = w then k i else 0) := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨a,ha⟩ := (h i).2.1.some
  refine ⟨fun p => (lb p.1).trans ((h p.1).1 p.2),⟨⟨⟨i,a⟩,ha.trans hi.symm⟩⟩,?_⟩
  let e : Winners (fun a : Σ i, D i => f a.1 a.2) w ≃
      Σ i, {x // f i x = w} :=
    { toFun := fun p => ⟨p.val.1,p.val.2,p.property⟩
      invFun := fun p => ⟨⟨p.1,p.2.val⟩,p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_sigma]
  apply sum_congr rfl
  intro j _
  split
  next eq => rw [← eq]; exact (h j).2.2
  next ne =>
    have : IsEmpty {x // f j x = w} :=
      ⟨fun x => ne (le_antisymm ((h j).1 x.val |>.trans x.property.le) (lb j))⟩
    exact Nat.card_of_isEmpty

theorem cut (x y : Bool) (z : Option Bool) (w cost : ℕ)
    (forced : cost < w → together x y z) :
    cutCost x y z w ≤ 2 * cost := by
  cases x <;> cases y <;> rcases z with _ | (_|_) <;>
    simp [together,cutCost] at * <;> omega

theorem prune (s : Finset I) (bill loss : I → ℕ) (bound best : ℕ)
    (budget : bound ≤ ∑ i ∈ s, bill i)
    (valid : ∀ i ∈ s, bill i ≤ 2 * loss i)
    (large : 2 * best < bound) :
    best < ∑ i ∈ s, loss i := by
  have h := sum_le_sum valid
  rw [← mul_sum] at h
  omega

end TrinetOrder
