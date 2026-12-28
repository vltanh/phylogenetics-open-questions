module

public import NetworkNodalBounds.Rails

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace NetworkNodalBoundsChallenge

open Network
namespace Family
variable {n : ℕ} (p : Fin n ≃ Fin n) {x y z : FamilyVertex n} {i j : Fin n}


theorem two {n : ℕ} {a b : FamilyVertex n} (ne : a ≠ b) (f : FamilyVertex n → Bool)
    (h : ∀ x, f x = true ↔ x = a ∨ x = b) :
    (univ.filter (fun x => f x = true)).card = 2 := by
  have e : univ.filter (fun x => f x = true) = {a,b} := by ext x; simp [h]
  rw [e,card_pair ne]

theorem one {n : ℕ} {a : FamilyVertex n} (f : FamilyVertex n → Bool)
    (h : ∀ x, f x = true ↔ x = a) :
    (univ.filter (fun x => f x = true)).card = 1 := by
  have e : univ.filter (fun x => f x = true) = {a} := by ext x; simp [h]
  rw [e,card_singleton]

theorem zero {n : ℕ} (f : FamilyVertex n → Bool) (h : ∀ x, f x ≠ true) :
    (univ.filter (fun x => f x = true)).card = 0 := by
  simp [h]

@[simp] theorem ir : (familyNetwork p).inDegree (root n) = 0 :=
  zero (fun x => familyArc x (root n)) in_root

@[simp] theorem ia (k : St n) : (familyNetwork p).inDegree (A k) = 1 :=
  one (fun x => familyArc x (A k)) (in_A k)

@[simp] theorem ib (k : St n) : (familyNetwork p).inDegree (B k) = 1 :=
  one (fun x => familyArc x (B k)) (in_B k)

@[simp] theorem ih (k : St n) : (familyNetwork p).inDegree (H k) = 2 :=
  two (by simp [A,B]) (fun x => familyArc x (H k)) (in_H k)

theorem it (hn : 3 ≤ n) (i : Fin n) : (familyNetwork p).inDegree (tip i) = 1 :=
  one (fun x => familyArc x (tip i)) (in_tip hn i)

theorem degree_root (hn : 3 ≤ n) : (familyNetwork p).outDegree (root n) = 2 :=
  two (by simp [A,B]) (familyArc (root n)) (out_root hn)

theorem degree_A (hn : 3 ≤ n) (k : St n) : (familyNetwork p).outDegree (A k) = 2 :=
  two (by unfold nextA; split <;> simp [A,H,tip]) (familyArc (A k)) (out_A hn k)

@[simp] theorem degree_B (k : St n) : (familyNetwork p).outDegree (B k) = 2 :=
  two (by simp [H,tip]) (familyArc (B k)) (out_B k)

theorem degree_H (hn : 3 ≤ n) (k : St n) : (familyNetwork p).outDegree (H k) = 1 :=
  one (familyArc (H k)) (out_H hn k)

@[simp] theorem degree_tip (i : Fin n) : (familyNetwork p).outDegree (tip i) = 0 :=
  zero (familyArc (tip i)) (out_tip i)

def tick : FamilyVertex n → ℕ
  | .inl () => 0
  | .inr (.inl _) => n
  | .inr (.inr (k,_)) => k.val + 1

def weight (x : FamilyVertex n) :=
  2 * tick x + if (familyNetwork p).IsTreeVertex x then 0 else 1

theorem time_step (hn : 3 ≤ n) (x y : FamilyVertex n) (h : R x y) :
    (weight p x < weight p y) ∧
    ((familyNetwork p).IsTreeVertex y → tick x < tick y) ∧
    (¬ (familyNetwork p).IsTreeVertex y → tick x = tick y) := by
  rcases forms x with rfl|⟨i,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · rcases (out_root hn _).mp h with rfl|rfl <;>
      simp [weight,IsTreeVertex,tick,root,A,B,first]
  · exact (out_tip _ _ h).elim
  · have := k.isLt
    rcases (out_A hn _ _).mp h with rfl|rfl
    · simp [weight,IsTreeVertex,tick,A,H]
    unfold nextA
    split <;> simp [weight,IsTreeVertex,it p hn,tick,A,tip]; omega
  · have := k.isLt
    rcases (out_B _ _).mp h with rfl|rfl <;>
      simp [weight,IsTreeVertex,it p hn,tick,B,H,tip]; omega
  have := k.isLt
  rw [(out_H hn _ _).mp h]
  unfold nextB
  split <;> simp [weight,IsTreeVertex,it p hn,tick,B,H,tip] <;> omega


end Family

end NetworkNodalBoundsChallenge
