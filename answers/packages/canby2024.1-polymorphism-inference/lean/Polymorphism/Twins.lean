module
public import Polymorphism.Tips
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {B C k : ℕ}

def tick (x : State B) := match x with
  | .inl (_,n) => n.val
  | _ => B

def twin (r : Rates) (u : ℝ) (s t : Fin 3) (F : State B → State B → ℝ) (x : State B) :=
  avg (cleanTransition r s u) (fun a => avg (cleanTransition r t u) (F a) x) x

def sharedPay (r : Rates) (kind : Similarity) (u : ℝ) (x : State B) :=
  twin r u 0 0 (masked kind (tick x)) x

def separatePay (r : Rates) (kind : Similarity) (u : ℝ) (x : State B) :=
  twin r u 1 2 (outcome kind) (restart x)

def pathScore (r : Rates) (kind : Similarity) (B : ℕ) (h u : ℝ) :=
  avg (cleanTransition r 0 u) (sharedPay r kind (h-u)) (root B)

lemma perSegment (r : Rates) (kind : Similarity) (B : ℕ) (h u : ℝ) :
    truncatedScore r kind B h u =
      avg (cleanTransition r 0 u) (separatePay r kind (h-u)) (root B) := by
  simp only [truncatedScore,avg,separatePay,twin,mul_sum,mul_assoc]

lemma twinSim (r : Rates) {u : ℝ} (hu : 0 ≤ u) {s t a b : Fin 3}
    {R S : State B → State C → Prop} (left : Simulation s a R) (right : Simulation t b S)
    (F : State B → State B → ℝ) (K : State C → State C → ℝ)
    (pay : ∀ x z, R x z → ∀ y w, S y w → F x y ≤ K z w)
    (i : State B) (j : State C) (ileft : R i j) (iright : S i j) :
    twin r u s t F i ≤ twin r u a b K j := by
  exact simulate r left hu _ _ (fun x z h =>
    simulate r right hu (F x) (K z) (pay x z h) i j iright) i j ileft

lemma observedPos (kind : Similarity) (x y : State B) : 0 ≤ outcome kind x y := by
  rcases x with ⟨A,c⟩|x <;> rcases y with ⟨D,d⟩|y <;> try exact le_rfl
  change 0 ≤ score kind A D
  rw [scoreCount]
  exact (countMono kind _ _ _ _ le_rfl (card_le_card inter_subset_left)
    (card_le_card inter_subset_right)).1

lemma validPair (w : Window B k) (v : Window C k)
    (A : Finset (Label B)) (n : Fin (B+1)) (X : Finset (Label C)) (i : Fin (C+1))
    (a : sync w v (.inl (A,n)) (.inl (X,i))) : valid w A n ∧ valid v X i := by
  rcases a with h|⟨_,_,_,_,e,e',h,g,_⟩
  · cases h
  cases e
  cases e'
  exact ⟨h,g⟩

lemma liveTarget (w : Window B k) (v : Window C k)
    (A : Finset (Label B)) (n : Fin (B+1)) {x : State C}
    (a : sync w v (.inl (A,n)) x) : ∃ X i, x = .inl (X,i) := by
  rcases a with h|⟨_,_,X,i,_,e,_⟩
  · cases h
  exact ⟨X,i,e⟩

lemma pathCompare (kind : Similarity) (w : Window B k) (v : Window C k)
    (x z : State B) (y l : State C) (a : sync w v x y) (b : sync w v z l) :
    masked kind k x z ≤ masked kind k y l := by
  rcases x with ⟨A,n⟩|x
  · rcases z with ⟨D,d⟩|z
    · obtain ⟨_,_,rfl⟩ := liveTarget _ _ _ _ a
      obtain ⟨_,_,rfl⟩ := liveTarget _ _ _ _ b
      exact le_of_eq (maskMatch kind _ _ _ _ _ _ _ _ _ _ _ _ a b)
    exact (maskMono kind k k le_rfl y l).1
  exact (maskMono kind k k le_rfl y l).1

lemma lowerTip (kind : Similarity) (w : Window B k) (hc : k ≤ C)
    (x : State B) (y : State C) (a : sync w (leftArm hc) x y)
    (z : State B) (l : State C) (b : sync w (rightArm hc) z l) :
    masked kind k x z ≤ outcome kind y l := by
  rcases x with ⟨A,n⟩|x
  · rcases z with ⟨D,d⟩|z
    · obtain ⟨_,_,rfl⟩ := liveTarget _ _ _ _ a
      obtain ⟨_,_,rfl⟩ := liveTarget _ _ _ _ b
      rw [outcomeMask kind hc _ _ _ _ (validPair _ _ _ _ _ _ a).2 (validPair _ _ _ _ _ _ b).2]
      exact le_of_eq (maskMatch kind _ _ _ _ _ _ _ _ _ _ _ _ a b)
    exact observedPos kind y l
  exact observedPos kind y l

lemma upperTip (kind : Similarity) (hb : k ≤ B) (v : Window C k)
    (x : State B) (y : State C) (a : sync (leftArm hb) v x y)
    (z : State B) (l : State C) (b : sync (rightArm hb) v z l) :
    outcome kind x z ≤ masked kind k y l := by
  rcases x with ⟨A,n⟩|x
  · rcases z with ⟨D,d⟩|z
    · obtain ⟨_,_,rfl⟩ := liveTarget _ _ _ _ a
      obtain ⟨_,_,rfl⟩ := liveTarget _ _ _ _ b
      rw [outcomeMask kind hb _ _ _ _ (validPair _ _ _ _ _ _ a).1 (validPair _ _ _ _ _ _ b).1]
      exact le_of_eq (maskMatch kind _ _ _ _ _ _ _ _ _ _ _ _ a b)
    exact (maskMono kind k k le_rfl y l).1
  exact (maskMono kind k k le_rfl y l).1

lemma deadSim (s t : Fin 3) :
    Simulation s t (fun (x : State B) (_ : State C) => x = killed) := by
  exact ⟨fun _ => rfl,fun _ _ _ h => by cases h⟩

end Polymorphism
