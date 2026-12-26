module
public import Polymorphism.Jump
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

variable {B C : ℕ}

structure Simulation (s t : Fin 3) (R : State B → State C → Prop) : Prop where
  dead : ∀ y, R killed y
  step : ∀ (A : Finset (Label B)) (c : Fin (B+1)) (y : State C), R (.inl (A,c)) y →
    ∃ (D : Finset (Label C)) (d : Fin (C+1)), y = .inl (D,d) ∧ A.card = D.card ∧
      R (birthTarget s A c) (birthTarget t D d) ∧
      ∃ p : Label B → ℕ, ∃ q : Label C → ℕ,
        Set.InjOn p A ∧ Set.InjOn q D ∧ A.image p = D.image q ∧
        ∀ a ∈ A, ∀ z ∈ D, p a = q z → R (.inl (A.erase a,c)) (.inl (D.erase z,d))

lemma compareSum {X Y : Type} (A : Finset X) (D : Finset Y)
    (p : X → ℕ) (q : Y → ℕ) (ip : Set.InjOn p A) (iq : Set.InjOn q D)
    (eq : A.image p = D.image q) (f : X → ℝ) (g : Y → ℝ)
    (le : ∀ a ∈ A, ∀ z ∈ D, p a = q z → f a ≤ g z) :
    ∑ a ∈ A, f a ≤ ∑ z ∈ D, g z := by
  classical
  have h : ∀ a ∈ A, ∃ z ∈ D, p a = q z := by
    intro a ha
    have hz := mem_image_of_mem p ha
    rw [eq] at hz
    obtain ⟨z,hz,e⟩ := mem_image.mp hz
    exact ⟨z,hz,e.symm⟩
  choose m hm he using h
  refine le_trans (b := ∑ a ∈ A, if ha : a ∈ A then g (m a ha) else 0) ?_ ?_
  · apply sum_le_sum
    intro a ha
    simpa only [ha,↓reduceDIte] using le a ha (m a ha) (hm a ha) (he a ha)
  apply le_of_eq
  apply sum_bij m hm
  · intro a ha b hb me
    exact ip ha hb ((he a ha).trans ((congrArg q me).trans (he b hb).symm))
  · intro z hz
    have hq := mem_image_of_mem q hz
    rw [← eq] at hq
    obtain ⟨a,ha,e⟩ := mem_image.mp hq
    exact ⟨a,ha,iq (hm a ha) hz ((he a ha).symm.trans e)⟩
  · intro a ha; simp [ha]

lemma choiceBound (r : Rates) (t : Fin 3) (B C : ℕ) :
    ∃ b : ℝ, 0 < b ∧
      (∀ A : Finset (Label B), beta r A.card + A.card * delta r A.card ≤ b) ∧
      stepP (B := C) r t b ∈ Matrix.rowStochastic ℝ (State C) := by
  let w (A : Finset (Label B)) := beta r A.card + A.card * delta r A.card
  let q := generator (budget := C) r t
  let a := ∑ A, |w A|
  let d := ∑ x, |q x x|
  have ha : 0 ≤ a := sum_nonneg fun _ _ => abs_nonneg _
  have hd : 0 ≤ d := sum_nonneg fun _ _ => abs_nonneg _
  have pos : 0 < 1+a+d := by linarith
  refine ⟨1+a+d,pos,?_,stochasticStep (generatorOK r t) pos ?_⟩
  · intro A
    have sub : |w A| ≤ a := single_le_sum (f := fun x => |w x|)
      (fun _ _ => abs_nonneg _) (mem_univ A)
    exact (le_abs_self _).trans (sub.trans (by linarith))
  intro x
  have sub : |q x x| ≤ d := single_le_sum (f := fun y => |q y y|)
    (fun _ _ => abs_nonneg _) (mem_univ x)
  exact (neg_le_abs _).trans (sub.trans (by linarith))

lemma simulate (r : Rates) {s t : Fin 3} {R : State B → State C → Prop}
    (law : Simulation s t R) {u : ℝ} (hu : 0 ≤ u) (f : State B → ℝ) (g : State C → ℝ)
    (link : Related R f g) :
    Related R (avg (cleanTransition r s u) f) (avg (cleanTransition r t u) g) := by
  obtain ⟨b,hb,big,st⟩ := choiceBound r t B C
  refine couple (Q := generator r s) (D := generator r t)
    (boundPos r B) (boundPos r C) hb hu ?_ f g link
  intro F K rel x y pair
  change avg (stepP r s b) F x ≤ avg (stepP r t b) K y
  rcases x with ⟨A,c⟩|⟨⟩
  · obtain ⟨D,d,rfl,card,birth,p,q,ip,iq,eq,erase⟩ := law.step A c _ pair
    apply le_of_mul_le_mul_left _ hb
    rw [stepLive _ _ _ hb,stepLive _ _ _ hb,← card]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact mul_le_mul_of_nonneg_left (rel _ _ pair) (by linarith [big A])
    · exact mul_le_mul_of_nonneg_left (rel _ _ birth) (betaNonneg _ _)
    apply mul_le_mul_of_nonneg_left _ (deltaNonneg _ _)
    exact compareSum A D p q ip iq eq (fun a => F (.inl (A.erase a,c)))
      (fun z => K (.inl (D.erase z,d))) (fun a ha z hz e => rel _ _ (erase a ha z hz e))
  change avg (stepP r s b) F killed ≤ _
  rw [stepKill _ _ _ hb]
  calc
    F killed = ∑ z, stepP r t b y z * F killed := by
      rw [← sum_mul, Matrix.sum_row_of_mem_rowStochastic st, one_mul]
    _ ≤ _ := sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (rel _ z (law.dead z)) (Matrix.nonneg_of_mem_rowStochastic st)

end Polymorphism
