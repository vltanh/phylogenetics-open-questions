module
public import CoverTransfer.Formula
@[expose] public noncomputable section
namespace CoverTransfer
open Finset
open scoped Classical

theorem pairTest {X : Type} [DecidableEq X] (f : X → Bool) (a b : X) :
    (∀ i, ∃ x ∈ ({a,b} : Finset X), f x = i) ↔ f a ≠ f b := by
  simp only [mem_insert,mem_singleton,or_and_right,exists_or,exists_eq_left]
  cases f a <;> cases f b <;> decide

theorem tripleTest {X : Type} [DecidableEq X] (f : X → Bool) (a b c : X) :
    (∀ i, ∃ x ∈ ({a,b,c} : Finset X), f x = i) ↔ split3 (f a) (f b) (f c) := by
  simp only [mem_insert,mem_singleton,or_and_right,exists_or,exists_eq_left]
  unfold split3
  cases f a <;> cases f b <;> cases f c <;> decide

theorem clause (a b c : Bool) :
    (∃ t : Bool, split3 a b t ∧ split3 (!t) c false) ↔
      a = true ∨ b = true ∨ c = true := by
  unfold split3
  cases a <;> cases b <;> cases c <;> decide

theorem normalize {X Y : Type} (H : Y → Finset X) (f : X → Bool)
    (h : proper H f) (z : X) : ∃ g, proper H g ∧ g z = false := by
  cases p : f z with
  | false => exact ⟨f,h,p⟩
  | true =>
    refine ⟨fun v => !(f v),?_,by simp [p]⟩
    intro e i
    obtain ⟨x,a,b⟩ := h e (!i)
    exact ⟨x,a,by simp [b]⟩

theorem polarity {V C : Type} [DecidableEq V] [DecidableEq C]
    (x y z : C → V × Bool) (f : Point V C → Bool)
    (h : proper (tests x y z) f) (a : f none = false) :
    f = colouring (fun v => f (some (.inl v,false))) (fun i => f (some (.inr i,false))) := by
  have neg (b : V ⊕ C) : f (some (b,true)) = !(f (some (b,false))) := by
    have r := (pairTest f (some (b,false)) (some (b,true))).mp (h (.inl b))
    cases d : f (some (b,false)) <;> cases e : f (some (b,true)) <;> simp_all
  funext p
  rcases p with _|⟨v|i,s⟩
  · exact a
  · cases s <;> simp [colouring,neg]
  cases s <;> simp [colouring,neg]

theorem testLaw {V C : Type} [DecidableEq V] [DecidableEq C]
    (x y z : C → V × Bool) (f : V → Bool) (g : C → Bool) :
    proper (tests x y z) (colouring f g) ↔
    ∀ i, split3 (value f (x i)) (value f (y i)) (g i) ∧
      split3 (!(g i)) (value f (z i)) false := by
  unfold proper
  constructor
  · intro h i
    have a := h (.inr (i,false))
    have b := h (.inr (i,true))
    rw [tests,tripleTest] at a
    rw [tests,tripleTest] at b
    simpa [colouring,value,literal,extra] using And.intro a b
  intro h t
  rcases t with (v|j)|⟨i,b⟩
  · rw [tests,pairTest]; simp [colouring]
  · rw [tests,pairTest]; simp [colouring]
  cases b
  · rw [tests,tripleTest]
    simpa [colouring,value,literal,extra] using (h i).1
  rw [tests,tripleTest]
  simpa [colouring,value,literal,extra] using (h i).2

theorem encode {V C : Type} [DecidableEq V] [DecidableEq C] (x y z : C → V × Bool) :
    (∃ f, proper (tests x y z) f) ↔ ∃ f, sat x y z f := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨g,q,a⟩ := normalize _ _ h none
    have b := polarity x y z g q a
    rw [b] at q
    have c := (testLaw _ _ _ _ _).mp q
    exact ⟨_,fun i => (clause _ _ _).mp ⟨_,c i⟩⟩
  rintro ⟨f,h⟩
  choose g u using fun i => (clause _ _ _).mpr (h i)
  exact ⟨_,(testLaw x y z f g).mpr u⟩

end CoverTransfer
