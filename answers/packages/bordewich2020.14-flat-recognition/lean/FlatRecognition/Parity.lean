module
public import FlatRecognition.Anchor
@[expose] public noncomputable section
namespace FlatRecognition
variable {α ι : Type}
theorem parity_equivalence (M : Matrix ι α) (w : List α) (s : ι → Bool) :
    freeAt (orient M s) w ↔ ∀ i j, allowedParity M w i j (xor (s i) (s j)) := by
  unfold freeAt
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  change pairOK w (fun x => xor (M i x) (s i)) (fun x => xor (M j x) (s j)) ↔ _
  cases s i <;> cases s j <;> simp [allowedParity,simultaneous_flip]
  simpa using simultaneous_flip w (M i) (fun x => !(M j x))

theorem toggle_equal (a b c d : Bool) :
    xor a b = xor c d ↔ xor a c = xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem forced_eq {P : Bool → Prop} {a b : Bool} (ha : P a) (hb : P b)
    (e : P false ≠ P true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (e (propext (iff_of_true ha hb))).elim
  · exact (e (propext (iff_of_true hb ha))).elim
  · rfl

theorem allowed_change {P : Bool → Prop} {a b : Bool} (ha : P a)
    (e : P false ≠ P true → a = b) : P b := by
  by_cases h : P false = P true
  · cases a <;> cases b <;> simp_all
  rwa [←e h]

theorem orientation_count [Fintype ι] (M : Matrix ι α) (w : List α)
    (feasible : ∃ s, freeAt (orient M s) w) :
    Nat.card {s : ι → Bool // freeAt (orient M s) w} = 2^(componentCount M w) := by
  obtain ⟨s,hs⟩ := feasible
  have h := (parity_equivalence _ _ _).mp hs
  let E := forcedPair M w
  let encode (t : {t : ι → Bool // freeAt (orient M t) w}) : Quot E → Bool :=
    Quot.lift (fun i => xor (s i) (t.val i)) (by
      intro i j e
      apply (toggle_equal _ _ _ _).mpr
      exact forced_eq (h i j) ((parity_equivalence _ _ _).mp t.property i j) e)
  let decode (f : Quot E → Bool) : {t : ι → Bool // freeAt (orient M t) w} :=
    ⟨fun i => xor (s i) (f (Quot.mk E i)),by
      apply (parity_equivalence _ _ _).mpr
      intro i j
      apply allowed_change (h i j)
      intro e
      have a : Quot.mk E i = Quot.mk E j := Quot.sound e
      apply (toggle_equal _ _ _ _).mpr
      simp [a]⟩
  let e : {t : ι → Bool // freeAt (orient M t) w} ≃ (Quot E → Bool) := {
    toFun := encode
    invFun := decode
    left_inv := by intro t; ext i; simp [encode,decode]
    right_inv := by
      intro f
      funext z
      induction z using Quot.ind with
      | _ i => simp [encode,decode]
  }
  let _ : Finite (Quot E) := Finite.of_surjective (Quot.mk E) (by
    intro z
    induction z using Quot.ind with
    | _ i => exact ⟨i,rfl⟩)
  rw [Nat.card_congr e,Nat.card_fun,show Nat.card Bool = 2 by simp]
  rfl
end FlatRecognition
