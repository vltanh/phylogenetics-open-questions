module
public import CoverTransfer.PortDefs
@[expose] public noncomputable section
namespace CoverTransfer
open Finset
open scoped Classical

theorem along (a b : Bool) (xs : List Bool) (h : flips a xs = 0) (m : b ∈ xs) :
    a = b := by
  induction xs generalizing a with
  | nil => simp at m
  | cons x xs ih =>
    rw [flips,Nat.add_eq_zero_iff] at h
    have eq : a = x := by simpa [move] using h.1
    rcases List.mem_cons.mp m with h'|h'
    · exact eq.trans h'.symm
    exact eq.trans (ih x h.2 h')

theorem paid (a b : Bool) (xs : List Bool) (h : a ≠ b) :
    1 ≤ path a xs b := by
  by_contra! bad
  exact h (along a b (xs ++ [b]) (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bad))
    (by simp))

theorem twoEnds (xs : List Bool) (m : true ∈ xs) :
    2 ≤ path false xs false := by
  induction xs with
  | nil => simp at m
  | cons x xs ih =>
    unfold path
    rw [List.cons_append,flips]
    cases x
    · have hm : true ∈ xs := by simpa using m
      exact le_add_left (ih hm)
    have p := paid true false xs (by decide)
    simp only [move,Bool.false_eq_true,ite_false]
    exact Nat.add_le_add_left p 1

theorem costAt {V E : Type} [Fintype E] (T : Trace V E) (d : Bool → Bool)
    (e : E) (i : Bool) : path (T.start e i) (T.route e i) (d i) ≤ charge T d := by
  let f (x : E) (b : Bool) := path (T.start x b) (T.route x b) (d b)
  have a : f e i ≤ f e false + f e true := by cases i <;> omega
  exact a.trans (single_le_sum (f := fun x => f x false + f x true)
    (fun _ _ => Nat.zero_le _) (mem_univ e))

theorem legalConstant {V E : Type} (H : E → Finset V) (f : V → Bool)
    (g : E → Bool → V) (h : ∀ e i, g e i ∈ H e) : legal H (constantTrace f g) := by
  intro e i
  exact ⟨h e i,by simp [constantTrace]⟩

theorem free {V E : Type} [Fintype E] (f : V → Bool) (g : E → Bool → V)
    (d : Bool → Bool) (h : ∀ e i, f (g e i) = d i) :
    charge (constantTrace f g) d = 0 := by
  simp [charge,constantTrace,path,flips,h,move]

end CoverTransfer
