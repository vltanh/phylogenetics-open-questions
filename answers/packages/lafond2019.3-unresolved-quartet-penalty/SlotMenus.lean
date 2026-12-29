module
public import McGarvey

@[expose] public section
namespace QuartetPenalty
open Finset

/-- Twice the natural half-margin convention is a strict ballot margin.
The recurrence calibrates every change of the cost between two consecutive ties. -/
def adjust (f:ℕ→ℤ) : ℕ→ℤ
  | 0=>0
  | j+1=> f (j+1)-f j-adjust f j

theorem adjust_bound (f:ℕ→ℤ) (hf:∀i,f i=0 ∨ f i=1) (j:ℕ) : |adjust f j|≤j := by
  induction j with
  | zero=>simp [adjust]
  | succ j ih =>
    rw [abs_le] at ih ⊢
    rcases hf j with h|h <;> rcases hf (j+1) with k|k <;> simp [adjust,h,k] <;> omega

def slotTerm (B p:ℚ) (d:ℕ→ℤ) (rank h:ℕ) : ℚ :=
  if h<rank then B+d h else if h=rank then 2*p*B else B-d h

def tiedMenu (s:ℕ) (B p:ℚ) (d:ℕ→ℤ) (rank:ℕ) := ∑h∈range s,slotTerm B p d rank h

def freeMenu (s:ℕ) (B:ℚ) (d:ℕ→ℤ) (rank:ℕ) := ∑h∈range s,if h<rank then B+d h else B-d h

theorem menu_step (s:ℕ) (B p:ℚ) (d:ℕ→ℤ) (j:ℕ) (hj:j+1<s) :
    tiedMenu s B p d (j+1)-tiedMenu s B p d j=d j + (d (j+1):ℚ) := by
  unfold tiedMenu
  rw [←sum_sub_distrib]
  have contribution (h:ℕ) : slotTerm B p d (j+1) h-slotTerm B p d j h=
    (if h=j then B+d j-2*p*B else 0)+(if h=j+1 then 2*p*B-(B-d (j+1)) else 0) := by
    by_cases lt:h<j
    · simp [slotTerm,lt,lt.ne,show h≠j+1 by omega,show h<j+1 by omega]
    · by_cases eq:h=j
      · subst h; simp [slotTerm]
      · by_cases next:h=j+1
        · subst h; simp [slotTerm]
        · have gt:j+1<h := by omega
          simp [slotTerm,lt,eq,next,show ¬h<j+1 by omega]
  simp only [contribution,sum_add_distrib]
  simp [show j<s by omega,hj]

theorem calibrated_menu (s:ℕ) (B p:ℚ) (f:ℕ→ℤ) (j:ℕ) (hj:j<s) :
    tiedMenu s B p (adjust f) j=tiedMenu s B p (adjust f) 0-(f 0:ℚ)+f j := by
  induction j with
  | zero=>ring
  | succ j ih=>
    have eq:=menu_step s B p (adjust f) j hj
    rw [ih (by omega),adjust] at eq
    push_cast at eq; linarith

theorem free_next (s:ℕ) (B p:ℚ) (d:ℕ→ℤ) (j:ℕ) (hj:j<s) :
    freeMenu s B d j-tiedMenu s B p d j=B-d j-2*p*B := by
  unfold freeMenu tiedMenu
  rw [←sum_sub_distrib]
  have dif (h:ℕ) : (if h<j then B+d h else B-d h)-slotTerm B p d j h=
      if h=j then B-d j-2*p*B else 0 := by
    by_cases lt:h<j <;> by_cases equ:h=j <;> simp_all [slotTerm]
  simp [dif,hj]

theorem free_last (s:ℕ) (B p:ℚ) (d:ℕ→ℤ) :
    freeMenu (s+1) B d (s+1)-tiedMenu (s+1) B p d s=B+d s-2*p*B := by
  unfold freeMenu tiedMenu
  rw [←sum_sub_distrib]
  have dif (h:ℕ) (hh:h∈range (s+1)) : (if h<s+1 then B+d h else B-d h)-slotTerm B p d s h=
      if h=s then B+d s-2*p*B else 0 := by
    have hle:=mem_range.mp hh
    by_cases equ:h=s
    · subst h;simp [slotTerm]
    · simp [slotTerm,show h<s by omega,hle,equ]
  rw [sum_congr rfl dif]; simp

/-- A slot's high digit is a rank level and its low digit is its owner. -/
def privateSlot {n:ℕ} (order:Equiv.Perm (Fin n)) (x:Fin n) := (order x).val*n+x.val

theorem privateSlot_lt {n:ℕ} (order:Equiv.Perm (Fin n)) (x:Fin n) : privateSlot order x<n*n := by
  unfold privateSlot; have lo:=x.isLt; have hi:=(order x).isLt
  nlinarith only [Nat.mul_le_mul_right n (show (order x).val+1≤n by omega),lo]

theorem privateSlot_owner {n:ℕ} (order:Equiv.Perm (Fin n)) (x:Fin n) : privateSlot order x % n = x.val := by
  simp [privateSlot, Nat.mod_eq_of_lt x.isLt]

theorem privateSlot_order {n:ℕ} (order:Equiv.Perm (Fin n)) (x y:Fin n) :
    privateSlot order x<privateSlot order y ↔ order x<order y := by
  have inc {x y:Fin n} (le:order x<order y) : privateSlot order x<privateSlot order y := by
    unfold privateSlot; have h:=Nat.mul_le_mul_right n (show (order x).val+1≤(order y).val from le)
    nlinarith only [h,x.isLt,Nat.zero_le y.val]
  constructor
  · intro h
    rcases lt_trichotomy (order x) (order y) with l|e|g
    · exact l
    · obtain rfl:=order.injective e;omega
    · exact False.elim ((not_lt_of_ge (inc g).le) h)
  · exact inc

end QuartetPenalty
