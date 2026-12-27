module

public import SignedParsimony.Square
public import SignedParsimony.Program

set_option autoImplicit false

@[expose] public section

namespace SignedParsimony

open Finset Relation
open scoped Classical

def Coloring.reserve (z : Coloring) (r : Row) : Bits := bit ∘ z.slack r

@[simp] lemma read_one (z : Coloring) : z.read .one = true := rfl

lemma imbalance_eq (r : Row) (z : Coloring) :
    r.imbalance z = ((mass z.read r.lhs : ℤ) +
      (if r.le then mass (z.reserve r) r.rhs else 0) - mass z.read r.rhs) := by
  unfold Row.imbalance ones Row.slots
  rw [sum_disjSum,sum_disjSum]
  cases h : r.le <;> simp [Row.left,Row.right,h,Coloring.reserve,Coloring.read,mass,
    show bit 0 = false from rfl,show bitVal false = 0 from rfl]

lemma row_tight (r : Row) (z : Coloring) (h : r.cost z = r.base) : r.OK z.read := by
  have h' := row_bound r z
  rw [h] at h'
  have h0 : r.imbalance z = 0 := by
    by_contra hn
    have := sq_pos_of_ne_zero hn
    omega
  rw [imbalance_eq] at h0
  unfold Row.OK
  split_ifs at * <;> omega

lemma choose_slack (r : Row) (x : Bits) (h : r.OK x) :
    ∃ f : Bits, mass x r.lhs + (if r.le then mass f r.rhs else 0) = mass x r.rhs := by
  unfold Row.OK at h
  split_ifs at * with he
  · obtain ⟨A,hA,hc⟩ := exists_subset_card_eq ((Nat.sub_le (mass x r.rhs)
      (mass x r.lhs)).trans (mass_bound x r.rhs))
    refine ⟨fun a => decide (a ∈ A),?_⟩
    have eq : (r.rhs.filter fun a => decide (a ∈ A) = true) = A := by
      ext a
      simp
      exact fun ha => hA ha
    rw [mass_filter _ r.rhs,eq,hc]
    omega
  exact ⟨x,by simp [h]⟩

def draft (x : Bits) (f : Row → Bits) : Coloring where
  atom := paint ∘ x
  slack := fun r => paint ∘ f r
  paths := fun _ _ _ _ _ _ => 0

def fill (x : Bits) (f : Row → Bits) : Coloring :=
  let t := draft x f
  { t with
    paths := fun r i j side =>
      let pair := if side then r.right t else r.left t
      best (pair i) (pair j) }

lemma fill_read (x : Bits) (f : Row → Bits) (h : x .one = true) : (fill x f).read = x := by
  funext a
  by_cases ha : a = .one
  · subst a
    exact h.symm
  simp [Coloring.read,Coloring.value,ha,fill,draft]

lemma fill_reserve (x : Bits) (f : Row → Bits) (r : Row) : (fill x f).reserve r = f r := by
  funext a
  simp [Coloring.reserve,fill,draft]

lemma paint_value (x : Bits) (f : Row → Bits) (a : Atom) :
    paint (bit ((fill x f).value a)) = (fill x f).value a := by
  by_cases ha : a = .one
  · simp only [Coloring.value,ha,↓reduceIte]
    rfl
  simp [Coloring.value,ha,fill,draft]

lemma paint_left (x : Bits) (f : Row → Bits) (r : Row) (i : Slot) :
    paint (bit (r.left (fill x f) i)) = r.left (fill x f) i := by
  cases i with
  | inl a => exact paint_value x f a
  | inr a =>
    simp only [Row.left]
    split
    · exact congrArg paint (bit_paint (f r a))
    rfl

lemma paint_right (x : Bits) (f : Row → Bits) (r : Row) (i : Slot) :
    paint (bit (r.right (fill x f) i)) = r.right (fill x f) i := by
  cases i with
  | inl a => rfl
  | inr a => exact paint_value x f a

lemma fill_exact (x : Bits) (f : Row → Bits) (r : Row) :
    ((r.cost (fill x f)) : ℤ) = (r.base : ℤ) + 2 * r.imbalance (fill x f) ^ 2 := by
  unfold Row.base Row.imbalance Row.cost
  push_cast
  rw [← square_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h := local_best (bit (r.left (fill x f) i)) (bit (r.right (fill x f) i))
    (bit (r.left (fill x f) j)) (bit (r.right (fill x f) j))
  simp only [paint_left,paint_right] at h
  exact h

end SignedParsimony
