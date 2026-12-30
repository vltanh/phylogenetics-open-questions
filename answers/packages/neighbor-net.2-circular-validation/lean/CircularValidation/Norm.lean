module

public import CircularValidation.Project

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ} {d o f : Distance n} {p q u v : Chord n} {x y a b c e : Fin n}
  {ε η : ℝ} {t : Quartet n} {w z : Chord n → ℝ}

variable {g h v' y' : Distance n}


def pack (i j : Fin n) : Chord n := (min i j,max i j)

lemma pack_eq : pack a b = pack c e ↔ (a = c ∧ b = e) ∨ (a = e ∧ b = c) := by
  simp only [pack,Prod.mk.injEq,min_def,max_def]
  split_ifs <;> omega

def valSq (d o : Distance n) (p : Chord n) :=
  if p.1 < p.2 then (d p.1 p.2 - o p.1 p.2)^2 else 0

lemma val_pack (a : isDissimilarity d) (b : isDissimilarity o) (x y : Fin n) :
    valSq d o (pack x y) = (d x y - o x y)^2 := by
  rcases lt_trichotomy x y with u|rfl|u
  · simp [valSq,pack,min_eq_left u.le,max_eq_right u.le,u]
  · simp [valSq,pack,a.2,b.2]
  · simp [valSq,pack,min_eq_right u.le,max_eq_left u.le,u]
    rw [a.1 x y,b.1 x y]

lemma val_subset (T : Finset (Chord n)) :
    ∑ p ∈ T, valSq d o p ≤ squareLoss d o := by
  unfold squareLoss chords
  rw [sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => by unfold valSq;split <;> first | exact sq_nonneg _ | exact le_rfl)

lemma chord_sq (a : isDissimilarity d) (b : isDissimilarity o) (i j : Fin n)
    (u : i < j) (z : 2 < n) :
    (d i j-o i j)^2 + ((d (after i) (after j)-o (after i) (after j))^2 +
    ((d i (after j)-o i (after j))^2 + (d (after i) j-o (after i) j)^2))
        ≤ squareLoss d o := by
  have x := after_spec i
  have y := after_spec j
  have g : pack i j ∉ ({pack (after i) (after j),pack i (after j),pack (after i) j} :
      Finset (Chord n)) := by simp only [mem_insert,mem_singleton,pack_eq];omega
  have t : pack (after i) (after j) ∉ ({pack i (after j),pack (after i) j} :
      Finset (Chord n)) := by simp only [mem_insert,mem_singleton,pack_eq];omega
  have v : pack i (after j) ∉ ({pack (after i) j} : Finset (Chord n)) := by
    simp only [mem_singleton,pack_eq];omega
  have k := val_subset (d := d) (o := o)
    {pack i j, pack (after i) (after j), pack i (after j), pack (after i) j}
  rw [sum_insert g,sum_insert t,sum_insert v,sum_singleton] at k
  simpa only [val_pack a b] using k

/-- `lem:norm` A coefficient has Euclidean operator norm at most one on the upper triangle. -/
theorem Proof.coefficient_norm {n : ℕ} (d o : Distance n)
    (a : isDissimilarity d) (b : isDissimilarity o) (p : Chord n) (m : p ∈ chords n) :
    (coefficient d p - coefficient o p)^2 ≤ squareLoss d o := by
  have u := chord_iff.mp m
  by_cases h : 2 < n
  · refine le_trans ?_ (chord_sq a b _ _ u h)
    let x := d p.1 p.2-o p.1 p.2
    let y := d (after p.1) (after p.2)-o (after p.1) (after p.2)
    let z := d p.1 (after p.2)-o p.1 (after p.2)
    let r := d (after p.1) p.2-o (after p.1) p.2
    have e : coefficient d p - coefficient o p = (x+y-z-r)/2 := by
      simp only [coefficient,x,y,z,r];ring
    rw [e]
    change ((x+y-z-r)/2)^2 ≤ x^2 + (y^2 + (z^2 + r^2))
    nlinarith [sq_nonneg (x-y),sq_nonneg (z-r),sq_nonneg (x+y+z+r)]
  have f := after_spec p.1
  have g := after_spec p.2
  have q : after p.1 = p.2 := by omega
  have j : after p.2 = p.1 := by omega
  have e (D : Distance n) (t : isDissimilarity D) : coefficient D p = D p.1 p.2 := by
    simp only [coefficient,q,j,t.2,t.1 p.2 p.1]; ring
  rw [e _ a,e _ b]
  exact single_le_sum (f := fun p => (d p.1 p.2 - o p.1 p.2)^2)
    (fun _ _ => sq_nonneg _) m

def reflectFit (d f : Distance n) : Distance n := fun i j => 2 * f i j - d i j

lemma reflect_dis (a : isDissimilarity d) (b : isDissimilarity f) :
    isDissimilarity (reflectFit d f) := by
  constructor
  · intro i j; simp only [reflectFit,b.1 i j,a.1 i j]
  · intro i; simp [reflectFit,a.2,b.2]

lemma reflect_le (a : fitting d f) (b : fitting o g) :
    squareLoss (reflectFit d f) (reflectFit o g) ≤ squareLoss d o := by
  have k : squareLoss (reflectFit d f) (reflectFit o g) =
      squareLoss d o - 4*changeSum d f g - 4*changeSum o g f := by
    simp only [squareLoss,reflectFit,changeSum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [k]
  linarith [a.sign b.1,b.sign a.1]

lemma reflect_coef (p : Chord n) :
    coefficient (reflectFit d f) p = 2*coefficient f p - coefficient d p := by
  simp only [coefficient,reflectFit];ring

end
end CircularValidation
