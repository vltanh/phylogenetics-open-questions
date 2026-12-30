module

public import LocusQuartets.Focal

@[expose] public noncomputable section

namespace LocusQuartets.Focal

open Root

variable (p : Rates)

/-- Draw a uniform slot, then a birth or loss. The designated slots name
distinct target branches. The complement takes its conditional value,
including inactive slots, losses and births outside the targets. -/
def offer {m n : ℕ} (e : Fin m ↪ Fin n) (yes : Fin m → ℝ) (other : ℝ) :=
  (∑ i, (other + p.birth / (p.birth+p.loss) * Slots.effect e (fun j => yes j - other) i)) / n

theorem offer_sum {m n : ℕ} (hn : 0 < n) (e : Fin m ↪ Fin n)
    (yes : Fin m → ℝ) (other : ℝ) :
    offer p e yes other = other + (p.birth / (p.birth+p.loss) / n) * ∑ j, (yes j - other) := by
  have h : (n:ℝ) ≠ 0 := by positivity
  rw [offer,Finset.sum_add_distrib,← Finset.mul_sum,Slots.effect_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem first_sum {m : ℕ} (e : Fin m ↪ Fin p.n) (yes : Fin m → ℝ) (other : ℝ) :
    offer p e yes other = other + p.hit * ∑ j, (yes j - other) := by
  have hp : 0 < p.n := by have := p.taxa; omega
  rw [offer_sum _ hp, Rates.hit_slot,div_eq_inv_mul (p.birth / _)]

theorem second_sum {m : ℕ} (e : Fin m ↪ Fin (2*p.n)) (yes : Fin m → ℝ) (other : ℝ) :
    offer p e yes other = other + p.hit/2 * ∑ j, (yes j - other) := by
  have hp : 0 < 2*p.n := by have := p.taxa; omega
  rw [offer_sum _ hp,Rates.hit_slot,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv _ (2*(p.n:ℝ)),
    mul_inv_rev]
  ring

/-- The first and subsequent slot assignments need not be the same.
The second assignment can depend on the branch hit by the first birth. -/
structure Layout (p : Rates) where
  central : Fin 2 ↪ Fin p.n
  first : Fin 4 ↪ Fin p.n
  next : Fin 4 → (Fin 4 ↪ Fin (2*p.n))

def Layout.natural (p : Rates) : Layout p where
  central := Fin.castLEEmb (by have := p.taxa; omega)
  first := Fin.castLEEmb (by have := p.taxa; omega)
  next _ := Fin.castLEEmb (by have := p.taxa; omega)

variable {p} (e : Layout p) (d : Daughters) (agg : Bool)

/-- Name two slots. Both are targets for the initial interval or a
quartet with both cherries. A single complete cherry uses the first. -/
def commonDraw (two extra : Bool) (s : Split) (f : ℝ → ℝ) (other : ℝ) :=
  offer p e.central (fun i => if i = 0 ∨ two then d.once agg extra s f else other) other

theorem commonDraw_eq (two extra : Bool) (s : Split) (f : ℝ → ℝ) (other : ℝ) :
    commonDraw e d agg two extra s f other =
      pairsIn two * p.hit * shared agg extra s f + (1-pairsIn two*p.hit)*other := by
  rw [commonDraw,first_sum]
  cases two <;> simp [pairsIn,Fin.sum_univ_succ,Daughters.once_eq] <;> ring

def flag (q : Profile) (i : Fin 4) : Bool := ![q.x,q.y,q.z,q.w] i

def grouping (i j : Fin 4) : Split :=
  match i.val,j.val with
  | 0,1 | 2,3 => .xy
  | 0,2 | 1,3 => .xz
  | _,_ => .xw

def distinctDraw (q : Profile) (f : ℝ → ℝ) (other : ℝ) :=
  offer p e.first (fun i =>
    offer p (e.next i) (fun j =>
      if i = j then other
      else d.twice agg (flag q (min i j)) (flag q (max i j))
        (grouping (min i j) (max i j)) f) other) other

private theorem off_diagonal (q : Profile) (f : ℝ → ℝ) (other : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ((if i = j then other
      else d.twice agg (flag q (min i j)) (flag q (max i j))
        (grouping (min i j) (max i j)) f) - other)) =
      2*(q.pairSum agg f - 6*other) := by
  simp only [Daughters.twice_eq,Fin.sum_univ_four]
  norm_num [min_def,max_def,flag,grouping,Profile.pairSum,Matrix.cons_val]
  ring

theorem distinctDraw_eq (q : Profile) (f : ℝ → ℝ) (other : ℝ) :
    distinctDraw e d agg q f other =
      p.bothOrders * q.pairSum agg f + (1-6*p.bothOrders)*other := by
  simp only [distinctDraw,first_sum,second_sum,add_sub_cancel_left,← Finset.mul_sum,
    off_diagonal,Rates.bothOrders]
  ring

end LocusQuartets.Focal
