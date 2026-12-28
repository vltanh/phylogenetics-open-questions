module

public import ThinBinets.Chain
public import ThinBinets.Asymptotic
public import ThinBinets.Approx
public import ThinBinets.Compiling

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {n : ℕ}

def channel (w : Word (Pair n)) (c : Fin 3) (x y : Fin n) :=
  if h : x < y then hit (w ⟨(x,y),h⟩) c else 0

def arcs (w : Word (Pair n)) (x y : Fin n) :=
  channel w 1 x y + channel w 2 y x

theorem channel_simple (w : Word (Pair n)) :
    SimpleDigraph (arcs w) ∧ (∀ x y, arcs w x y = 0 ∨ arcs w y x = 0) ∧
      ∀ x y, 0 ≤ channel w 0 x y := by
  have alt (x y : Fin n) (p : x < y) : ¬ y < x := not_lt_of_ge p.le
  refine ⟨⟨fun x => by simp [arcs,channel],?_⟩,?_,?_⟩
  · intro x y
    unfold arcs channel hit
    split_ifs <;> simp
    omega
  · intro x y
    rcases lt_trichotomy x y with p|p|p
    · simp [arcs,channel,hit,p,alt x y p]
      omega
    · simp [arcs,channel,p]
    simp [arcs,channel,hit,p,alt y x p]
    omega
  intro x y
  unfold channel hit
  split_ifs <;> norm_num

theorem forward_sum (g : Fin n → Fin n → ℝ) (h : ∀ x y, ¬ x < y → g x y = 0) :
    (∑ x, ∑ y, g x y) = ∑ i : Pair n, g i.val.1 i.val.2 := by
  have e := Fintype.sum_subtype_add_sum_subtype (fun p : Fin n × Fin n => p.1 < p.2)
    (fun p => g p.1 p.2)
  rw [Fintype.sum_prod_type] at e
  rw [← e]
  exact add_eq_left.mpr (sum_eq_zero fun i _ => h _ _ i.property)

theorem word_size (w : Word (Pair n)) :
    totalWeight (channel w 0) + totalWeight (arcs w) = FieldSize (Pair n) := by
  have e (c) : totalWeight (channel w c) = ∑ p : Pair n, hit (w p) c := by
    rw [totalWeight,forward_sum _ (fun x y h => by simp [channel,h])]
    exact sum_congr rfl fun p _ => by simp [channel,p.property]
  have split : totalWeight (arcs w) = totalWeight (channel w 1) + totalWeight (channel w 2) := by
    simp only [arcs,totalWeight,sum_add_distrib]
    rw [sum_comm (f:=fun x y => channel w 2 y x)]
  rw [split,e,e,e,← sum_add_distrib,← sum_add_distrib]
  have point (c : Fin 3) : hit c 0 + (hit c 1 + hit c 2) = 1 := by fin_cases c <;> norm_num [hit]
  simp [point,FieldSize]

theorem word_value (w : Word (Pair n)) (t : Plan (Fin n)) :
    objective (channel w 0) (arcs w) t = (agreement w (planWord t) : ℝ) := by
  let A (x y) := if t.call x y = 1 then channel w 1 x y else 0
  let B (x y) := if t.call y x = 1 then channel w 2 x y else 0
  let C (x y) := if t.call x y = 0 then channel w 0 x y else 0
  have scoreD : directedScore (arcs w) t = (∑ x, ∑ y, A x y) + (∑ x, ∑ y, B x y) := by
    rw [sum_comm (f:=B)]
    simp only [directedScore,arcs,A,B,← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split <;> simp
  rw [objective,scoreD,match_sum]
  change (∑ x, ∑ y, A x y) + (∑ x, ∑ y, B x y) + (∑ x, ∑ y, C x y) = _
  simp only [← sum_add_distrib]
  rw [forward_sum _ (fun x y h => by simp [A,B,C,channel,h])]
  refine sum_congr rfl fun i _ => ?_
  simp only [A,B,C,channel,i.property,dite_eq_left,planWord,swap_query t i.val.1 i.val.2]
  generalize t.call i.val.1 i.val.2 = c
  fin_cases c <;> norm_num [reverseLabel]

/-- `thm:lower` Every complete thin word admits a split plan with a reciprocal square root surplus. -/
theorem word_lower (hn : 0 < n) (w : Word (Pair n)) :
    ∃ t : Plan (Fin n), (8 * Real.sqrt n + 1) * FieldSize (Pair n) ≤
      (24 * Real.sqrt n + 1) * (agreement w (planWord t) : ℝ) := by
  obtain ⟨d,s,b⟩ := channel_simple w
  have p : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  obtain ⟨_,_,_,t,_,_,high⟩ := input_bound d _ b p
    (by rw [Real.sq_sqrt (by positivity)]; simp [FieldSize])
  exact ⟨t,by simpa only [word_size,word_value] using high s⟩

/-- `thm:window` The least attainable optimum fraction on complete thin inputs differs from one third by order inverse square root. -/
theorem finite_window (h : 2 ≤ n) :
    (∀ w : Word (Pair n), ∃ t : Plan (Fin n),
      (1/3 + 2/(75 * Real.sqrt n)) * FieldSize (Pair n) ≤ (agreement w (planWord t) : ℝ)) ∧
    (∃ w : Word (Pair n), ∀ t : Plan (Fin n),
      (agreement w (planWord t) : ℝ) ≤ (1/3 + 80/Real.sqrt n) * FieldSize (Pair n)) := by
  have pn : 0 < n := by omega
  have h' : (2:ℝ) ≤ n := by exact_mod_cast h
  have p : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have r : 0 < Real.sqrt (n:ℝ) := by positivity
  constructor
  · intro w
    obtain ⟨t,q⟩ := word_lower pn w
    have b : 1/3 + 2/(75 * Real.sqrt n) ≤ (8 * Real.sqrt n + 1) / (24 * Real.sqrt n + 1) := by
      field_simp
      nlinarith
    refine ⟨t,(mul_le_mul_of_nonneg_right b (by unfold FieldSize; positivity)).trans ?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨w,z⟩ := third_rate pn
  refine ⟨w,fun t => (z t).trans ?_⟩
  have N : FieldSize (Pair n) = (n:ℝ) * (n-1:ℝ) / 2 := pair_card_cast n
  rw [N]
  field_simp
  linarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]

end
end ThinBinets
