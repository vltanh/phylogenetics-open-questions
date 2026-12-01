import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-! Root-state accuracy on a finite binary tree in the symmetric copy/redraw model.
The alphabet-folded Fitch messages below are mixtures of U_i and H_i. A merge is
an exact hypergeometric transition; weights, including edge parameters, are real.
See paper.tex for the derivation of the folding from the labeled-set algorithm. -/

namespace Fitch

abbrev Prob := {p : ℝ // 0 ≤ p ∧ p ≤ 1}

inductive Mix (α : Type)
  | pure (a : α)
  | blend (p : Prob) (left right : Mix α)

namespace Mix

def mean (f : α → ℝ) : Mix α → ℝ
  | .pure a => f a
  | .blend p a b => p.val * a.mean f + (1 - p.val) * b.mean f

def bind (m : Mix α) (f : α → Mix β) : Mix β :=
  match m with
  | .pure a => f a
  | .blend p a b => .blend p (a.bind f) (b.bind f)

theorem mean_bind (m : Mix α) (f : α → Mix β) (g : β → ℝ) :
    (m.bind f).mean g = m.mean (fun x => (f x).mean g) := by
  induction m <;> simp_all [bind, mean]

theorem mono (m : Mix α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    m.mean f ≤ m.mean g := by
  induction m with
  | pure a => exact h a
  | blend p a b ha hb =>
    exact add_le_add (mul_le_mul_of_nonneg_left ha p.property.1)
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr p.property.2))

theorem affine (m : Mix α) (s c : ℝ) (f : α → ℝ) :
    m.mean (fun x => s * f x + c) = s * m.mean f + c := by
  induction m with
  | pure => rfl
  | blend p a b ha hb => simp only [mean, ha, hb]; ring

theorem congr_mean (m : Mix α) {f g : α → ℝ} (h : ∀ a, f a = g a) :
    m.mean f = m.mean g := by rw [show f = g from funext h]

theorem mean_const (m : Mix α) (c : ℝ) : m.mean (fun _ => c) = c := by
  induction m with
  | pure => rfl
  | blend p a b ha hb => simp only [mean, ha, hb]; ring

end Mix

/-- Component (size minus one, whether the set is conditioned to contain the root). -/
abbrev Atom (r : ℕ) := Fin r × Bool

def size (a : Atom r) := a.1.val + 1

def score (r : ℕ) (a : Atom r) : ℚ :=
  if a.2 then 1 / (size a : ℚ) else 1 / (r : ℚ)

def accuracy (r : ℕ) (a : Atom r) : ℝ := (score r a : ℝ)

def redraw (a : Atom r) : Atom r := (a.1, false)

noncomputable def transfer (r : ℕ) (s : ℝ) (v : ℝ) := s * v + (1-s) * (1 / (r : ℝ))

def stem (p : Prob) (m : Mix (Atom r)) : Mix (Atom r) :=
  .blend p m (m.bind (fun a => .pure (redraw a)))

theorem stem_accuracy (p : Prob) (m : Mix (Atom r)) :
    (stem p m).mean (accuracy r) = transfer r p.val (m.mean (accuracy r)) := by
  simp only [stem, Mix.mean, Mix.mean_bind, transfer]
  have h : (fun a : Atom r => accuracy r (redraw a)) = fun _ => 1 / (r : ℝ) := by
    funext a; simp [accuracy, score, redraw]
  rw [h, Mix.mean_const]

/-- Probability and root-inclusion probability for an overlap size. -/
structure Event where
  weight : ℚ
  outSize : ℕ
  inclusion : ℚ

def overlapEvent (r : ℕ) (a b : Atom r) (k : ℕ) : Event := Id.run do
  let i := size a
  let j := size b
  let both := a.2 && b.2
  let d := if both then 1 else 0
  let count := if k < d then 0 else
    (i-d).choose (k-d) * (r-i).choose (j-k)
  let count := if j < k then 0 else count
  let mass := (count : ℚ) / ((r-d).choose (j-d) : ℚ)
  let s := if k == 0 then i+j else k
  let h : ℚ := if both then 1 else if a.2 || b.2 then
    (if k == 0 then 1 else (k : ℚ) / (if a.2 then i else j : ℕ))
    else (s : ℚ) / r
  return ⟨mass, s, h⟩

/-- Canonical decomposition of a permutation-symmetric set of given size.
At full size U_r and H_r coincide, so all weight is assigned to U_r. -/
def entries (r : ℕ) (a b : Atom r) : List (ℚ × Atom r) :=
  (List.range (r+1)).flatMap fun k =>
    let e := overlapEvent r a b k
    if hs : 0 < e.outSize ∧ e.outSize ≤ r then
      let idx : Fin r := ⟨e.outSize-1, by omega⟩
      let theta : ℚ := if e.outSize = r then 0 else
        ((r : ℚ)*e.inclusion - e.outSize) / ((r : ℚ)-e.outSize)
      [(e.weight * theta, (idx,true)), (e.weight * (1-theta), (idx,false))]
    else []

def weights (l : List (ℚ × α)) : ℚ := (l.map Prod.fst).sum

def weighted (l : List (ℚ × α)) (f : α → ℚ) : ℚ :=
  (l.map (fun p => p.1 * f p.2)).sum

/-- A list of nonnegative rational masses is sampled by successive normalized splits. -/
noncomputable def fromEntries (fallback : α) : List (ℚ × α) → Mix α
  | [] => .pure fallback
  | (w,a)::rest =>
    let t := weights ((w,a)::rest)
    if h : 0 ≤ (w / t : ℚ) ∧ w / t ≤ 1 then
      .blend ⟨((w/t : ℚ) : ℝ), by exact_mod_cast h⟩ (.pure a) (fromEntries fallback rest)
    else .pure fallback

theorem fromEntries_correct (fallback : α) (f : α → ℚ) (l : List (ℚ × α))
    (hw : ∀ p ∈ l, 0 ≤ p.1) :
    (weights l : ℝ) * (fromEntries fallback l).mean (fun a => (f a : ℝ)) =
      (weighted l f : ℝ) := by
  induction l with
  | nil => simp [weights, weighted]
  | cons p rest ih =>
    rcases p with ⟨w,a⟩
    have hrest : ∀ p ∈ rest, 0 ≤ p.1 := fun p hp => hw p (List.mem_cons_of_mem _ hp)
    have hr : 0 ≤ weights rest := List.sum_nonneg (fun x hx => by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      exact hrest p hp)
    have hw0 : 0 ≤ w := hw (w,a) (by simp)
    specialize ih hrest
    have ht : weights ((w,a)::rest) = w + weights rest := by simp [weights]
    have numerator : weighted ((w,a)::rest) f = w*f a + weighted rest f := by simp [weighted]
    rw [ht,numerator]
    by_cases hpos : 0 < w + weights rest
    · have hp : 0 ≤ w / weights ((w,a)::rest) ∧ w / weights ((w,a)::rest) ≤ 1 := by
        rw [ht]; exact ⟨div_nonneg hw0 hpos.le, (div_le_one hpos).mpr (by linarith)⟩
      simp only [fromEntries, dif_pos hp, Mix.mean, ht, Rat.cast_add, Rat.cast_mul, Rat.cast_div]
      have hn : (w : ℝ) + (weights rest : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [ht] at hp
      simp only [dif_pos hp, Mix.mean]
      rw [← ih]
      field_simp [hn]
    · have hz : w = 0 := by linarith
      have hzr : weights rest = 0 := by linarith
      simp [hz,hzr] at ih ⊢
      exact ih

noncomputable def mergeAtom (r : ℕ) (a b : Atom r) :=
  fromEntries a (entries r a b)

noncomputable def merge (a b : Mix (Atom r)) :=
  a.bind fun x => b.bind fun y => mergeAtom r x y

def GoodTable (r : ℕ) : Prop :=
  ∀ a b : Atom r,
    (∀ p ∈ entries r a b, 0 ≤ p.1) ∧ weights (entries r a b) = 1 ∧
    (score r a + score r b) / 2 ≤ weighted (entries r a b) (score r)

instance (r : ℕ) : Decidable (GoodTable r) := by unfold GoodTable; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem small_tables (r : ℕ) (h1 : 2 ≤ r) (h2 : r ≤ 5) : GoodTable r := by
  interval_cases r <;> decide +kernel

theorem mergeAtom_bound (h : GoodTable r) (a b : Atom r) :
    (accuracy r a + accuracy r b)/2 ≤ (mergeAtom r a b).mean (accuracy r) := by
  obtain ⟨hp,hm,hv⟩ := h a b
  have eqn := fromEntries_correct a (score r) (entries r a b) hp
  rw [hm] at eqn
  simp only [Rat.cast_one, one_mul] at eqn
  change _ ≤ (fromEntries a (entries r a b)).mean (fun a => ((score r a : ℚ) : ℝ))
  rw [eqn]
  unfold accuracy
  exact_mod_cast hv

theorem merge_bound (h : GoodTable r) (a b : Mix (Atom r)) :
    (a.mean (accuracy r) + b.mean (accuracy r))/2 ≤ (merge a b).mean (accuracy r) := by
  simp only [merge, Mix.mean_bind]
  calc
    _ = a.mean (fun x => b.mean (fun y => (accuracy r x + accuracy r y)/2)) := by
      have hinner (x : Atom r) :
          b.mean (fun y => (accuracy r x + accuracy r y)/2) =
          (1/2) * b.mean (accuracy r) + (1/2) * accuracy r x := by
        rw [← b.affine (1/2) ((1/2) * accuracy r x) (accuracy r)]
        apply b.congr_mean
        intro; ring
      simp_rw [hinner]
      apply Eq.symm
      calc
        _ = a.mean (fun x => (1/2) * accuracy r x + (1/2) * b.mean (accuracy r)) := by
          apply a.congr_mean; intro; ring
        _ = _ := by rw [a.affine]; ring
    _ ≤ _ := a.mono (fun x => b.mono (mergeAtom_bound h x))

inductive Tree
  | leaf
  | fork (leftEdge rightEdge : Prob) (left right : Tree)

noncomputable def law (r : ℕ) (hr : 0 < r) : Tree → Mix (Atom r)
  | .leaf => .pure (⟨0,hr⟩,true)
  | .fork p q a b => merge (stem p (law r hr a)) (stem q (law r hr b))

noncomputable def coin (r : ℕ) : Tree → ℝ
  | .leaf => 1
  | .fork p q a b => (transfer r p.val (coin r a) + transfer r q.val (coin r b))/2

theorem all_trees (r : ℕ) (h1 : 2 ≤ r) (h2 : r ≤ 5) (t : Tree) :
    coin r t ≤ (law r (by omega) t).mean (accuracy r) := by
  induction t with
  | leaf => simp [coin, law, Mix.mean, accuracy, score, size]
  | fork p q a b ha hb =>
    apply le_trans _ (merge_bound (small_tables r h1 h2) _ _)
    rw [stem_accuracy, stem_accuracy]
    simp only [coin, transfer]
    linarith [mul_le_mul_of_nonneg_left ha p.property.1, mul_le_mul_of_nonneg_left hb q.property.1]


/-- Probability of a specified match / specified mismatch in a symmetric edge. -/
noncomputable def same (r s : ℝ) := (1+(r-1)*s)/r
noncomputable def other (r s : ℝ) := (1-s)/r

/-- Direct probability calculation on (a,(b,c)). The four cherry events are
singleton/pair crossed with containing/excluding the true root state. -/
noncomputable def tripodMP (r x y u v : ℝ) : ℝ :=
  let q := same r x
  let p := other r x
  let h := same r y
  let singleton := same r u * same r v + (r-1)*other r u*other r v
  let hitOne := h*same r u*same r v + (1-h)*other r u*other r v
  let hitTwo := h*(same r u*(1-same r v)+(1-same r u)*same r v) +
       (1-h)*(other r u*(1-other r v)+(1-other r u)*other r v)
  hitOne*(q+(r-1)*p/2) + (singleton-hitOne)*q/2 +
    hitTwo*(q+(r-2)*p/3) + (1-singleton-hitTwo)*q/3

noncomputable def tripodCoin (r x y u v : ℝ) : ℝ :=
  same r x / 2 + same r (y*u) / 4 + same r (y*v) / 4

theorem tripod_identity (r x y u v : ℝ) (hr : r ≠ 0) :
    tripodMP r x y u v - tripodCoin r x y u v =
    (r-1)/(12*r^2) * (2*x*(1-u*v)*(5-r) + y*(u+v-2*u*v)*(r-2)*(1+4*x)) := by
  unfold tripodMP tripodCoin same other
  field_simp [hr]
  ring

theorem negative_all_large (r : ℕ) (hr : 6 ≤ r) :
    tripodMP r (3/4) (1/4) (1/5) (1/5) < tripodCoin r (3/4) (1/4) (1/5) (1/5) := by
  have h : (6 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : (0 : ℝ) < r := by linarith
  apply sub_neg.mp
  rw [tripod_identity _ _ _ _ _ hpos.ne']
  apply mul_neg_of_pos_of_neg
  · exact div_pos (by linarith) (by positivity)
  · linarith

theorem clock_identity (r y z : ℝ) (hr : r ≠ 0) :
    tripodMP r (y*z) y z z - tripodCoin r (y*z) y z z =
      (y*z)*(1-z)*(r-1)/(6*r^2) * (3-(r-5)*z+4*(y*z)*(r-2)) := by
  rw [tripod_identity _ _ _ _ _ hr]
  ring

theorem clock_tripod_positive (r y z : ℝ) (hr : 2 ≤ r) (hr8 : r ≤ 8)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    tripodCoin r (y*z) y z z ≤ tripodMP r (y*z) y z z := by
  apply sub_nonneg.mp
  rw [clock_identity _ _ _ (by linarith)]
  apply mul_nonneg
  · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hy hz) (by linarith)) (by linarith))
      (by positivity)
  · have hA : 0 ≤ (8-r)*z := mul_nonneg (by linarith) hz
    have hB : 0 ≤ (y*z)*(r-2) := mul_nonneg (mul_nonneg hy hz) (by linarith)
    linarith

theorem clock_negative_all_large (r : ℕ) (hr : 9 ≤ r) :
    tripodMP r (1/64) (1/56) (7/8) (7/8) < tripodCoin r (1/64) (1/56) (7/8) (7/8) := by
  have h : (9 : ℝ) ≤ r := by exact_mod_cast hr
  apply sub_neg.mp
  rw [tripod_identity _ _ _ _ _ (by linarith)]
  apply mul_neg_of_pos_of_neg
  · have hpos : (0 : ℝ) < r := by linarith
    exact div_pos (by linarith) (by positivity)
  · linarith

theorem literal_six_state_probabilities :
    tripodMP 6 (3/4) (1/4) (1/5) (1/5) = 269/540 ∧
    tripodCoin 6 (3/4) (1/4) (1/5) (1/5) = 1/2 := by
  norm_num [tripodMP, tripodCoin, same, other]


/-- Sharp global minimization of the clock tripod gap, after removing its
positive factor (r-1)/(6*r^2).  Here L=r-8, A=r-5, B=r-2. -/
theorem clock_minimum_polynomial (A B L x z : ℝ) (hAL : A = L+3)
    (hL : 0 < L) (hB : 0 < B) (hx : 0 ≤ x) (hz : z ≤ 1) :
    -(L^3) ≤ 108*A*B * (x*(1-z)*(3-A*z+4*B*x)) := by
  let u := A*z-3
  have hA : 0 < A := by linarith
  have hz' : 0 ≤ 1-z := by linarith
  by_cases hu : 0 ≤ u
  · have hc : 0 ≤ (2*L-3*u)^2 * (L+3*u) := mul_nonneg (sq_nonneg _) (by linarith)
    have hs : 0 ≤ 27*(A*(1-z))*(8*B*x-u)^2 :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hA.le hz')) (sq_nonneg _)
    have cert : 4*(108*A*B*(x*(1-z)*(3-A*z+4*B*x))+L^3) =
        (2*L-3*u)^2*(L+3*u) + 27*(A*(1-z))*(8*B*x-u)^2 := by
      dsimp [u]; rw [hAL]; ring
    linarith only [cert, hc, hs]
  · have hv : 0 ≤ 3-A*z+4*B*x := by
      have hh : A*z-3 < 0 := lt_of_not_ge hu
      linarith [mul_nonneg hB.le hx]
    exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)

theorem clock_minimum_attained (A B L : ℝ) (hAL : A = L+3)
    (hL : 0 < L) (hB : 0 < B) :
    let x := L/(12*B)
    let z := (2*A+3)/(3*A)
    108*A*B*(x*(1-z)*(3-A*z+4*B*x)) = -(L^3) := by
  dsimp
  have hA : A ≠ 0 := by linarith
  field_simp [hA, hB.ne']
  rw [hAL]
  ring


theorem nonclock_minimum (r x y u v : ℝ) (hr : 6 ≤ r)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    -(r-1)*(r-5)/(6*r^2) ≤ tripodMP r x y u v - tripodCoin r x y u v := by
  rw [tripod_identity _ _ _ _ _ (by linarith)]
  have ht : x*(1-u*v) ≤ 1 := by
    nlinarith only [hx1, mul_nonneg hx (mul_nonneg hu hv)]
  have ht' : 0 ≤ (1-x*(1-u*v))*(r-5) := mul_nonneg (by linarith) (by linarith)
  have hq : 0 ≤ u+v-2*u*v := by
    nlinarith only [mul_nonneg hu (sub_nonneg.mpr hv1), mul_nonneg hv (sub_nonneg.mpr hu1)]
  have hy' : 0 ≤ y*(u+v-2*u*v)*(r-2)*(1+4*x) :=
    mul_nonneg (mul_nonneg (mul_nonneg hy hq) (by linarith)) (by linarith)
  calc
    _ = (r-1)/(12*r^2) * (-2*(r-5)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [ht',hy']) (by
      exact div_nonneg (by linarith) (by positivity))

theorem nonclock_minimum_boundary (r : ℝ) (hr : 6 ≤ r) :
    tripodMP r 1 0 0 0 - tripodCoin r 1 0 0 0 = -(r-1)*(r-5)/(6*r^2) := by
  rw [tripod_identity _ _ _ _ _ (by linarith)]
  ring

/-- The optimal deficit in units of the actual clock-tripod accuracy gap. -/
theorem clock_sharp_lower (r y z : ℝ) (hr : 9 ≤ r) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    -(r-1)*(r-8)^3/(648*r^2*(r-5)*(r-2)) ≤
      tripodMP r (y*z) y z z - tripodCoin r (y*z) y z z := by
  rw [clock_identity _ _ _ (by linarith)]
  have hA : 0 < r-5 := by linarith
  have hB : 0 < r-2 := by linarith
  have hr0 : 0 < r := by linarith
  have hscale : 0 < 108*(r-5)*(r-2) := by positivity
  have h := clock_minimum_polynomial (r-5) (r-2) (r-8) (y*z) z (by ring)
    (by linarith) hB (mul_nonneg hy hz) hz1
  have hl : -((r-8)^3)/(108*(r-5)*(r-2)) ≤
      (y*z)*(1-z)*(3-(r-5)*z+4*(r-2)*(y*z)) := by
    apply (div_le_iff₀ hscale).mpr
    linarith only [h]
  have hfac : 0 ≤ (r-1)/(6*r^2) := div_nonneg (by linarith) (by positivity)
  calc
    _ = (r-1)/(6*r^2)*(-((r-8)^3)/(108*(r-5)*(r-2))) := by
      field_simp [hr0.ne', hA.ne', hB.ne']
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hl hfac).trans_eq (by ring)

end Fitch
