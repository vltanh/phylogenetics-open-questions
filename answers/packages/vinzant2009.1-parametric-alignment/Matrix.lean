import Affine
import Alignment

/-! Full symmetric scoring in normalized coordinates. Variable extension
costs can be handled by the certified scalar affine recurrence after adding a
constant depending only on the two input rows. -/
namespace ParametricAlignment.Matrix
open List Affine

def cost (c : α → α → Nat) (e : α → Nat) (g : Nat) : State → List (Col α) → Nat
  | _, [] => 0
  | _, .diag a b :: t => c a b + cost c e g .neutral t
  | s, .del a :: t => e a + fee g s .del + cost c e g .del t
  | s, .ins b :: t => e b + fee g s .ins + cost c e g .ins t

def shifted (c : α → α → Nat) (δ : α → Nat) (a b : α) := c a b + δ a + δ b

theorem scalar_translation (c : α → α → Nat) (e δ : α → Nat) (E g : Nat)
    (he : ∀ a, e a + δ a = E) (s : State) (t : List (Col α)) :
    Affine.cost (shifted c δ) E g s t =
      cost c e g s t + mass δ (top t) + mass δ (bottom t) := by
  induction t generalizing s with
  | nil => simp [Affine.cost, cost, mass, top, bottom]
  | cons p t ih =>
    cases p with
    | diag a b => simp only [Affine.cost, cost, top, bottom, mass, shifted, ih]; omega
    | del a => have := he a; simp only [Affine.cost, cost, top, bottom, mass, ih]; omega
    | ins b => have := he b; simp only [Affine.cost, cost, top, bottom, mass, ih]; omega

def optimum (c : α → α → Nat) (δ : α → Nat) (E g : Nat) (x y : List α) :=
  distance (shifted c δ) E g .neutral x y - (mass δ x + mass δ y)

theorem optimum_exact (c : α → α → Nat) (e δ : α → Nat) (E g : Nat)
    (he : ∀ a, e a + δ a = E) (x y : List α) :
    (∃ t, top t = x ∧ bottom t = y ∧ cost c e g .neutral t = optimum c δ E g x y) ∧
    ∀ t, top t = x → bottom t = y → optimum c δ E g x y ≤ cost c e g .neutral t := by
  constructor
  · obtain ⟨t,hx,hy,h⟩ := distance_attained (shifted c δ) E g .neutral x y
    have w := scalar_translation c e δ E g he .neutral t
    rw [hx,hy,h] at w
    exact ⟨t,hx,hy,by unfold optimum; omega⟩
  · intro t hx hy
    have l := distance_le_cost (shifted c δ) E g .neutral t
    rw [scalar_translation c e δ E g he, hx, hy] at l
    unfold optimum; omega

private theorem scalar_cons {α : Type} (c : α → α → Nat) (E g : Nat) (a : α)
    (hgap : c a a ≤ 2*E) (hleft : ∀ b, c a a ≤ c b a) (hright : ∀ b, c a a ≤ c a b)
    (x y : List α) :
    distance c E g .neutral (a::x) (a::y) = c a a + distance c E g .neutral x y := by
  apply Nat.le_antisymm
  · rw [distance]; exact Nat.min_le_left .. 
  · obtain ⟨t,ht,hb,hc⟩ := distance_attained c E g .neutral (a::x) (a::y)
    obtain ⟨u,ut,ub,hu⟩ := peel_with_credit c E g t ht hb (c a a) hgap hleft hright
    have h := distance_le_cost c E g .neutral u
    rw [ut,ub] at h
    omega

private theorem opt_prefix {α : Type} (c : α → α → Nat) (e δ : α → Nat) (E g : Nat)
    (he : ∀ a, e a + δ a = E) (hdiag : ∀ a, c a a = 0)
    (hleft : ∀ a b, e b ≤ e a + c b a) (hright : ∀ a b, e b ≤ e a + c a b)
    (p x y : List α) : optimum c δ E g (p ++ x) (p ++ y) = optimum c δ E g x y := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ha := he a
    have hsc := scalar_cons (shifted c δ) E g a
      (by simp [shifted, hdiag]; omega)
      (fun b => by have := hleft a b; have := he b; simp [shifted,hdiag]; omega)
      (fun b => by have := hright a b; have := he b; simp [shifted,hdiag]; omega)
      (p++x) (p++y)
    rw [← ih]
    simp only [cons_append, optimum, hsc, shifted, hdiag, mass]
    omega

private theorem mass_rev (f : α → Nat) (xs : List α) : mass f xs.reverse = mass f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [reverse_cons,mass,ih,Nat.add_comm]

private theorem opt_reverse {α : Type} (c : α → α → Nat) (δ : α → Nat) (E g : Nat)
    (x y : List α) : optimum c δ E g x.reverse y.reverse = optimum c δ E g x y := by
  simp [optimum, distance_reverse, mass_rev]

theorem full_matrix_flanks {α : Type} (c : α → α → Nat) (e δ : α → Nat) (E g : Nat)
    (he : ∀ a, e a + δ a = E) (hdiag : ∀ a, c a a = 0)
    (hleft : ∀ a b, e b ≤ e a + c b a) (hright : ∀ a b, e b ≤ e a + c a b)
    (p x y q : List α) :
    optimum c δ E g (p ++ x ++ q) (p ++ y ++ q) = optimum c δ E g x y := by
  rw [append_assoc, append_assoc, opt_prefix c e δ E g he hdiag hleft hright,
    ← opt_reverse, reverse_append, reverse_append, opt_prefix c e δ E g he hdiag hleft hright,
    opt_reverse]

/-- Each intervening asymmetric slice must pay its weighted length difference
plus all its gap openings. This also covers matched flank fragments. -/
theorem imbalance (c : α → α → Nat) (e : α → Nat) (g : Nat)
    (h : ∀ a b, e a ≤ c a b + e b) (s : State) (t : List (Col α)) :
    mass e (top t) + g * runs s t ≤ cost c e g s t + mass e (bottom t) := by
  induction t generalizing s with
  | nil => simp [top,bottom,mass,cost,runs]
  | cons p t ih =>
    cases p with
    | diag a b => have := h a b; have := ih .neutral
                  simp only [top,bottom,mass,cost,runs]; omega
    | del a => have := ih .del
               cases s <;> simp [top,bottom,mass,cost,runs,fee,Nat.mul_add] at * <;> omega
    | ins b => have := ih .ins
               cases s <;> simp [top,bottom,mass,cost,runs,fee,Nat.mul_add] at * <;> omega

def rawScore (u : α → α → Int) (ext opening : Int) : State → List (Col α) → Int
  | _, [] => 0
  | _, .diag a b :: t => u a b + rawScore u ext opening .neutral t
  | s, .del _ :: t => rawScore u ext opening .del t - ext -
      (if s = .del then 0 else opening)
  | s, .ins _ :: t => rawScore u ext opening .ins t - ext -
      (if s = .ins then 0 else opening)

def rowWeight (w : α → Int) : List α → Int
  | [] => 0
  | a :: t => w a + rowWeight w t

/-- Signed raw substitution tables (including favorable substitutions) and
the normalized variable-extension costs rank every path in the same order.
The factor two permits odd diagonal entries. -/
theorem raw_normalization (u : α → α → Int) (ext opening : Int)
    (c : α → α → Nat) (e : α → Nat) (g : Nat)
    (hc : ∀ a b, (c a b : Int) = u a a + u b b - 2 * u a b)
    (he : ∀ a, (e a : Int) = 2 * ext + u a a) (hg : (g : Int) = 2 * opening)
    (s : State) (t : List (Col α)) :
    (cost c e g s t : Int) + 2 * rawScore u ext opening s t =
      rowWeight (fun a => u a a) (top t) + rowWeight (fun a => u a a) (bottom t) := by
  induction t generalizing s with
  | nil => simp [cost,rawScore,top,bottom,rowWeight]
  | cons p t ih =>
    cases p with
    | diag a b =>
      have := ih .neutral
      simp only [cost,rawScore,top,bottom,rowWeight,Int.natCast_add,hc]; omega
    | del a =>
      have := ih .del
      cases s <;> simp [cost,rawScore,top,bottom,rowWeight,fee,he,hg] at * <;> omega
    | ins b =>
      have := ih .ins
      cases s <;> simp [cost,rawScore,top,bottom,rowWeight,fee,he,hg] at * <;> omega

/-- Diagonal benefit relative to deleting and inserting all positions. -/
def gain (c : α → α → Int) (e : α → Int) : List (Col α) → Int
  | [] => 0
  | .diag a b :: t => e a + e b - c a b + gain c e t
  | .del _ :: t | .ins _ :: t => gain c e t

inductive Tagged (α : Type) where | marker | payload (a : α)
  deriving DecidableEq

def residue (m : α) : Tagged α → α
  | .marker => m
  | .payload a => a

def countMarker : Tagged α → Nat
  | .marker => 1
  | .payload _ => 0

/-- Number of exact matches of a marker-tract letter to a payload letter. -/
def cross [DecidableEq α] (m : α) : List (Col (Tagged α)) → Nat
  | [] => 0
  | .diag .marker (.payload a) :: t | .diag (.payload a) .marker :: t =>
    (if a = m then 1 else 0) + cross m t
  | _ :: t => cross m t

def deficit [DecidableEq α] (m : α) (c : α → α → Int) (e : α → Int) :
    List (Col (Tagged α)) → Int
  | [] => 0
  | .diag .marker (.payload a) :: t => (if a = m then 0 else c m a - e a) + deficit m c e t
  | .diag (.payload a) .marker :: t => (if a = m then 0 else c a m - e a) + deficit m c e t
  | _ :: t => deficit m c e t

def separated : List (Col (Tagged α)) → Prop
  | [] => True
  | .diag (.payload _) (.payload _) :: _ => False
  | _ :: t => separated t

theorem marker_budget [DecidableEq α] (m : α) (c : α → α → Int) (e : α → Int)
    (hm : 0 ≤ e m) (hzero : c m m = 0) (t : List (Col (Tagged α))) (hs : separated t) :
    gain (fun a b => c (residue m a) (residue m b)) (fun a => e (residue m a)) t +
      deficit m c e t ≤
      (mass countMarker (top t) + mass countMarker (bottom t) : Int) * e m +
        (cross m t : Int) * e m := by
  induction t with
  | nil => simp [gain,deficit,top,bottom,mass,cross]
  | cons p t ih =>
    cases p with
    | diag a b =>
      cases a <;> cases b <;> simp only [separated] at hs
      all_goals try contradiction
      all_goals have h := ih hs
      all_goals first
        | rename_i b; by_cases hb : b = m <;>
            simp [gain,deficit,top,bottom,mass,cross,residue,countMarker,hzero,hb,Int.add_mul] at * <;> omega
        | simp [gain,deficit,top,bottom,mass,cross,residue,countMarker,hzero,Int.add_mul] at *; omega
    | del a => have h := ih hs
               cases a <;> simp [gain,deficit,top,bottom,mass,cross,countMarker,Int.add_mul] at * <;> omega
    | ins b => have h := ih hs
               cases b <;> simp [gain,deficit,top,bottom,mass,cross,countMarker,Int.add_mul] at * <;> omega

/-- Once the intervening stretches pay one opening each, extra exact
matches to isolated payload markers cannot improve the marker alternative. -/
theorem marker_charge (benefit loss opening markerWeight length events openings : Int)
    (hbudget : benefit + loss ≤ (2 * length) * markerWeight + events * markerWeight)
    (hslices : (events + 2) * opening ≤ loss + openings * opening)
    (hevents : 0 ≤ events) (hopen : markerWeight ≤ opening) :
    benefit - openings * opening ≤ (2 * length) * markerWeight - 2 * opening := by
  have hm := Int.mul_le_mul_of_nonneg_left hopen hevents
  rw [Int.add_mul] at hslices
  omega

/-- If opening is cheaper than a marker residue, both payloads together
can supply at most twice their shared marker count in additional matches. -/
theorem marker_charge_both (benefit loss opening markerWeight length events openings count : Int)
    (hbudget : benefit + loss ≤ (2 * length) * markerWeight + events * markerWeight)
    (hslices : (events + 2) * opening ≤ loss + openings * opening)
    (hevents : 0 ≤ events) (hcap : events ≤ 2 * count) :
    benefit - openings * opening ≤ (2 * length) * markerWeight - 2 * opening +
      (2 * count) * max (markerWeight - opening) 0 := by
  by_cases h : markerWeight ≤ opening
  · have hb := marker_charge _ _ _ _ _ _ _ hbudget hslices hevents h
    simp [Int.max_eq_right (by omega : markerWeight - opening ≤ 0)]; exact hb
  · have ht := Int.mul_le_mul_of_nonneg_right hcap (by omega : 0 ≤ markerWeight - opening)
    simp only [Int.mul_sub] at ht
    rw [Int.add_mul] at hslices
    rw [Int.max_eq_left (by omega : 0 ≤ markerWeight - opening), Int.mul_sub]
    omega

end ParametricAlignment.Matrix
