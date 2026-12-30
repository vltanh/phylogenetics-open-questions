module

public import LocusQuartets.JointLaw
public import LocusQuartets.JointLabels
public import LocusQuartets.Exchange

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open Root

abbrev Vector := Split → ℝ

def compare (i j : Split) (f : ℝ → ℝ) (x : Vector) := f (x i - x j)

def centered (i : Split) : Vector := fun j => if i = j then 1 else 0

def star (F : Vector → ℝ) :=
  (F (centered .xy) + F (centered .xz) + F (centered .xw)) / 3

theorem star_law : Discrete star := by
  unfold star
  simp only [div_eq_inv_mul]
  exact (((Discrete.point _).add (Discrete.point _)).add (Discrete.point _)).scale (by norm_num)

theorem star_compare {i j : Split} (h : i ≠ j) (f : ℝ → ℝ) : star (compare i j f) = fair f := by
  cases i <;> cases j <;> first | contradiction | norm_num [compare,star,centered,fair]
  all_goals ring

theorem centered_compare {i j : Split} (h : i ≠ j) (f : ℝ → ℝ) :
    compare i j f (centered .xy) = f (sign (position i j)) := by
  cases i <;> cases j <;> first | contradiction | norm_num [compare,centered,sign,position]

theorem zero_compare (i j : Split) (f : ℝ → ℝ) :
    compare i j f 0 = f 0 := by simp [compare]

/-- Number the resolutions by the slot occupied by the affected pair. -/
def orient : Split → Split → Split
  | .xy, i => i
  | .xz, .xy => .xz
  | .xz, .xz => .xy
  | .xz, .xw => .xw
  | .xw, .xy => .xz
  | .xw, .xz => .xw
  | .xw, .xw => .xy

def ancestral (p : Pattern) (m : ℕ) (agg : Bool) (s : Split) (F : Vector → ℝ) :=
  ((histories (size m - 1) m).map (fun h =>
    (h.1:ℝ) * F (fun i => score p agg (orient s i) h.2 0 1))).sum / count m

theorem ancestral_law (p : Pattern) (m : ℕ) (agg : Bool) (s : Split) :
    Discrete (ancestral p m agg s) := by
  unfold ancestral
  simp only [div_eq_inv_mul]
  exact (Discrete.list _ _ _ (fun _ => Nat.cast_nonneg _)).scale (by positivity)

theorem ancestral_compare (p : Pattern) (m : ℕ) (agg : Bool) (s i j : Split) (f : ℝ → ℝ) :
    ancestral p m agg s (compare i j f) = rootTest p m agg (orient s i) (orient s j) f := rfl

variable (agg : Bool)

def solo (extra : Bool) := ancestral central (centralMask extra) agg .xy

def twin (a b : Bool) := ancestral doubles (mask a b) agg

theorem solo_compare (extra : Bool) {i j : Split} (h : i ≠ j) (f : ℝ → ℝ) :
    solo agg extra (compare i j f) = shared agg extra (position i j) f := by
  cases i <;> cases j <;> try first | contradiction | rfl
  · exact central_flip agg extra .xy .xz f
  · exact central_flip agg extra .xz .xy f
  · exact central_flip agg extra .xz .xw f

def slot (s i j : Split) :=
  if i = s then Split.xy else if j = s then .xz else .xw

theorem twin_compare (a b : Bool) (s : Split) {i j : Split} (h : i ≠ j) (f : ℝ → ℝ) :
    twin agg a b s (compare i j f) = distinct agg a b (slot s i j) f := by
  cases s <;> cases i <;> cases j <;>
    first | contradiction | rfl | exact doubles_flip agg a b .xy .xz f |
      exact doubles_flip agg a b .xz .xy f | exact doubles_flip agg a b .xz .xw f

theorem commute (s : Split) (f : ℝ → ℝ) :
    distinct agg true false s f = distinct agg false true s f := by
  cases s <;> exact doubles_comm agg true false _ _ f

/-- Each of the two mixed splits has two mixed pairs. The grouped split
has a pair of singletons and a pair of cherry blocks. -/
def sixPairs (F : Vector → ℝ) :=
  2 * twin agg false true .xy F + twin agg false false .xz F + twin agg true true .xz F +
    2 * twin agg false true .xw F

theorem sixPairs_law : Discrete (sixPairs agg) := by
  have h (a b : Bool) (s : Split) : Discrete (twin agg a b s) := ancestral_law _ _ _ _
  exact ((((h _ _ _).scale (show (0:ℝ) ≤ 2 by norm_num)).add (h _ _ _)).add (h _ _ _)).add
    ((h _ _ _).scale (show (0:ℝ) ≤ 2 by norm_num))

theorem fits_ne {q : Profile} {i j : Split} (h : fits q i j = true) : i ≠ j := by
  intro he
  subst j
  have hn : (i != i) = false := by cases i <;> decide
  simp only [fits,hn,Bool.false_and,Bool.false_eq_true] at h

private theorem pairs_identity (D : Bool → Bool → Split → ℝ)
    (h : ∀ s, D true false s = D false true s)
    {q : Profile} {i j : Split} (hv : fits q i j = true) :
    2 * D false true (slot .xy i j) + D false false (slot .xz i j) +
      D true true (slot .xz i j) + 2 * D false true (slot .xw i j) =
    D q.x q.y .xy + D q.z q.w .xy + D q.x q.z .xz + D q.y q.w .xz +
      D q.x q.w .xw + D q.y q.z .xw := by
  obtain ⟨x,y,z,w⟩ := q
  cases x <;> cases y <;> cases z <;> cases w <;> cases i <;> cases j <;>
    first | exact False.elim (absurd hv (by decide)) | (simp only [h,slot]; norm_num; ring)

theorem sixPairs_compare {q : Profile} {i j : Split} (h : fits q i j = true) (f : ℝ → ℝ) :
    sixPairs agg (compare i j f) = q.pairSum agg f := by
  simp only [sixPairs,twin_compare _ _ _ _ (fits_ne h)]
  exact pairs_identity (fun a b s => distinct agg a b s f) (fun s => commute agg s f) h

end LocusQuartets.Coupling
