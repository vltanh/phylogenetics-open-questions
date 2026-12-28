import Mathlib

/-! Definitions copied without alteration into the independent Palomar challenge.
Counts store the numbers of *extra* lineages, so every colour is present.
The library is a source-reviewed, uncompiled Lean draft.
-/
namespace GlassSampling

noncomputable section

open Polynomial

abbrev Counts := (ℕ × ℕ) × ℕ
abbrev Poly := Polynomial ℝ

def downA (s : Counts) : Counts := ((s.1.1 - 1, s.1.2), s.2)
def downB (s : Counts) : Counts := ((s.1.1, s.1.2 - 1), s.2)
def downC (s : Counts) : Counts := (s.1, s.2 - 1)

def withinA (s : Counts) : ℝ := (s.1.1 : ℝ) * ((s.1.1 : ℝ) + 1) / 2
def withinB (s : Counts) : ℝ := (s.1.2 : ℝ) * ((s.1.2 : ℝ) + 1) / 2
def withinC (s : Counts) : ℝ := (s.2 : ℝ) * ((s.2 : ℝ) + 1) / 2
def goodRate (s : Counts) : ℝ := ((s.1.1 : ℝ) + 1) * ((s.1.2 : ℝ) + 1)
def badRate (s : Counts) : ℝ := ((s.2 : ℝ) + 1) * (((s.1.1 : ℝ) + 1) + ((s.1.2 : ℝ) + 1))
def totalRate (s : Counts) : ℝ :=
  ((s.1.1 : ℝ) + s.1.2 + s.2 + 3) * ((s.1.1 : ℝ) + s.1.2 + s.2 + 2) / 2

def within (s t : Counts) : ℝ :=
  (if t = downA s then withinA s else 0) +
  (if t = downB s then withinB s else 0) +
  (if t = downC s then withinC s else 0)

def box (a b c : ℕ) : Finset Counts :=
  ((Finset.range (a + 1)).product (Finset.range (b + 1))).product (Finset.range (c + 1))

def Closed (U : Finset Counts) : Prop :=
  ∀ s ∈ U, downA s ∈ U ∧ downB s ∈ U ∧ downC s ∈ U

noncomputable def euler (p : Poly) : Poly := X * p.derivative
noncomputable def area (p : Poly) : ℝ := p.sum (fun n a => a / n)
noncomputable def trace (p : Poly) (t : ℝ) : ℝ := p.eval (Real.exp (-t))

noncomputable def stateFlow (U : Finset Counts) (P : Counts → Poly) (s : Counts) : Poly :=
  C (totalRate s) * P s - ∑ u ∈ U, C (within u s) * P u

/-- Finite, checkable coefficient equations, not an assumed probability answer. -/
def Certificate (U : Finset Counts) (ρ : Counts → ℝ) (P : Counts → Poly) : Prop :=
  ∀ s ∈ U, (P s).eval 1 = ρ s ∧ (P s).coeff 0 = 0 ∧ euler (P s) = stateFlow U P s

structure Marked where
  survival : Poly
  good : Poly
  bad : Poly

noncomputable def mark (U : Finset Counts) (P : Counts → Poly) : Marked where
  survival := ∑ s ∈ U, P s
  good := ∑ s ∈ U, C (goodRate s) * P s
  bad := ∑ s ∈ U, C (badRate s) * P s

noncomputable def unit : Marked := ⟨1, 0, 0⟩
noncomputable def join (p q : Marked) : Marked :=
  ⟨p.survival * q.survival,
   p.good * q.survival + p.survival * q.good,
   p.bad * q.survival + p.survival * q.bad⟩
noncomputable def combine : List Marked → Marked
  | [] => unit
  | p :: ps => join p (combine ps)

def Conserves (p : Marked) : Prop := euler p.survival = p.good + p.bad
def Vanishes (p : Marked) : Prop :=
  p.survival.coeff 0 = 0 ∧ p.good.coeff 0 = 0 ∧ p.bad.coeff 0 = 0

noncomputable def totalSuccess (p : Marked) : ℝ := 1 - p.survival.eval 1 + area p.good
noncomputable def totalError (p : Marked) : ℝ := area p.bad

noncomputable def sourcePoly (terms : List (ℕ × ℝ)) : Poly :=
  (terms.map (fun z => C z.2 * X ^ z.1)).sum
noncomputable def flowPoly (q : ℕ) (terms : List (ℕ × ℝ)) : Poly :=
  (terms.map (fun z => C (z.2 / ((q : ℝ) - z.1)) * (X ^ z.1 - X ^ q))).sum

/-- Integer exponent binom(m+3,2), defined without natural-number division. -/
def kingmanExponent : ℕ → ℕ
  | 0 => 3
  | n + 1 => kingmanExponent n + n + 3

def countExponent (s : Counts) : ℕ := kingmanExponent (s.1.1 + s.1.2 + s.2)

noncomputable def children (s : Counts) : List (ℝ × Counts) :=
  ((if s.1.1 = 0 then [] else [(withinA s, downA s)]) ++
  (if s.1.2 = 0 then [] else [(withinB s, downB s)])) ++
  (if s.2 = 0 then [] else [(withinC s, downC s)])

def Bounded (p : Poly) (q : ℕ) : Prop := ∀ n, q < n → p.coeff n = 0

noncomputable def truncate (q : ℕ) (p : Poly) : Poly :=
  ∑ n ∈ Finset.range q, C (p.coeff n) * X ^ n

noncomputable def lowerFlow (q : ℕ) (p : Poly) : Poly :=
  ∑ n ∈ Finset.range q,
    C (p.coeff n / ((q : ℝ) - n)) * (X ^ n - X ^ q)

/-- A finite-depth count recursion; branching may be arbitrary but finite. -/
structure Triangular (α : Type*) where
  exponent : α → ℕ
  edges : α → List (ℝ × α)
  lower : ∀ s, ∀ e ∈ edges s, exponent e.2 < exponent s
  positive : ∀ s, 0 < exponent s

noncomputable def build {α : Type*} (D : Triangular α) (seed : α → ℝ) (s : α) : Poly :=
  C (seed s) * X ^ D.exponent s +
    ((D.edges s).attach.map (fun e =>
      C e.val.1 * lowerFlow (D.exponent s) (build D seed e.val.2))).sum
termination_by D.exponent s
decreasing_by exact D.lower s e.val e.property

def Backward {α : Type*} (D : Triangular α) (seed : α → ℝ) (P : α → Poly) : Prop :=
  ∀ s, (P s).eval 1 = seed s ∧
    euler (P s) = C (D.exponent s : ℝ) * P s -
      ((D.edges s).attach.map (fun e => C e.val.1 * P e.val.2)).sum

noncomputable def weightedMark {α : Type*} (U : Finset α) (ρ : α → ℝ)
    (S G E : α → Poly) : Marked :=
  ⟨∑ s ∈ U, C (ρ s) * S s,
   ∑ s ∈ U, C (ρ s) * G s,
   ∑ s ∈ U, C (ρ s) * E s⟩

/-- A GLASS triple is correct exactly when some AB time precedes every C-crossing time.
The lists contain pairwise coalescence times, over every sampled locus.
-/
def Wins (ab wrong : List ℝ) : Prop :=
  ∃ t ∈ ab, ∀ u ∈ wrong, t < u

/-- First-event recursion with one A, one B, and m+1 C lineages at the root. -/
noncomputable def outgroupRescue : ℕ → ℝ
  | 0 => 1 / 3
  | m + 1 =>
    (1 + (((m : ℝ) + 2) * (m + 1) / 2) * outgroupRescue m) /
      (((m : ℝ) + 4) * (m + 3) / 2)

/-- One-locus root rescue, by the actual three-colour first-event recursion.
Fuel is the total number of removable extra lineages, and every nonzero
transition consumes one.  The 0 case is the terminal (1,1,1) race.
-/
noncomputable def rescueFuel : ℕ → Counts → ℝ
  | 0, s => goodRate s / totalRate s
  | n + 1, s =>
    (goodRate s + withinA s * rescueFuel n (downA s) +
      withinB s * rescueFuel n (downB s) + withinC s * rescueFuel n (downC s)) /
      totalRate s
noncomputable def rootRescue (s : Counts) : ℝ :=
  rescueFuel (s.1.1 + s.1.2 + s.2) s

/-- No-AB probabilities for two sampled A and two sampled B, after their
terminal branches with exp(-length)=x and their shared branch with factor y.
Index 0 means one lineage and index 1 means two lineages.
-/
noncomputable def abTwo (x y : ℝ) (i j : Fin 2) : ℝ :=
  if i = 1 ∧ j = 1 then x ^ 2 * y ^ 6
  else if i = 1 ∨ j = 1 then
    x * (1 - x) * y ^ 3 + x ^ 2 * (y ^ 3 - y ^ 6) / 3
  else
    (1 - x) ^ 2 * y + x * (1 - x) * (y - y ^ 3) +
      x ^ 2 * ((y - y ^ 3) / 3 - 2 * (y - y ^ 6) / 15)

noncomputable def abPoly (x : ℝ) (i j : Fin 2) : Poly :=
  if i = 1 ∧ j = 1 then C (x ^ 2) * X ^ 6
  else if i = 1 ∨ j = 1 then
    C (x * (1 - x)) * X ^ 3 + C (x ^ 2 / 3) * (X ^ 3 - X ^ 6)
  else
    C ((1 - x) ^ 2) * X + C (x * (1 - x)) * (X - X ^ 3) +
      C (x ^ 2 / 3) * (X - X ^ 3) - C (2 * x ^ 2 / 15) * (X - X ^ 6)

noncomputable def cTwo (x y : ℝ) (k : Fin 2) : ℝ :=
  if k = 1 then x * y else 1 - x * y

/-- Actual finite state sum, including unsuccessful pre-root mass only. -/
noncomputable def doubledError (x y : ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
    abTwo x y i j * cTwo x y k * (1 - rootRescue ((i.val, j.val), k.val))

noncomputable def doubledPolynomial (x y : ℝ) : ℝ :=
  y * (20*x^3*y^6 - 26*x^3*y^3 + 6*x^3*y +
    55*x^2*y^5 + 39*x^2*y^3 - 100*x^2*y^2 - 30*x^2*y + 36*x^2 +
    150*x*y^2 + 30*x*y - 180*x + 180) / 270

noncomputable def twoLocusError (y : ℝ) : ℝ := (2 / 3) * y ^ 2

noncomputable def phaseCubic (x : ℝ) : ℝ := 2*x^3 + 83*x^2 - 4080*x + 2880

end
end GlassSampling

/-! Independent targets; only these intentional challenge holes remain. -/
namespace GlassSamplingChallenge
open GlassSampling Polynomial MeasureTheory

theorem build_spec {α : Type*} (D : Triangular α) (seed : α → ℝ) (s : α) :
    Bounded (build D seed s) (D.exponent s) ∧
    (build D seed s).coeff 0 = 0 ∧
    (build D seed s).eval 1 = seed s ∧
    euler (build D seed s) = C (D.exponent s : ℝ) * build D seed s -
      ((D.edges s).attach.map (fun e => C e.val.1 * build D seed e.val.2)).sum := by
  sorry

theorem backward_unique {α : Type*} (D : Triangular α) (seed : α → ℝ)
    (P Q : α → Poly) (hP : Backward D seed P) (hQ : Backward D seed Q) : P = Q := by
  sorry

theorem count_rate (s : Counts) : (countExponent s : ℝ) = totalRate s := by
  sorry

theorem rate_partition (s : Counts) :
    totalRate s = goodRate s + badRate s + withinA s + withinB s + withinC s := by
  sorry

theorem kingman_spectral_family :
    ∃ D : Triangular Counts, D.exponent = countExponent ∧ D.edges = children ∧
      Backward D (fun _ => 1) (build D (fun _ => 1)) ∧
      Backward D goodRate (build D goodRate) ∧
      Backward D badRate (build D badRate) ∧
      (∀ s, euler (build D (fun _ => 1) s) = build D goodRate s + build D badRate s) := by
  sorry

theorem weighted_conserves {α : Type*} (U : Finset α) (ρ : α → ℝ)
    (S G E : α → Poly) (h : ∀ s ∈ U, euler (S s) = G s + E s) :
    Conserves (weightedMark U ρ S G E) := by
  sorry

theorem weighted_vanishes {α : Type*} (U : Finset α) (ρ : α → ℝ)
    (S G E : α → Poly)
    (h : ∀ s ∈ U, (S s).coeff 0 = 0 ∧ (G s).coeff 0 = 0 ∧ (E s).coeff 0 = 0) :
    Vanishes (weightedMark U ρ S G E) := by
  sorry

theorem area_euler (p : Poly) : area (euler p) = p.eval 1 - p.coeff 0 := by
  sorry

theorem area_integral (p : Poly) (h0 : p.coeff 0 = 0) :
    (∫ t : ℝ in Set.Ioi 0, trace p t) = area p := by
  sorry

theorem trace_derivative (p : Poly) (t : ℝ) :
    HasDerivAt (trace p) (-trace (euler p) t) t := by
  sorry

theorem multilocus_formula (ps : List Marked) (hne : ps ≠ [])
    (hc : ∀ p ∈ ps, Conserves p) (hv : ∀ p ∈ ps, Vanishes p) :
    (∫ t : ℝ in Set.Ioi 0, trace (combine ps).bad t) = totalError (combine ps) ∧
    totalSuccess (combine ps) + totalError (combine ps) = 1 ∧
    (combine ps).survival = (ps.map Marked.survival).prod := by
  sorry

theorem join_degree (p q : Marked) (a b : ℕ)
    (hp : Bounded p.survival a ∧ Bounded p.good a ∧ Bounded p.bad a)
    (hq : Bounded q.survival b ∧ Bounded q.good b ∧ Bounded q.bad b) :
    Bounded (join p q).survival (a + b) ∧
    Bounded (join p q).good (a + b) ∧ Bounded (join p q).bad (a + b) := by
  sorry

theorem outgroup_extension (ab wrong extra : List ℝ) :
    Wins ab (wrong ++ extra) → Wins ab wrong := by
  sorry

theorem rootRescue_outgroup (m : ℕ) : rootRescue ((0, 0), m) = outgroupRescue m := by
  sorry

theorem outgroup_rescue_exact (m : ℕ) : outgroupRescue m = 2 / (3 * ((m : ℝ) + 2)) := by
  sorry

theorem outgroup_rescue_decreases (m : ℕ) :
    rootRescue ((0, 0), m + 1) < rootRescue ((0, 0), m) := by
  sorry

theorem small_rescue_table :
    rootRescue ((0, 0), 0) = 1/3 ∧ rootRescue ((0, 0), 1) = 2/9 ∧
    rootRescue ((0, 1), 0) = 7/18 ∧ rootRescue ((0, 1), 1) = 47/180 ∧
    rootRescue ((1, 0), 0) = 7/18 ∧ rootRescue ((1, 0), 1) = 47/180 ∧
    rootRescue ((1, 1), 0) = 43/90 ∧ rootRescue ((1, 1), 1) = 1/3 := by
  sorry

theorem two_allele_forward (x : ℝ) :
    (∀ i j : Fin 2, (abPoly x i j).eval 1 =
      (if i = 1 then x else 1-x) * (if j = 1 then x else 1-x)) ∧
    euler (abPoly x 1 1) = C 6 * abPoly x 1 1 ∧
    euler (abPoly x 1 0) = C 3 * abPoly x 1 0 - abPoly x 1 1 ∧
    euler (abPoly x 0 1) = C 3 * abPoly x 0 1 - abPoly x 1 1 ∧
    euler (abPoly x 0 0) = abPoly x 0 0 - abPoly x 1 0 - abPoly x 0 1 := by
  sorry

theorem abPoly_eval (x y : ℝ) (i j : Fin 2) : (abPoly x i j).eval y = abTwo x y i j := by
  sorry

theorem doubled_formula (x y : ℝ) : doubledError x y = doubledPolynomial x y := by
  sorry

theorem budget_phase (x : ℝ) :
    doubledError x (1/2) - twoLocusError (1/2) = phaseCubic x / 17280 := by
  sorry

theorem finite_budget_reversal :
    doubledError (4/5) (1/2) = 6641/45000 ∧
    doubledError (1/2) (1/2) = 1247/5760 ∧
    doubledError (4/5) (1/2) < twoLocusError (1/2) ∧
    twoLocusError (1/2) < doubledError (1/2) (1/2) := by
  sorry

theorem phase_strictAnti : StrictAntiOn phaseCubic (Set.Icc 0 1) := by
  sorry

theorem phase_unique_root : ∃! x : ℝ,
    x ∈ Set.Icc (179/250) (717/1000) ∧ phaseCubic x = 0 := by
  sorry

theorem phase_sign {r x : ℝ} (hr : r ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc 0 1)
    (hzero : phaseCubic r = 0) : phaseCubic x < 0 ↔ r < x := by
  sorry

end GlassSamplingChallenge
