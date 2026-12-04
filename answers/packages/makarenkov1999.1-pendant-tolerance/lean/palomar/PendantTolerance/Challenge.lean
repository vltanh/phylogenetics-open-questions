import Mathlib

namespace PendantToleranceChallenge

noncomputable section

structure Observation where
  weight : ℝ
  residual : ℝ
  towardOtherSide : Bool

structure Moments where
  W : ℝ
  R : ℝ
  U : ℝ

def collect (xs : List Observation) : Moments :=
  ⟨(xs.map Observation.weight).sum, (xs.map fun a => a.weight * a.residual).sum,
    (xs.map fun a => a.weight * a.residual ^ 2).sum⟩

def shift (m : Moments) (length : ℝ) : Moments :=
  ⟨m.W, m.R - length * m.W, m.U - 2 * length * m.R + length ^ 2 * m.W⟩

theorem shift_moments (xs : List Observation) (length : ℝ) :
    collect (xs.map fun x => {x with residual := x.residual - length}) =
      shift (collect xs) length := by
  sorry

def sign (a : Observation) : ℝ := if a.towardOtherSide then -1 else 1

structure Quad where
  W : ℝ
  S : ℝ
  R : ℝ
  P : ℝ
  U : ℝ

def polynomial (q : Quad) (t h : ℝ) : ℝ :=
  q.U + q.W * (t ^ 2 + h ^ 2) + 2 * q.S * t * h - 2 * q.P * t - 2 * q.R * h

def quad (xs : List Observation) : Quad :=
  let m := collect xs
  ⟨m.W, (xs.map fun a => a.weight * sign a).sum, m.R,
    (xs.map fun a => a.weight * sign a * a.residual).sum, m.U⟩

def directLoss (xs : List Observation) (t h : ℝ) : ℝ :=
  (xs.map fun a => a.weight * (a.residual - sign a * t - h) ^ 2).sum

theorem loss_polynomial (xs : List Observation) (t h : ℝ) :
    directLoss xs t h = polynomial (quad xs) t h := by
  sorry

def clip (x l : ℝ) : ℝ := min l (max 0 x)

def feasible (l : ℝ) (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ p.1 ≤ l ∧ 0 ≤ p.2

def edgeCandidates (q : Quad) (l : ℝ) : List (ℝ × ℝ) := by
  classical
  exact
    if q.W = 0 then [(0, 0)] else
      let det := q.W ^ 2 - q.S ^ 2
      let interior := ((q.W * q.P - q.S * q.R) / det, (q.W * q.R - q.S * q.P) / det)
      [(0, max 0 (q.R / q.W)), (l, max 0 ((q.R - q.S * l) / q.W)),
        (clip (q.P / q.W) l, 0)] ++
        if 0 < det ∧ feasible l interior then [interior] else []

def lexLE (x y : ℝ × ℝ) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

theorem edge_certificate (xs : List Observation) (hw : ∀ a ∈ xs, 0 ≤ a.weight)
    (l : ℝ) (hl : 0 ≤ l) :
    ∃ p ∈ edgeCandidates (quad xs) l, feasible l p ∧
      ∀ z, feasible l z →
        lexLE (directLoss xs p.1 p.2, p.2) (directLoss xs z.1 z.2, z.2) := by
  sorry

structure Candidate where
  taxon : ℕ
  residual : ℝ
  height : ℝ

def pick (prior : Option Candidate) (x : Candidate) : Option Candidate :=
  match prior with
  | none => some x
  | some y =>
    if x.height < y.height ∨ (x.height = y.height ∧ x.taxon < y.taxon) then some x else prior

def winner (byResidual : List Candidate) (best eta : ℝ) : Option Candidate :=
  (byResidual.takeWhile fun x => decide (x.residual ≤ best + eta)).foldl pick none

theorem tolerance_path_correct (candidates : List Candidate)
    (sorted : candidates.Pairwise (fun x y => x.residual ≤ y.residual))
    (qstar eta : ℝ) (heta : 0 ≤ eta)
    (minimum : (∃ x ∈ candidates, x.residual = qstar) ∧
      ∀ x ∈ candidates, qstar ≤ x.residual) :
    ∃ selected, winner candidates qstar eta = some selected ∧
      selected ∈ candidates ∧ selected.residual ≤ qstar + eta ∧
      ∀ x ∈ candidates, x.residual ≤ qstar + eta →
        selected.height < x.height ∨
          (selected.height = x.height ∧ selected.taxon ≤ x.taxon) := by
  sorry

theorem tolerance_changes_only_at_gaps (candidates : List Candidate) (best a b : ℝ)
    (hab : a ≤ b)
    (noEntry : ∀ x ∈ candidates, ¬ (a < x.residual - best ∧ x.residual - best ≤ b)) :
    winner candidates best a = winner candidates best b := by
  sorry

def bestLocation (q : Quad) (l h : ℝ) : ℝ := clip ((q.P - q.S * h) / q.W) l

def profiled (q : Quad) (l h : ℝ) : ℝ := polynomial q (bestLocation q l h) h

theorem budget_profile_at_height (xs : List Observation) (q : Quad) (hq : q = quad xs)
    (hw : ∀ a ∈ xs, 0 ≤ a.weight) (weight : 0 < q.W)
    (l h : ℝ) (hl : 0 ≤ l) (hh : 0 ≤ h) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ l) :
    0 ≤ bestLocation q l h ∧ bestLocation q l h ≤ l ∧
      profiled q l h ≤ polynomial q t h := by
  sorry

theorem budget_profile_convex (xs : List Observation) (q : Quad) (hq : q = quad xs)
    (hw : ∀ a ∈ xs, 0 ≤ a.weight) (weight : 0 < q.W)
    (l a b s : ℝ) (hl : 0 ≤ l) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s ∧ s ≤ 1) :
    profiled q l (s * a + (1 - s) * b) ≤
      s * profiled q l a + (1 - s) * profiled q l b := by
  sorry

structure SpanProjection (T O : Type) where
  distance : T → T → ℝ
  leaf : O → T
  project : T → T
  fixed : ∀ p, project (project p) = project p
  nonnegative : ∀ p q, 0 ≤ distance p q
  gate : ∀ p i, distance p (leaf i) =
    distance p (project p) + distance (project p) (leaf i)
  separates : ∀ p q, project p = p → project q = q →
    (∃ c : ℝ, ∀ i, distance p (leaf i) = distance q (leaf i) + c) → p = q

def zeroFit {T O : Type} (Tproj : SpanProjection T O) (p q : T) (h g : ℝ) : Prop :=
  ∀ i, Tproj.distance q (Tproj.leaf i) + g = Tproj.distance p (Tproj.leaf i) + h

theorem zero_residual_fiber {T O : Type} [Nonempty O] (Tproj : SpanProjection T O)
    (p q : T) (h g : ℝ) (hg : 0 ≤ g) :
    let z := Tproj.project p
    let H := h + Tproj.distance p z
    zeroFit Tproj p q h g ↔ Tproj.project q = z ∧
      Tproj.distance q z ≤ H ∧ g = H - Tproj.distance q z := by
  sorry

theorem shortest_pendant {T O : Type} [Nonempty O] (Tproj : SpanProjection T O)
    (p : T) (h R : ℝ) (hh : 0 ≤ h) (hr : 0 ≤ R)
    (maximum : ∀ q, Tproj.project q = Tproj.project p →
      Tproj.distance q (Tproj.project p) ≤ R)
    (radial : ∀ r, 0 ≤ r → r ≤ R →
      ∃ q, Tproj.project q = Tproj.project p ∧ Tproj.distance q (Tproj.project p) = r) :
    let H := h + Tproj.distance p (Tproj.project p)
    let g := max 0 (H - R)
    (∃ q, zeroFit Tproj p q h g) ∧
      ∀ q v, 0 ≤ v → zeroFit Tproj p q h v → g ≤ v := by
  sorry

end

end PendantToleranceChallenge
