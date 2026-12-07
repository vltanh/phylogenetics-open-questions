module
public import Mathlib

@[expose] public section

open scoped BigOperators Topology

namespace FounderARG

noncomputable section

abbrev Mask (l : ℕ) := Finset (Fin l)

structure Carrier (p l : ℕ) where
  pool : Fin p
  sites : Mask l

variable {p l : ℕ}

def mass (xs : List (Carrier p l)) : ℕ := (xs.map fun x => x.sites.card).sum

def visible (xs : List (Carrier p l)) (site : Fin l) : Prop :=
  ∃ a ∈ xs, site ∈ a.sites

def leftPart (A : Mask l) (b : ℕ) : Mask l := A.filter (fun i => i.val < b)

def rightPart (A : Mask l) (b : ℕ) : Mask l := A.filter (fun i => b ≤ i.val)

/-- Exchangeable carrier lists, up to the order used to expose the chosen event. -/
inductive AncestryStep : Bool → List (Carrier p l) → List (Carrier p l) → Prop
  | merge (crossovers : Bool) (e : Fin p) (A B : Mask l) (rest xs ys : List (Carrier p l))
      (hx : xs.Perm (⟨e, A⟩ :: ⟨e, B⟩ :: rest))
      (hy : ys.Perm (⟨e, A ∪ B⟩ :: rest)) : AncestryStep crossovers xs ys
  | split (e : Fin p) (A : Mask l) (b : ℕ) (rest xs ys : List (Carrier p l))
      (hl : (leftPart A b).Nonempty) (hr : (rightPart A b).Nonempty)
      (hx : xs.Perm (⟨e, A⟩ :: rest))
      (hy : ys.Perm (⟨e, leftPart A b⟩ :: ⟨e, rightPart A b⟩ :: rest)) : AncestryStep true xs ys

def mergeable {l : ℕ} (e : Fin p) (xs : List (Carrier p l)) : ℕ :=
  (xs.filter fun a => decide (a.pool = e)).length

def pairRate (xs : List (Carrier p l)) (e : Fin p) (rate : ℝ) : ℝ :=
  (((xs.filter fun a => decide (a.pool = e)).sublistsLen 2).length : ℝ) * rate

variable {S : Type*} [DecidableEq S] [Fintype S]

def IsStochastic (K : Matrix S S ℝ) : Prop :=
  (∀ x y, 0 ≤ K x y) ∧ ∀ x, ∑ y, K x y = 1

structure Slice (S : Type*) [DecidableEq S] [Fintype S] where
  step : Matrix S S ℝ
  route : Matrix S S ℝ
  mean : ℝ
  mean_nonneg : 0 ≤ mean
  step_stoch : IsStochastic step
  route_stoch : IsStochastic route

def poissonWeight (a : ℝ) (n : ℕ) : ℝ := Real.exp (-a) * a ^ n / (n.factorial : ℝ)

def countMass (sl : Slice S) (n : ℕ) (x y : S) : ℝ :=
  poissonWeight sl.mean n * ((sl.step ^ n) * sl.route) x y

def kernel (sl : Slice S) : Matrix S S ℝ :=
  Matrix.of fun x y => ∑' n : ℕ, countMass sl n x y

def truncated (sl : Slice S) (m : ℕ) : Matrix S S ℝ :=
  Matrix.of fun x y => ∑ n ∈ Finset.range (m + 1), countMass sl n x y

def tail (sl : Slice S) (m : ℕ) : ℝ :=
  1 - ∑ n ∈ Finset.range (m + 1), poissonWeight sl.mean n

def terminal (z : S) (x : S) : ℝ := if x = z then 1 else 0

def continuation : List (Matrix S S ℝ) → (S → ℝ) → S → ℝ
  | [], h, x => h x
  | K :: ks, h, x => ∑ y, K x y * continuation ks h y

def conditionalNext (K : Matrix S S ℝ) (rest : List (Matrix S S ℝ))
    (h : S → ℝ) (x y : S) : ℝ :=
  K x y * continuation rest h y / continuation (K :: rest) h x

def traceWeight : List (Matrix S S ℝ) → S → List S → ℝ
  | [], _, [] => 1
  | K :: ks, x, y :: ys => K x y * traceWeight ks y ys
  | _, _, _ => 0

def conditionalTraceWeight (h : S → ℝ) : List (Matrix S S ℝ) → S → List S → ℝ
  | [], _, [] => 1
  | K :: ks, x, y :: ys => conditionalNext K ks h x y * conditionalTraceWeight h ks y ys
  | _, _, _ => 0

inductive TwoSites
  | ff | f | abf | ab | bf | af | aabb | abb | aab
  deriving DecidableEq, Fintype

open TwoSites in
def offDiagonal (c r : ℝ) : TwoSites → TwoSites → ℝ
  | ff, f => c
  | ff, abf => 2 * r
  | f, ab => r
  | abf, ff => c
  | abf, bf => c
  | abf, af => c
  | abf, aabb => r
  | ab, f => c
  | bf, f => c
  | bf, abb => r
  | af, f => c
  | af, aab => r
  | aabb, abf => 4 * c
  | aabb, abb => c
  | aabb, aab => c
  | abb, ab => c
  | abb, bf => 2 * c
  | aab, ab => c
  | aab, af => 2 * c
  | _, _ => 0

def twoGenerator (c r : ℝ) (x y : TwoSites) : ℝ :=
  if x = y then -(∑ w, offDiagonal c r x w) else offDiagonal c r x y

def twoStep (c r : ℝ) : Matrix TwoSites TwoSites ℝ :=
  1 + Matrix.of (fun x y => twoGenerator c r x y / (6 * c + 2 * r))

def transition (c r t : ℝ) (x y : TwoSites) : ℝ :=
  ∑' n : ℕ, poissonWeight ((6 * c + 2 * r) * t) n * (twoStep c r ^ n) x y

open TwoSites in
def siteOneCoalesced : Finset TwoSites := {f, ab, bf, abb}

open TwoSites in
def marginalCDF (c r t u : ℝ) : ℝ :=
  (∑ x ∈ siteOneCoalesced, transition c r (u * t) ff x * transition c r ((1-u) * t) x f) /
    transition c r t ff f

def kingmanCDF (c t u : ℝ) : ℝ := (1-Real.exp (-c*u*t)) / (1-Real.exp (-c*t))

end
end FounderARG
