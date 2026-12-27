module

public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
set_option autoImplicit false

namespace DistanceMoments

noncomputable section

abbrev Metric (X : Type) := X × X → ℝ
abbrev Switch (H : Type) := H → Bool

structure Cactus (X V E H : Type) where
  ends : E → V × V
  leaf : X ↪ V
  cycle : H → Finset E
  hybrid : H → V
  incoming : H → Bool → E
  bridge : H → E

variable {X V E H : Type}

def Cactus.joins (N : Cactus X V E H) (e : E) (a b : V) : Prop :=
  N.ends e = (a, b) ∨ N.ends e = (b, a)

def Cactus.incident (N : Cactus X V E H) (e : E) (a : V) : Prop :=
  a = (N.ends e).1 ∨ a = (N.ends e).2

def Cactus.follows (N : Cactus X V E H) : List V → List E → Prop
  | [_], [] => True
  | a :: b :: rest, e :: es => N.joins e a b ∧ N.follows (b :: rest) es
  | _, _ => False

def Cactus.simplePath (N : Cactus X V E H) (a b : V) (es : List E) : Prop :=
  ∃ vs : List V, vs.Nodup ∧ vs.head? = some a ∧ vs.getLast? = some b ∧
    N.follows vs es

def Cactus.simpleCycle (N : Cactus X V E H) (es : List E) : Prop :=
  3 ≤ es.length ∧ es.Nodup ∧
    ∃ (a : V) (vs : List V), (a :: vs).Nodup ∧ N.follows (a :: vs ++ [a]) es

def Cactus.cycleAt (N : Cactus X V E H) (h : H) (v : V) : Prop :=
  ∃ e ∈ N.cycle h, N.incident e v

def Cactus.valid [Fintype E] [DecidableEq E] (N : Cactus X V E H) : Prop := by
  classical
  exact
    (∀ e, (N.ends e).1 ≠ (N.ends e).2) ∧
    (∀ e f a b, N.joins e a b → N.joins f a b → e = f) ∧
    (∀ a b, ∃ es, N.simplePath a b es) ∧
    (∀ v, (Finset.univ.filter (fun e => N.incident e v)).card =
      if ∃ x, N.leaf x = v then 1 else 3) ∧
    (∀ es, N.simpleCycle es → ∃ h, es.toFinset = N.cycle h) ∧
    (∀ h, ∃ es, N.simpleCycle es ∧ 4 ≤ es.length ∧ es.toFinset = N.cycle h) ∧
    (∀ h j v, h ≠ j → N.cycleAt h v → ¬N.cycleAt j v) ∧
    (∀ h, N.incoming h false ≠ N.incoming h true) ∧
    (∀ h b, N.incoming h b ∈ N.cycle h ∧ N.incident (N.incoming h b) (N.hybrid h)) ∧
    (∀ h, N.incident (N.bridge h) (N.hybrid h) ∧ ∀ j, N.bridge h ∉ N.cycle j)

def Cactus.retained (N : Cactus X V E H) (s : Switch H) (e : E) : Prop :=
  ∀ h, e ≠ N.incoming h (!(s h))

def Cactus.DisplayPaths (N : Cactus X V E H)
    (path : Switch H → X × X → List E) : Prop :=
  ∀ s xy, N.simplePath (N.leaf xy.1) (N.leaf xy.2) (path s xy) ∧
    ∀ e ∈ path s xy, N.retained s e

def displayMetric (len : E → ℝ) (path : Switch H → X × X → List E) :
    Switch H → Metric X := fun s xy => ((path s xy).map len).sum

def flip [DecidableEq H] (i : H) : Switch H := fun j => decide (j = i)

def response [DecidableEq H] (Z : Switch H → Metric X) (i : H) : Metric X :=
  Z (flip i) - Z (fun _ => false)

structure Quartet (X : Type) where
  leaves : Fin 4 ↪ X

def Quartet.eval (Q : Quartet X) (d : Metric X) : ℝ :=
  d (Q.leaves 0, Q.leaves 1) + d (Q.leaves 2, Q.leaves 3) -
    (d (Q.leaves 0, Q.leaves 2) + d (Q.leaves 1, Q.leaves 3))

def Affine [Fintype H] (Z : Switch H → Metric X) (u : H → Metric X) : Prop :=
  ∀ s xy, Z s xy = Z (fun _ => false) xy + ∑ h, if s h then u h xy else 0

def Isolates (Q : Quartet X) (u : H → Metric X) (h : H) : Prop :=
  Q.eval (u h) ≠ 0 ∧ ∀ i, i ≠ h → Q.eval (u i) = 0

def Interior (p : H → ℝ) : Prop := ∀ h, 0 < p h ∧ p h < 1

noncomputable def weight [Fintype H] (p : H → ℝ) (s : Switch H) : ℝ :=
  ∏ h, if s h then p h else 1 - p h

noncomputable def expect [Fintype H] (p : H → ℝ) (f : Switch H → ℝ) : ℝ := by
  classical
  exact ∑ s, weight p s * f s

noncomputable def mean [Fintype H] (p : H → ℝ) (Z : Switch H → Metric X) :
    Metric X := fun xy => expect p (fun s => Z s xy)

structure ContrastMoments (X : Type) where
  v : ℝ
  t : ℝ
  q : ℝ
  g : Metric X

noncomputable def moments [Fintype H] (p : H → ℝ) (Z : Switch H → Metric X)
    (Q : Quartet X) : ContrastMoments X :=
  let Y := fun s => Q.eval (Z s - mean p Z)
  ⟨expect p (fun s => (Y s)^2),
   expect p (fun s => (Y s)^3),
   expect p (fun s => (Y s)^4),
   fun xy => expect p (fun s => (Z s xy - mean p Z xy) * Y s)⟩

noncomputable def ContrastMoments.residual (m : ContrastMoments X) : ℝ :=
  m.q - m.v^2 - m.t^2 / m.v

def ContrastMoments.accepted (m : ContrastMoments X) : Prop :=
  0 < m.v ∧ m.residual = 0

noncomputable def ContrastMoments.gap (m : ContrastMoments X) : ℝ :=
  Real.sqrt ((m.t / m.v)^2 + 4*m.v)

noncomputable def ContrastMoments.prob (m : ContrastMoments X) : ℝ :=
  (1 - m.t / (m.v * m.gap)) / 2

noncomputable def ContrastMoments.vec (m : ContrastMoments X) : Metric X :=
  fun xy => m.gap / m.v * m.g xy

def Recovered (m : ContrastMoments X) (p : ℝ) (u : Metric X) : Prop :=
  (m.prob = p ∧ m.vec = u) ∨ (m.prob = 1-p ∧ m.vec = -u)

def Cactus.SameSkeleton (N M : Cactus X V E H) : Prop :=
  (∀ e a b, N.joins e a b ↔ M.joins e a b) ∧ N.leaf = M.leaf ∧ N.cycle = M.cycle

def Cactus.SameHybridParameters (N M : Cactus X V E H) (p q : H → ℝ) : Prop :=
  N.hybrid = M.hybrid ∧ N.bridge = M.bridge ∧
  ∀ h, (N.incoming h = M.incoming h ∧ p h = q h) ∨
    ((∀ b, N.incoming h b = M.incoming h (!b)) ∧ p h = 1 - q h)

noncomputable def Cactus.Transfer [Fintype H] [DecidableEq E] (N : Cactus X V E H)
    (s : H → ℝ) (e : E) : ℝ :=
  ∑ h, ((if N.bridge h = e then s h else 0) -
    (if N.incoming h false = e ∨ N.incoming h true = e then s h else 0))

end
end DistanceMoments
