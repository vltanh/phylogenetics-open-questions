module

public import RootBlobImage.Defs

@[expose] public section
noncomputable section
namespace RootBlobImage

def transition (c : Channel) (x y : State) : ℝ :=
  match xor x y with
  | .A => p0 c
  | .C => p1 c
  | .G => p2 c
  | .T => p3 c

/-- Probability of a pattern with exterior conditional response g. -/
def attach (c : Channel) (g : State → State → ℝ) : ℝ :=
  ∑ x, ∑ y, (transition c x y / 4) * g x y

/-- The right crossing follows a list of internal edges. -/
def serial {E : Type*} (c : E → Channel) (r : Channel) : List E → Channel
  | [] => r
  | i :: path => mul (c i) (serial c r path)

def passage {E : Type*} (c : E → Channel) (r : Channel) :
    List E → State → State → ℝ
  | [] => transition r
  | i :: path => fun x y => ∑ z, transition (c i) x z * passage c r path z y

/-- Each switching has its own internal path and the same two crossing edges. -/
structure RouteData (I E : Type*) [Fintype I] where
  path : I → List E
  weight : I → ℝ
  positive : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1

structure Assignment (E : Type*) where
  left : Channel
  right : Channel
  internal : E → Channel

def accepted (f : Family) (a : Channel) : Prop := Admissible a ∧ InFamily f a

def legal {E : Type*} (f : Family) (c : Assignment E) : Prop :=
  accepted f c.left ∧ accepted f c.right ∧ ∀ e, accepted f (c.internal e)

def routeValue {I E : Type*} [Fintype I] (R : RouteData I E) (c : Assignment E)
    (i : I) : Channel := mul c.left (serial c.internal c.right (R.path i))

def bary {I : Type*} [Fintype I] (w : I → ℝ) (s : I → Channel) : Channel :=
  ⟨∑ i, w i * (s i).x, ∑ i, w i * (s i).y, ∑ i, w i * (s i).z⟩

def combined {I E : Type*} [Fintype I] (R : RouteData I E) (c : Assignment E) : Channel :=
  bary R.weight (routeValue R c)

def observable {I E : Type*} [Fintype I] (R : RouteData I E) (c : Assignment E)
    (g : State → State → ℝ) : ℝ :=
  ∑ i, R.weight i * ∑ x, ∑ y,
    ((∑ z, transition c.left x z * passage c.internal c.right (R.path i) z y) / 4) * g x y

end RootBlobImage
