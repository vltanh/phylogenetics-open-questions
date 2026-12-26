module

public import Mathlib

@[expose] public section

open scoped BigOperators Matrix
open Matrix

namespace PhyloGrammar

abbrev Obs (d : ℕ) (Γ : Type*) := Fin d → List Γ

def empty {d : ℕ} {Γ : Type*} : Obs d Γ := fun _ => []

def concatenate {d : ℕ} {Γ : Type*} (x y : Obs d Γ) : Obs d Γ :=
  fun i => x i ++ y i

inductive Form (N Y : Type*) where
  | leaf (a : N) (left right : Y)
  | unary (a b : N) (left right : Y)
  | binary (a b c : N)

def Form.parent {N Y : Type*} : Form N Y → N
  | .leaf a _ _ => a
  | .unary a _ _ _ => a
  | .binary a _ _ => a

structure Grammar (N R Y : Type*) where
  form : R → Form N Y
  mass : R → ℝ
  markedCount : R → ℕ

inductive Tree (R : Type*) where
  | leaf (r : R)
  | unary (r : R) (t : Tree R)
  | binary (r : R) (l t : Tree R)

variable {N R Γ : Type*} {d : ℕ}

def treeParent (g : Grammar N R (Obs d Γ)) : Tree R → N
  | .leaf r | .unary r _ | .binary r _ _ => (g.form r).parent

def wellFormed (g : Grammar N R (Obs d Γ)) : Tree R → Prop
  | .leaf r => ∃ a x y, g.form r = .leaf a x y
  | .unary r t =>
      (∃ a x y, g.form r = .unary a (treeParent g t) x y) ∧ wellFormed g t
  | .binary r t u =>
      (∃ a, g.form r = .binary a (treeParent g t) (treeParent g u)) ∧
      wellFormed g t ∧ wellFormed g u

def observed (g : Grammar N R (Obs d Γ)) : Tree R → Obs d Γ
  | .leaf r =>
      match g.form r with
      | .leaf _ x y => concatenate x y
      | _ => empty
  | .unary r t =>
      match g.form r with
      | .unary _ _ x y => concatenate x (concatenate (observed g t) y)
      | _ => empty
  | .binary _ t u => concatenate (observed g t) (observed g u)

def count (g : Grammar N R (Obs d Γ)) : Tree R → ℕ
  | .leaf r => g.markedCount r
  | .unary r t => g.markedCount r + count g t
  | .binary r t u => g.markedCount r + count g t + count g u

noncomputable def weight (g : Grammar N R (Obs d Γ)) : Tree R → ℝ
  | .leaf r => g.mass r
  | .unary r t => g.mass r * weight g t
  | .binary r t u => g.mass r * weight g t * weight g u

abbrev Fibre (g : Grammar N R (Obs d Γ)) (a : N) (w : Obs d Γ) :=
  {t : Tree R // wellFormed g t ∧ treeParent g t = a ∧ observed g t = w}

noncomputable def likelihood (g : Grammar N R (Obs d Γ))
    (a : N) (w : Obs d Γ) (z : ℝ) : ℝ :=
  ∑' t : Fibre g a w, weight g t.val * z ^ count g t.val

noncomputable def nullable (g : Grammar N R (Obs d Γ)) (z : ℝ) : N → ℝ :=
  fun a => likelihood g a empty z

variable [Fintype N] [DecidableEq N] [Fintype R] [DecidableEq Γ]

noncomputable def silentAt (g : Grammar N R (Obs d Γ)) (z : ℝ) (r : R) : ℝ :=
  let base := g.mass r * z ^ g.markedCount r
  match g.form r with
  | .leaf _ x y | .unary _ _ x y => if x = empty ∧ y = empty then base else 0
  | .binary _ _ _ => base

noncomputable def childFactor {Y : Type*} (f : Form N Y) (q : N → ℝ) : ℝ :=
  match f with
  | .leaf _ _ _ => 1
  | .unary _ b _ _ => q b
  | .binary _ b c => q b * q c

noncomputable def derivativeFactor {Y : Type*} (f : Form N Y) (q : N → ℝ) (b : N) : ℝ :=
  match f with
  | .leaf _ _ _ => 0
  | .unary _ c _ _ => if c = b then 1 else 0
  | .binary _ c e => (if c = b then q e else 0) + (if e = b then q c else 0)

noncomputable def qMap (g : Grammar N R (Obs d Γ)) (z : ℝ)
    (q : N → ℝ) (a : N) : ℝ :=
  ∑ r, if (g.form r).parent = a then
    silentAt g z r * childFactor (g.form r) q else 0

noncomputable def jac (g : Grammar N R (Obs d Γ)) (z : ℝ)
    (q : N → ℝ) : Matrix N N ℝ := fun a b =>
  ∑ r, if (g.form r).parent = a then
    silentAt g z r * derivativeFactor (g.form r) q b else 0

def Proper (g : Grammar N R (Obs d Γ)) : Prop :=
  (∀ r, 0 ≤ g.mass r) ∧
  (∀ a, (∑ r, if (g.form r).parent = a then g.mass r else 0) = 1) ∧
  ∀ a, HasSum (fun t : {t : Tree R // wellFormed g t ∧ treeParent g t = a} =>
    weight g t.val) 1

def SilentContractive (g : Grammar N R (Obs d Γ)) : Prop :=
  ∃ v : N → ℝ, ∃ c : ℝ,
    (∀ a, 0 < v a) ∧ 0 ≤ c ∧ c < 1 ∧
    ∀ a, (∑ b, jac g 1 (fun _ => 1) a b * v b) ≤ c * v a

noncomputable def shorterSum (g : Grammar N R (Obs d Γ)) (z : ℝ)
    (w : Obs d Γ) (a : N) : ℝ :=
  ∑ r, if (g.form r).parent = a then (g.mass r * z ^ g.markedCount r) *
    (match g.form r with
      | .leaf _ x y =>
          if (x ≠ empty ∨ y ≠ empty) ∧ concatenate x y = w then 1 else 0
      | .unary _ b x y =>
          if x ≠ empty ∨ y ≠ empty then
            ∑' u : {u : Obs d Γ // concatenate x (concatenate u y) = w},
              likelihood g b u.val z
          else 0
      | .binary _ b c =>
          ∑' u : {u : Obs d Γ × Obs d Γ //
              u.1 ≠ empty ∧ u.2 ≠ empty ∧ concatenate u.1 u.2 = w},
            likelihood g b u.val.1 z * likelihood g c u.val.2 z)
    else 0

end PhyloGrammar
