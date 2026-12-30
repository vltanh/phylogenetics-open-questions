module

public import SpectralRecovery.PacketData

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

variable {E F I P : Type}

/-- A population in each epoch has its own index. A mark records the first
contact of an exterior lineage. Nonzero entries describe possible transitions. -/
structure Layers (E : Type) where
  epoch : E → ℕ
  rate : E → ℝ
  positive : ∀ i, 0 < rate i
  mark : E → Option ℕ
  transition : E → E → ℝ

def Marked (G : Layers E) (H : Layers F) (f : E → F) :=
  (∀ e, H.epoch (f e) = G.epoch e) ∧
  (∀ e c, G.mark e = some c → H.mark (f e) = some c)

def aligns (G : Layers E) (H : Layers F) (f : E → F) :=
  Function.Injective f ∧ Marked G H f ∧ ∀ e, H.rate (f e) = G.rate e

abbrev Placement (G : Layers E) (H : Layers F) := { f : E → F // aligns G H f }

def Exact (G : Layers E) (H : Layers F) :=
  ∃ f : E ≃ F, aligns G H f ∧ (∀ e, H.mark (f e) = G.mark e) ∧
    ∀ e t, H.transition (f e) (f t) = G.transition e t

structure Cover (G : Layers E) (I : Type) where
  src : I → E
  dst : I → E
  full : ∀ e t, G.transition e t ≠ 0 ↔ ∃ i, src i = e ∧ dst i = t

variable [Fintype P] [LinearOrder P] [Fintype E] [Fintype F] [Fintype I]

structure Plan {G : Layers E} (C : Cover G I) (n : I → ℕ) (P : Type)
    [Fintype P] [LinearOrder P] where
  batch : Batch P
  atPop : P → E
  first : E → P
  order : E ≃ Fin (Fintype.card E)
  ordered : batch.Ordered (order ∘ atPop) (first ∘ order.symm)
  label : P → Option I
  next : P → P
  crossing : ∀ p i, label p = some i → atPop p = C.src i ∧ atPop (next p) = C.dst i
  multiplicity : ∀ i, (univ.filter (fun p => label p = some i)).card = n i
  start : P → ℝ
  stop : P → ℝ

def population (s : P → ℕ) (y : P → F) (i : P) :=
  ∑ j, if y j = y i then s j else 0

def exposure (s : P → ℕ) (u : P → ℝ) (y : P → F) (r : P → ℝ) :=
  ∑ i, u i * r i * (s i : ℝ) * ((population s y i:ℝ) - 1) / 2

namespace Plan
variable {G : Layers E} {C : Cover G I} {n : I → ℕ} (A : Plan C n P)

def eligible (H : Layers F) (y : P → F) :=
  (∀ p, H.epoch (y p) = G.epoch (A.atPop p)) ∧
    ∀ e c, G.mark e = some c → H.mark (y (A.first e)) = some c

def kernel (H : Layers F) (y : P → F) :=
  (∏ p, H.rate (y p) ^ (A.batch.size p - 1)) *
   Real.exp (exposure A.batch.size A.start y (H.rate ∘ y) -
             exposure (fun _ => 1) A.stop y (H.rate ∘ y))

def routes (H : Layers F) (y : P → F) :=
  ∏ p, if A.label p = none then 1 else H.transition (y p) (y (A.next p))

def weight (H : Layers F) (y : P → F) :=
  if A.eligible H y then A.kernel H y * A.routes H y else 0

def slopes (H : Layers F) (y : P → F) := A.batch.slope y (H.rate ∘ y)

def prefixDensity (H : Layers F) := density (A.slopes H) (A.weight H)

def Visible (H : Layers F) :=
  ∃ a b : A.batch.Steps → ℝ, (∀ j, a j < b j) ∧
    BoxLaw a b (A.prefixDensity G) (A.prefixDensity H)

end Plan

namespace Cover
variable {G : Layers E} (C : Cover G I)

def vector (H : Layers F) (f : Placement G H) (i : I) :=
  H.transition (f.val (C.src i)) (f.val (C.dst i))

def trials (H : Layers F) (n : I → ℕ) :=
  ∑ f : Placement G H, ∏ i, C.vector H f i ^ n i

def Observed (H : Layers F) (K : ℕ) (L : I → ℕ) :=
  ∀ k : I → ℕ, (∀ i, k i < K) →
    ∃ (P : Type) (_ : Fintype P) (_ : LinearOrder P) (A : Plan C (L+k) P), A.Visible H

def Carries (H : Layers F) :=
  ∃ f : Placement G H, ∀ i, C.vector H f i = G.transition (C.src i) (C.dst i)

end Cover

end
end SpectralRecovery.Packets
