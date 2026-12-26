import CriticalHeight.Defs

noncomputable section
open scoped BigOperators Classical

namespace CriticalHeight

namespace Law

def unit : Law PUnit := ⟨fun _ => 1, by simp, by simp⟩

def map {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (f : Ω → Ξ) : Law Ξ := by
  classical
  refine ⟨fun y => ∑ x, if f x = y then p.weight x else 0, ?_, ?_⟩
  · intro y
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact p.nonneg x
    · exact le_rfl
  · rw [Finset.sum_comm]
    simpa using p.total

/-- A finite probability kernel, sampled after its first coordinate. -/
def joint {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (q : Ω → Law Ξ) : Law (Ω × Ξ) :=
  ⟨fun z => p.weight z.1 * (q z.1).weight z.2,
    by intro z; exact mul_nonneg (p.nonneg _) ((q _).nonneg _),
    by
      simp only [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, Law.total, mul_one]
      exact p.total⟩

def prod {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (p : Law Ω) (q : Law Ξ) : Law (Ω × Ξ) := joint p (fun _ => q)

/-- A genuine finite independent product law, including heterogeneous spaces. -/
def tensor {I : Type*} [Fintype I] {Ω : I → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Law (Ω i)) : Law (∀ i, Ω i) := by
  classical
  refine ⟨fun z => ∏ i, (p i).weight (z i), ?_, ?_⟩
  · intro z
    exact Finset.prod_nonneg fun i _ => (p i).nonneg _
  · have h := Fintype.prod_sum (fun i x => (p i).weight x)
    simpa only [Law.total, Finset.prod_const_one] using h.symm

end Law

/-- States of an ancestor and its two independent descendants. -/
def markovPairLaw {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α) : Law (α × (α × α)) :=
  Law.joint π (fun a => Law.prod (left a) (right a))

def pairLeft {α : Type*} (w : α → ℝ) (z : α × (α × α)) : ℝ := w z.2.1
def pairRight {α : Type*} (w : α → ℝ) (z : α × (α × α)) : ℝ := w z.2.2

/-- An unpaired right site is a fresh independent stationary draw. -/
def siteLaw {α : Type*} [Fintype α]
    (π : Law α) (left right : α → Law α) (paired : Bool) : Law (α × (α × α)) :=
  markovPairLaw π left (if paired then right else fun _ => π)

universe u

def TensorSpace (Ω : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => Ω × TensorSpace Ω n

@[instance_reducible] def tensorSpaceFintype (Ω : Type u) [Fintype Ω] : (n : ℕ) → Fintype (TensorSpace Ω n)
  | 0 => PUnit.fintype
  | n + 1 => by
      letI := tensorSpaceFintype Ω n
      exact instFintypeProd Ω (TensorSpace Ω n)

instance {Ω : Type u} [Fintype Ω] (n : ℕ) : Fintype (TensorSpace Ω n) :=
  tensorSpaceFintype Ω n

/-- Site draws are independent; the Boolean records only homology, never states. -/
def blockLaw {Ω : Type u} [Fintype Ω] (site : Bool → Law Ω) :
    (paired : List Bool) → Law (TensorSpace Ω paired.length)
  | [] => by
      change @Law PUnit PUnit.fintype
      exact Law.unit
  | b :: bs => Law.prod (site b) (blockLaw site bs)

def blockSum {Ω : Type u} (f : Ω → ℝ) : (n : ℕ) → TensorSpace Ω n → ℝ
  | 0, _ => 0
  | n + 1, z => f z.1 + blockSum f n z.2

def sharedCount : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + sharedCount bs

def blockProduct {α : Type*} (w : α → ℝ) (paired : List Bool)
    (z : TensorSpace (α × (α × α)) paired.length) : ℝ :=
  blockSum (pairLeft w) paired.length z * blockSum (pairRight w) paired.length z

def retainedLaw {α I : Type*} [Fintype α] [Fintype I]
    (π : Law α) (left right : α → Law α) (paired : I → List Bool) :
    Law (∀ i, TensorSpace (α × (α × α)) (paired i).length) :=
  Law.tensor (fun i => blockLaw (siteLaw π left right) (paired i))

def retainedEstimate {α I : Type*} [Fintype I]
    (w : α → ℝ) (paired : I → List Bool) (B L : ℝ)
    (z : ∀ i, TensorSpace (α × (α × α)) (paired i).length) : ℝ :=
  (∑ i, blockProduct w (paired i) (z i)) / (B * L)

def retainedCenter {I : Type*} [Fintype I] (paired : I → List Bool) (q B L : ℝ) : ℝ :=
  (∑ i, q * sharedCount (paired i)) / (B * L)

def forgetAncestorBlock {α : Type*} : (n : ℕ) →
    TensorSpace (α × (α × α)) n → TensorSpace (α × α) n
  | 0, _ => PUnit.unit
  | n + 1, z => (z.1.2, forgetAncestorBlock n z.2)

def observedBlockProduct {α : Type*} (w : α → ℝ) (n : ℕ)
    (z : TensorSpace (α × α) n) : ℝ :=
  blockSum (fun x => w x.1) n z * blockSum (fun x => w x.2) n z

def retainedObservedLaw {α I : Type*} [Fintype α] [Fintype I]
    (π : Law α) (left right : α → Law α) (paired : I → List Bool) :
    Law (∀ i, TensorSpace (α × α) (paired i).length) :=
  Law.map (retainedLaw π left right paired)
    (fun z i => forgetAncestorBlock (paired i).length (z i))

def retainedObservedEstimate {α I : Type*} [Fintype I]
    (w : α → ℝ) (paired : I → List Bool) (B L : ℝ)
    (z : ∀ i, TensorSpace (α × α) (paired i).length) : ℝ :=
  (∑ i, observedBlockProduct w (paired i).length (z i)) / (B * L)

end CriticalHeight
