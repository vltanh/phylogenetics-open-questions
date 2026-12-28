module
public import Growth.Upper
import Mathlib.Tactic
/-! Profiles which already satisfy every induction bound can be used as the
large branch in the attachment argument, regardless of their leaf count. -/
@[expose] public section
namespace LeafGrowth
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def batch0 : List Profile := [small[0], small[1], small[2], small[3]]
def batch1 : List Profile := [small[4], small[5], small[6], small[7]]
def batch2 : List Profile := [small[9], small[10], small[11], small[12]]
def batch3 : List Profile := [small[13], small[16], small[17], small[18]]
def batch4 : List Profile := [small[19], small[21], small[22], small[32]]
def batch5 : List Profile := [small[33], small[38], small[43], small[44]]
def batch6 : List Profile := [small[61], small[84]]

def exceptional : List Profile := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6

theorem all_batches {P : Profile → Prop}
    (h₀ : ∀ y ∈ batch0, P y)
    (h₁ : ∀ y ∈ batch1, P y)
    (h₂ : ∀ y ∈ batch2, P y)
    (h₃ : ∀ y ∈ batch3, P y)
    (h₄ : ∀ y ∈ batch4, P y)
    (h₅ : ∀ y ∈ batch5, P y)
    (h₆ : ∀ y ∈ batch6, P y)
    : ∀ y ∈ exceptional, P y := by
  simp only [exceptional, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩

def SmallOK (x : Profile) : Prop :=
  ∀ r ∈ rows, (49*score (coeff r) x.d)^10 ≤ (32*2080)^10 * 65^(r.exp+x.n)
instance (x : Profile) : Decidable (SmallOK x) := by unfold SmallOK; infer_instance

theorem classified : ∀ x ∈ small, x ∈ exceptional ∨ SmallOK x := by decide +kernel

theorem small_valid {x : Profile} (h : SmallOK x) (r : Row) (hr : r ∈ rows) : Valid r x.n x.d := by
  have z := plain_scaled (h r hr)
  push_cast at z
  unfold Valid
  norm_num at z ⊢
  exact z
end LeafGrowth
