module
public import ProfileSoundness
public import ThirteenNumbers
public import Witness
import Mathlib.Tactic

@[expose] public section
namespace UniversalHeight
open LeafGrowth

namespace Thirteen
open ProfileCertificate

theorem leaf_safe : Safe certificate .leaf := by
  constructor
  · intro _
    refine ⟨⟨1,17455872313966,2⟩,?_,?_⟩
    · decide +kernel
    · intro i h
      rcases certificate.index_covered i with rfl|⟨r,rm,rfl⟩
      · decide
      · rw [certificate.rows_correct r rm] at h;cases h
  · intro _ t mem;simp [certificate,forb,leaves] at mem

theorem impossible_padded (H:Tree) (size:leaves H=29) : ¬Contains certificate target H := by
  have bad:target∈forb 29:=by decide +kernel
  exact (safe_all certificate checked_layers leaf_safe H).2 size.le target (size ▸ bad)

end Thirteen

/-- The fifteen thirteen-tip demands alone exclude 29-leaf hosts.
Their ranks appear in ascending order in the last 15 indices of the closure. -/
theorem fifteen_obstruction_lower (H:Tree)
    (has:∀j:Fin 15, Emb (Thirteen.pat ⟨37+j.val,by omega⟩) H) : 30≤leaves H := by
  by_contra! low
  let K:=Obstruction.pad (29-leaves H) H
  have size:leaves K=29:=by dsimp [K];rw [Obstruction.pad_size];omega
  apply Thirteen.impossible_padded K size
  intro j bit
  have bound:Thirteen.target < 2^52:=by decide
  have inside:j<52:=by
    by_contra! large
    have limit:Thirteen.target < 2^j:=bound.trans_le (Nat.pow_le_pow_right (by decide) large)
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow limit).symm.trans bit)
  let i:Fin 52:=⟨j,inside⟩
  have spec:∀i:Fin 52,Thirteen.target.testBit i = true → (37 : ℕ) ≤ i.val:=by decide +kernel
  have start:37≤j:=spec i bit
  let k:Fin 15:=⟨j-37,by omega⟩
  have eq:(⟨37+k.val,by omega⟩:Fin 52)=i:=Fin.ext (by dsimp [k,i];omega)
  exact ⟨i,rfl,Obstruction.pad_emb (eq ▸ has k) _⟩

theorem universal_thirteen_lower (H:Tree) (u:Universal 13 H) : 30≤leaves H := by
  apply fifteen_obstruction_lower H
  have size:∀j:Fin 15,leaves (Thirteen.pat ⟨37+j.val,by omega⟩)=13:=by decide +kernel
  exact fun j=>u _ (size j)

theorem order_thirteen :
    (∀ H:Tree,Universal 13 H → 30≤leaves H) ∧
    ∃ H:Tree,Universal 13 H ∧ leaves H=30 ∧ height H=12 :=
  ⟨universal_thirteen_lower,thirteenHost,thirteen_witness.2.2,thirteen_witness.1,thirteen_witness.2.1⟩

end UniversalHeight
