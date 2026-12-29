module

public import InversionMoments.ProcessDefs

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


noncomputable section

def turn {n : ℕ} (s : ℕ) (X : Order n) : Order n :=
  fun i => (⟨((X i).1.val + s) % n, Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt (X i).1.isLt)⟩,
    (X i).2)

def flipOrder {n : ℕ} (X : Order n) : Order n :=
  fun i => (⟨(n - (X i).1.val) % n, Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt (X i).1.isLt)⟩,
    !(X i).2)

def reading {n : ℕ} (s : ℕ) (b : Bool) (X : Order n) : Order n :=
  turn s (if b then flipOrder X else X)

def signAgreement {n : ℕ} (X Y : Order n) : ℝ :=
  ∑ g, if (X g).2 = (Y g).2 then (1 : ℝ) else -1

def aligned {n : ℕ} (a : Fin n) (X Y : Order n) :=
  0 < signAgreement X Y ∨ (signAgreement X Y = 0 ∧ (X a).2 = (Y a).2)

def magnitude {n : ℕ} (a : Fin n) (k : ℕ) (X Y : Order n) :=
  if aligned a X Y then ‖moment k X Y‖ else ‖moment k X (flipOrder Y)‖

end
end InversionMoments
