module

public import GDLPooled.ModelDefs

public import GDLPooled.Discrete
public import GDLPooled.Combinatorics

@[expose] public section

namespace GDLPooled

open scoped ENNReal

namespace TripleCounts

theorem complete_zero : complete zero := rfl

theorem complete_tip (a b c : ℕ) : complete (tip a b c) := by
  simp [complete, tip]

theorem complete_join {l r : TripleCounts} (hl : complete l) (hr : complete r) :
    complete (join l r) := by
  dsimp [complete, join] at *
  nlinarith

end TripleCounts

noncomputable section

namespace TripleMoments

variable {R : Type*} [CommSemiring R]

@[simp] theorem closed_zero (a b c v : R) : closed 0 a b c v = zero := by
  simp [closed, zero]

@[simp] theorem closed_one (a b c v : R) : closed 1 a b c v = tip a b c v := by
  simp [closed, tip]

theorem closed_join (n m : ℕ) (a b c v : R) :
    join (closed n a b c v) (closed m a b c v) = closed (n + m) a b c v := by
  simp only [join, closed, pairCoeff_add, cherryCoeff_add, discordCoeff_add,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  congr 1 <;> ring1

end TripleMoments


end

end GDLPooled
