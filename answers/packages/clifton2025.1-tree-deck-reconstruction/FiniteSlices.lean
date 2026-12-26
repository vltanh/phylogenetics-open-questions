module
public import Finite
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction.Finite
open UniversalHeight

/-- Verify a consecutive block of the canonical enumeration. Mapping only
after cutting the block keeps each kernel reduction small. -/
def Slice (n start len : ℕ) (m : Bool) (c : Key) : Prop :=
  (((shapes n).drop start).take len).map (fun h=>identify m h c) =
    (((List.range (shapes n).length).drop start).take len)

instance {n s l m c} : Decidable (Slice n s l m c) := inferInstanceAs (Decidable (_ = _))

theorem join_slices {n s a b m c} (x : Slice n s a m c) (y : Slice n (s+a) b m c) :
    Slice n s (a+b) m c := by
  unfold Slice at *
  rw [List.take_add,List.map_append,List.take_add (l:=(List.range (shapes n).length).drop s),
    List.drop_drop,List.drop_drop,x,y]

theorem check_slices {n k total m c} (size : (shapes n).length=total) (valid : legal k c=true)
    (obs : Slice n 0 total m c) : determines m n k := by
  apply check_upper (c:=c)
  simp only [upperCheck,valid,Bool.true_and,beq_iff_eq]
  unfold Slice at obs
  rw [←size,List.drop_zero,List.drop_zero,List.take_length,List.take_of_length_le (l:=List.range (shapes n).length) (by simp)] at obs
  exact obs

end TreeReconstruction.Finite
