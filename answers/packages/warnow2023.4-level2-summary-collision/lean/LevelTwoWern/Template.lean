module
public import LevelTwoWern.Arms
@[expose] public noncomputable section
namespace LevelTwoWern

/-- Hubs 0, 1 and arms through positions 2, 3 and 4, 5 and 6, 7. -/
def template : Fin 8 → Finset (Fin 8) :=
  ![{2,4,6},{3,5,7},{0,3},{2,1},{0,5},{4,1},{0,7},{6,1}]

def ThreeArms.pos {N : Network} {B : Finset ℕ} (T : ThreeArms N B) : Fin 8 → ℕ :=
  ![T.u,T.v,T.a,T.x,T.b,T.y,T.c,T.z]

end LevelTwoWern
