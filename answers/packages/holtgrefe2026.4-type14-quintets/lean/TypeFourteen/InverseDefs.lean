module

public import TypeFourteen.RoleDefs

@[expose] public noncomputable section
namespace TypeFourteen


def pairGap (P : Spine) (i j : Fin 3) : ℝ :=
  let n := P.X * sideFactor P.near P.k i j
  let f := P.Y * sideFactor P.far P.h i j
  let p := pairCF (P.z i) (P.z j) n (P.x*P.y) f
  p 0 - p 1

/-- At indices 0,1,2 in physical order only the bottom pair 1,2
shares an extra interval on the near side. -/
def shared (P : Spine) : ℝ := pairGap P 1 2 - pairGap P 0 2

def readings (P : Spine) : Contrast × Contrast × ℝ :=
  (probe P,probe (reverseSpine P),shared P)

def flat (P : Spine) : Prop := ∀ i j, P.z i = P.z j

end TypeFourteen
