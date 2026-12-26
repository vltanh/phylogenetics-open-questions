module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 5) := {0,1,3,4}
@[expose] def FiveHole2Constraints : Finset (Finset (Fin 5)) := triples ({0,1,3,4} : Finset (Fin 5))
private def allow (S : Finset (Fin 5)) : Bool := decide (S ⊆ domain ∧ S.card = 3)

private def c0 : Certificate 5 15 := .leaf 0
private def c1 : Certificate 5 15 := .bad {0,3,4}
private def c2 : Certificate 5 15 := .bad {0,3,4}
private def c3 : Certificate 5 15 := .split 4 c0 c1 c2
private def c4 : Certificate 5 15 := .bad {0,3,4}
private def c5 : Certificate 5 15 := .leaf 1
private def c6 : Certificate 5 15 := .bad {0,3,4}
private def c7 : Certificate 5 15 := .split 4 c4 c5 c6
private def c8 : Certificate 5 15 := .bad {0,3,4}
private def c9 : Certificate 5 15 := .bad {0,3,4}
private def c10 : Certificate 5 15 := .leaf 2
private def c11 : Certificate 5 15 := .split 4 c8 c9 c10
private def c12 : Certificate 5 15 := .split 3 c3 c7 c11
private def c13 : Certificate 5 15 := .bad {0,1,3}
private def c14 : Certificate 5 15 := .bad {0,1,3}
private def c15 : Certificate 5 15 := .bad {0,1,4}
private def c16 : Certificate 5 15 := .bad {0,1,4}
private def c17 : Certificate 5 15 := .leaf 3
private def c18 : Certificate 5 15 := .split 4 c15 c16 c17
private def c19 : Certificate 5 15 := .split 3 c13 c14 c18
private def c20 : Certificate 5 15 := .bad {0,1,3}
private def c21 : Certificate 5 15 := .bad {0,1,3}
private def c22 : Certificate 5 15 := .bad {0,1,4}
private def c23 : Certificate 5 15 := .bad {0,1,4}
private def c24 : Certificate 5 15 := .leaf 4
private def c25 : Certificate 5 15 := .split 4 c22 c23 c24
private def c26 : Certificate 5 15 := .split 3 c20 c21 c25
private def c27 : Certificate 5 15 := .split 1 c12 c19 c26
private def c28 : Certificate 5 15 := .bad {0,1,3}
private def c29 : Certificate 5 15 := .bad {0,1,4}
private def c30 : Certificate 5 15 := .leaf 5
private def c31 : Certificate 5 15 := .bad {0,1,4}
private def c32 : Certificate 5 15 := .split 4 c29 c30 c31
private def c33 : Certificate 5 15 := .bad {0,1,3}
private def c34 : Certificate 5 15 := .split 3 c28 c32 c33
private def c35 : Certificate 5 15 := .leaf 6
private def c36 : Certificate 5 15 := .leaf 8
private def c37 : Certificate 5 15 := .leaf 7
private def c38 : Certificate 5 15 := .split 4 c35 c36 c37
private def c39 : Certificate 5 15 := .bad {0,1,3}
private def c40 : Certificate 5 15 := .bad {0,1,3}
private def c41 : Certificate 5 15 := .split 3 c38 c39 c40
private def c42 : Certificate 5 15 := .bad {0,1,3}
private def c43 : Certificate 5 15 := .bad {0,1,3}
private def c44 : Certificate 5 15 := .bad {0,1,4}
private def c45 : Certificate 5 15 := .leaf 9
private def c46 : Certificate 5 15 := .bad {0,1,4}
private def c47 : Certificate 5 15 := .split 4 c44 c45 c46
private def c48 : Certificate 5 15 := .split 3 c42 c43 c47
private def c49 : Certificate 5 15 := .split 1 c34 c41 c48
private def c50 : Certificate 5 15 := .bad {0,1,3}
private def c51 : Certificate 5 15 := .bad {0,1,4}
private def c52 : Certificate 5 15 := .leaf 10
private def c53 : Certificate 5 15 := .bad {0,1,4}
private def c54 : Certificate 5 15 := .split 4 c51 c52 c53
private def c55 : Certificate 5 15 := .bad {0,1,3}
private def c56 : Certificate 5 15 := .split 3 c50 c54 c55
private def c57 : Certificate 5 15 := .bad {0,1,3}
private def c58 : Certificate 5 15 := .bad {0,1,4}
private def c59 : Certificate 5 15 := .bad {0,1,4}
private def c60 : Certificate 5 15 := .leaf 11
private def c61 : Certificate 5 15 := .split 4 c58 c59 c60
private def c62 : Certificate 5 15 := .bad {0,1,3}
private def c63 : Certificate 5 15 := .split 3 c57 c61 c62
private def c64 : Certificate 5 15 := .leaf 12
private def c65 : Certificate 5 15 := .leaf 13
private def c66 : Certificate 5 15 := .leaf 14
private def c67 : Certificate 5 15 := .split 3 c64 c65 c66
private def c68 : Certificate 5 15 := .bad {0,1,4}
private def c69 : Certificate 5 15 := .bad {0,1,4}
private def c70 : Certificate 5 15 := .split 4 c67 c68 c69
private def c71 : Certificate 5 15 := .split 1 c56 c63 c70
private def c72 : Certificate 5 15 := .split 0 c27 c49 c71

def FiveHole2Certificate : Certificate 5 15 := c72

private def p72 : Fin 5 → Option (Fin 3) := fun _ => none
private def p27 : Fin 5 → Option (Fin 3) := Function.update p72 0 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkCertificateUsing fiveRows domain allow p27 c27 = true := by
  decide +kernel

private def p49 : Fin 5 → Option (Fin 3) := Function.update p72 0 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkCertificateUsing fiveRows domain allow p49 c49 = true := by
  decide +kernel

private def p71 : Fin 5 → Option (Fin 3) := Function.update p72 0 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked71 : checkCertificateUsing fiveRows domain allow p71 c71 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked72 : checkCertificateUsing fiveRows domain allow p72 c72 = true := by
  change (checkCertificateUsing fiveRows domain allow p27 c27 && checkCertificateUsing fiveRows domain allow p49 c49 && checkCertificateUsing fiveRows domain allow p71 c71) = true
  simp only [checked27, checked49, checked71] <;> rfl

theorem FiveHole2_checked :
    checkCertificate fiveRows {0,1,3,4} FiveHole2Constraints
      (fun _ => none) FiveHole2Certificate = true := by
  rw [FiveHole2Constraints, checkCertificate_triples]
  exact checked72

end LinearQuartets
