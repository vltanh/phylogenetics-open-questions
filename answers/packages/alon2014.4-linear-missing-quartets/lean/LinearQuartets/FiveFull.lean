module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 5) := {0,1,2,3,4}
@[expose] def FiveFullConstraints : Finset (Finset (Fin 5)) := triples ({0,1,2,3,4} : Finset (Fin 5))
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
private def c13 : Certificate 5 15 := .bad {0,1,2}
private def c14 : Certificate 5 15 := .bad {0,1,2}
private def c15 : Certificate 5 15 := .split 2 c12 c13 c14
private def c16 : Certificate 5 15 := .bad {0,1,2}
private def c17 : Certificate 5 15 := .bad {0,1,3}
private def c18 : Certificate 5 15 := .bad {0,1,3}
private def c19 : Certificate 5 15 := .bad {0,1,4}
private def c20 : Certificate 5 15 := .bad {0,1,4}
private def c21 : Certificate 5 15 := .leaf 3
private def c22 : Certificate 5 15 := .split 4 c19 c20 c21
private def c23 : Certificate 5 15 := .split 3 c17 c18 c22
private def c24 : Certificate 5 15 := .bad {0,1,2}
private def c25 : Certificate 5 15 := .split 2 c16 c23 c24
private def c26 : Certificate 5 15 := .bad {0,1,2}
private def c27 : Certificate 5 15 := .bad {0,1,2}
private def c28 : Certificate 5 15 := .bad {0,1,3}
private def c29 : Certificate 5 15 := .bad {0,1,3}
private def c30 : Certificate 5 15 := .bad {0,1,4}
private def c31 : Certificate 5 15 := .bad {0,1,4}
private def c32 : Certificate 5 15 := .leaf 4
private def c33 : Certificate 5 15 := .split 4 c30 c31 c32
private def c34 : Certificate 5 15 := .split 3 c28 c29 c33
private def c35 : Certificate 5 15 := .split 2 c26 c27 c34
private def c36 : Certificate 5 15 := .split 1 c15 c25 c35
private def c37 : Certificate 5 15 := .bad {0,1,2}
private def c38 : Certificate 5 15 := .bad {0,1,2}
private def c39 : Certificate 5 15 := .bad {0,1,3}
private def c40 : Certificate 5 15 := .bad {0,1,4}
private def c41 : Certificate 5 15 := .leaf 5
private def c42 : Certificate 5 15 := .bad {0,1,4}
private def c43 : Certificate 5 15 := .split 4 c40 c41 c42
private def c44 : Certificate 5 15 := .bad {0,1,3}
private def c45 : Certificate 5 15 := .split 3 c39 c43 c44
private def c46 : Certificate 5 15 := .split 2 c37 c38 c45
private def c47 : Certificate 5 15 := .leaf 6
private def c48 : Certificate 5 15 := .bad {0,2,4}
private def c49 : Certificate 5 15 := .bad {0,2,4}
private def c50 : Certificate 5 15 := .split 4 c47 c48 c49
private def c51 : Certificate 5 15 := .bad {0,2,4}
private def c52 : Certificate 5 15 := .bad {0,2,4}
private def c53 : Certificate 5 15 := .leaf 7
private def c54 : Certificate 5 15 := .split 4 c51 c52 c53
private def c55 : Certificate 5 15 := .bad {0,2,4}
private def c56 : Certificate 5 15 := .leaf 8
private def c57 : Certificate 5 15 := .bad {0,2,4}
private def c58 : Certificate 5 15 := .split 4 c55 c56 c57
private def c59 : Certificate 5 15 := .split 2 c50 c54 c58
private def c60 : Certificate 5 15 := .bad {0,1,3}
private def c61 : Certificate 5 15 := .bad {0,1,3}
private def c62 : Certificate 5 15 := .split 3 c59 c60 c61
private def c63 : Certificate 5 15 := .bad {0,1,2}
private def c64 : Certificate 5 15 := .bad {0,1,2}
private def c65 : Certificate 5 15 := .bad {0,1,3}
private def c66 : Certificate 5 15 := .bad {0,1,3}
private def c67 : Certificate 5 15 := .bad {0,1,4}
private def c68 : Certificate 5 15 := .leaf 9
private def c69 : Certificate 5 15 := .bad {0,1,4}
private def c70 : Certificate 5 15 := .split 4 c67 c68 c69
private def c71 : Certificate 5 15 := .split 3 c65 c66 c70
private def c72 : Certificate 5 15 := .split 2 c63 c64 c71
private def c73 : Certificate 5 15 := .split 1 c46 c62 c72
private def c74 : Certificate 5 15 := .bad {0,1,2}
private def c75 : Certificate 5 15 := .bad {0,1,3}
private def c76 : Certificate 5 15 := .bad {0,1,4}
private def c77 : Certificate 5 15 := .leaf 10
private def c78 : Certificate 5 15 := .bad {0,1,4}
private def c79 : Certificate 5 15 := .split 4 c76 c77 c78
private def c80 : Certificate 5 15 := .bad {0,1,3}
private def c81 : Certificate 5 15 := .split 3 c75 c79 c80
private def c82 : Certificate 5 15 := .bad {0,1,2}
private def c83 : Certificate 5 15 := .split 2 c74 c81 c82
private def c84 : Certificate 5 15 := .bad {0,1,2}
private def c85 : Certificate 5 15 := .bad {0,1,3}
private def c86 : Certificate 5 15 := .bad {0,1,4}
private def c87 : Certificate 5 15 := .bad {0,1,4}
private def c88 : Certificate 5 15 := .leaf 11
private def c89 : Certificate 5 15 := .split 4 c86 c87 c88
private def c90 : Certificate 5 15 := .bad {0,1,3}
private def c91 : Certificate 5 15 := .split 3 c85 c89 c90
private def c92 : Certificate 5 15 := .bad {0,1,2}
private def c93 : Certificate 5 15 := .split 2 c84 c91 c92
private def c94 : Certificate 5 15 := .leaf 12
private def c95 : Certificate 5 15 := .bad {0,2,3}
private def c96 : Certificate 5 15 := .bad {0,2,3}
private def c97 : Certificate 5 15 := .split 3 c94 c95 c96
private def c98 : Certificate 5 15 := .bad {0,2,3}
private def c99 : Certificate 5 15 := .leaf 13
private def c100 : Certificate 5 15 := .bad {0,2,3}
private def c101 : Certificate 5 15 := .split 3 c98 c99 c100
private def c102 : Certificate 5 15 := .bad {0,2,3}
private def c103 : Certificate 5 15 := .bad {0,2,3}
private def c104 : Certificate 5 15 := .leaf 14
private def c105 : Certificate 5 15 := .split 3 c102 c103 c104
private def c106 : Certificate 5 15 := .split 2 c97 c101 c105
private def c107 : Certificate 5 15 := .bad {0,1,4}
private def c108 : Certificate 5 15 := .bad {0,1,4}
private def c109 : Certificate 5 15 := .split 4 c106 c107 c108
private def c110 : Certificate 5 15 := .split 1 c83 c93 c109
private def c111 : Certificate 5 15 := .split 0 c36 c73 c110

def FiveFullCertificate : Certificate 5 15 := c111

private def p111 : Fin 5 → Option (Fin 3) := fun _ => none
private def p36 : Fin 5 → Option (Fin 3) := Function.update p111 0 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked36 : checkCertificateUsing fiveRows domain allow p36 c36 = true := by
  decide +kernel

private def p73 : Fin 5 → Option (Fin 3) := Function.update p111 0 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked73 : checkCertificateUsing fiveRows domain allow p73 c73 = true := by
  decide +kernel

private def p110 : Fin 5 → Option (Fin 3) := Function.update p111 0 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked110 : checkCertificateUsing fiveRows domain allow p110 c110 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked111 : checkCertificateUsing fiveRows domain allow p111 c111 = true := by
  change (checkCertificateUsing fiveRows domain allow p36 c36 && checkCertificateUsing fiveRows domain allow p73 c73 && checkCertificateUsing fiveRows domain allow p110 c110) = true
  simp only [checked36, checked73, checked110] <;> rfl

theorem FiveFull_checked :
    checkCertificate fiveRows {0,1,2,3,4} FiveFullConstraints
      (fun _ => none) FiveFullCertificate = true := by
  rw [FiveFullConstraints, checkCertificate_triples]
  exact checked111

end LinearQuartets
