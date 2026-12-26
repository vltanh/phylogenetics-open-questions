module
public import Witness
public import ObstructionData

@[expose] public section
namespace UniversalHeight.Obstruction
open LeafGrowth

/-- The nineteen twelve-tip patterns in the 59-pattern child closure. -/
def demand (i:Fin 19) : Tree := pat ⟨40+i.val,by omega⟩

def d0 : Tree := .leaf
def d1 : Tree := .node d0 d0
def d2 : Tree := .node d0 d1
def d3 : Tree := .node d2 d2
def d4 : Tree := .node d0 d3
def d5 : Tree := .node d0 d4
def d6 : Tree := .node d1 d1
def d7 : Tree := .node d1 d6
def d8 : Tree := .node d0 d6
def d9 : Tree := .node d1 d8
def d10 : Tree := .node d7 d9
def d11 : Tree := .node d2 d10
def d12 : Tree := .node d0 d11
def d13 : Tree := .node d5 d12
def d14 : Tree := .node d1 d3
def d15 : Tree := .node d0 d14
def d16 : Tree := .node d0 d2
def d17 : Tree := .node d1 d16
def d18 : Tree := .node d0 d17
def d19 : Tree := .node d6 d18
def d20 : Tree := .node d0 d19
def d21 : Tree := .node d15 d20
def d22 : Tree := .node d0 d21
def d23 : Tree := .node d2 d22
def d24 : Tree := .node d1 d23
def d25 : Tree := .node d1 d21
def d26 : Tree := .node d0 d25
def d27 : Tree := .node d2 d26
def d28 : Tree := .node d2 d25
def d29 : Tree := .node d0 d28
def d30 : Tree := .node d1 d2
def d31 : Tree := .node d2 d30
def d32 : Tree := .node d0 d31
def d33 : Tree := .node d0 d8
def d34 : Tree := .node d16 d33
def d35 : Tree := .node d6 d34
def d36 : Tree := .node d0 d35
def d37 : Tree := .node d0 d36
def d38 : Tree := .node d32 d37
def d39 : Tree := .node d0 d38
def d40 : Tree := .node d0 d39
def d41 : Tree := .node d2 d6
def d42 : Tree := .node d0 d41
def d43 : Tree := .node d0 d42
def d44 : Tree := .node d0 d30
def d45 : Tree := .node d6 d44
def d46 : Tree := .node d1 d45
def d47 : Tree := .node d43 d46
def d48 : Tree := .node d0 d47
def d49 : Tree := .node d2 d48
def d50 : Tree := .node d0 d49
def d51 : Tree := .node d0 d50
def d52 : Tree := .node d2 d16
def d53 : Tree := .node d0 d52
def d54 : Tree := .node d0 d53
def d55 : Tree := .node d6 d54
def d56 : Tree := .node d32 d55
def d57 : Tree := .node d1 d56
def d58 : Tree := .node d0 d57
def d59 : Tree := .node d1 d58
def d60 : Tree := .node d0 d16
def d61 : Tree := .node d2 d60
def d62 : Tree := .node d7 d7
def d63 : Tree := .node d0 d62
def d64 : Tree := .node d1 d63
def d65 : Tree := .node d61 d64
def d66 : Tree := .node d0 d65
def d67 : Tree := .node d0 d66
def d68 : Tree := .node d0 d67
def d69 : Tree := .node d0 d68
def d70 : Tree := .node d16 d8
def d71 : Tree := .node d1 d70
def d72 : Tree := .node d2 d71
def d73 : Tree := .node d0 d72
def d74 : Tree := .node d32 d73
def d75 : Tree := .node d0 d74
def d76 : Tree := .node d0 d75
def d77 : Tree := .node d0 d76
def d78 : Tree := .node d6 d30
def d79 : Tree := .node d0 d78
def d80 : Tree := .node d1 d61
def d81 : Tree := .node d79 d80
def d82 : Tree := .node d1 d81
def d83 : Tree := .node d0 d82
def d84 : Tree := .node d2 d83
def d85 : Tree := .node d0 d84
def d86 : Tree := .node d1 d5
def d87 : Tree := .node d6 d17
def d88 : Tree := .node d86 d87
def d89 : Tree := .node d0 d88
def d90 : Tree := .node d2 d89
def d91 : Tree := .node d1 d90
def d92 : Tree := .node d0 d91
def d93 : Tree := .node d0 d87
def d94 : Tree := .node d15 d93
def d95 : Tree := .node d1 d94
def d96 : Tree := .node d0 d95
def d97 : Tree := .node d2 d96
def d98 : Tree := .node d0 d97
def d99 : Tree := .node d0 d44
def d100 : Tree := .node d6 d99
def d101 : Tree := .node d0 d100
def d102 : Tree := .node d15 d101
def d103 : Tree := .node d0 d102
def d104 : Tree := .node d2 d103
def d105 : Tree := .node d1 d104
def d106 : Tree := .node d43 d19
def d107 : Tree := .node d0 d106
def d108 : Tree := .node d2 d107
def d109 : Tree := .node d1 d108
def d110 : Tree := .node d0 d109
def d111 : Tree := .node d1 d53
def d112 : Tree := .node d111 d79
def d113 : Tree := .node d1 d112
def d114 : Tree := .node d0 d113
def d115 : Tree := .node d2 d114
def d116 : Tree := .node d0 d115
def d117 : Tree := .node d6 d6
def d118 : Tree := .node d0 d117
def d119 : Tree := .node d0 d118
def d120 : Tree := .node d80 d119
def d121 : Tree := .node d1 d120
def d122 : Tree := .node d0 d121
def d123 : Tree := .node d2 d122
def d124 : Tree := .node d0 d123
def d125 : Tree := .node d3 d12
def d126 : Tree := .node d0 d125
def d127 : Tree := .node d0 d126
def d128 : Tree := .node d0 d127
def d129 : Tree := .node d6 d71
def d130 : Tree := .node d0 d129
def d131 : Tree := .node d5 d130
def d132 : Tree := .node d0 d131
def d133 : Tree := .node d0 d132
def d134 : Tree := .node d0 d133
def d135 : Tree := .node d0 d60
def d136 : Tree := .node d135 d10
def d137 : Tree := .node d0 d136
def d138 : Tree := .node d6 d137
def d139 : Tree := .node d0 d138
def d140 : Tree := .node d0 d139
def d141 : Tree := .node d0 d140

/-- A host after deleting the correspondingly indexed demand. -/
def deletionHost : Fin 19→Tree := ![d13, d24, d27, d29, d40, d51, d59, d69, d77, d85, d92, d98, d105, d110, d116, d124, d128, d134, d141]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem deletion_checks : ∀ i:Fin 19, leaves (deletionHost i)≤27 ∧
    ∀ j:Fin 19,j≠i → displays (demand j) (deletionHost i)=true := by decide +kernel

/-- Deleting any one of the nineteen demands admits a host of at most 27 tips. -/
theorem deletion_witnesses (i:Fin 19) :
    ∃ H:Tree,leaves H≤27 ∧ ∀ j:Fin 19,j≠i → Emb (demand j) H :=
  ⟨deletionHost i,(deletion_checks i).1,fun j ne=>displays_sound ((deletion_checks i).2 j ne)⟩

end UniversalHeight.Obstruction
