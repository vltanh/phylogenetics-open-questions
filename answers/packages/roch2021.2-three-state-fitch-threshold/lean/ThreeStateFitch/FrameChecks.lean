import ThreeStateFitch.Dense

namespace ThreeStateFitch.Tube

noncomputable section

def RowCheck (i : Fin 117) : Prop :=
  packedCorrect i ∧ checkBound i ∧ (9/20:ℚ) ≤ frameAccuracyLower basis (frames i)

private theorem row0 : RowCheck 0 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row1 : RowCheck 1 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row2 : RowCheck 2 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row3 : RowCheck 3 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row4 : RowCheck 4 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row5 : RowCheck 5 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row6 : RowCheck 6 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row7 : RowCheck 7 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row8 : RowCheck 8 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row9 : RowCheck 9 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row10 : RowCheck 10 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row11 : RowCheck 11 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row12 : RowCheck 12 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row13 : RowCheck 13 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row14 : RowCheck 14 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row15 : RowCheck 15 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row16 : RowCheck 16 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row17 : RowCheck 17 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row18 : RowCheck 18 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row19 : RowCheck 19 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row20 : RowCheck 20 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row21 : RowCheck 21 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row22 : RowCheck 22 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row23 : RowCheck 23 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row24 : RowCheck 24 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row25 : RowCheck 25 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row26 : RowCheck 26 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row27 : RowCheck 27 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row28 : RowCheck 28 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row29 : RowCheck 29 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row30 : RowCheck 30 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row31 : RowCheck 31 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row32 : RowCheck 32 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row33 : RowCheck 33 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row34 : RowCheck 34 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row35 : RowCheck 35 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row36 : RowCheck 36 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row37 : RowCheck 37 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row38 : RowCheck 38 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row39 : RowCheck 39 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row40 : RowCheck 40 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row41 : RowCheck 41 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row42 : RowCheck 42 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row43 : RowCheck 43 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row44 : RowCheck 44 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row45 : RowCheck 45 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row46 : RowCheck 46 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row47 : RowCheck 47 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row48 : RowCheck 48 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row49 : RowCheck 49 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row50 : RowCheck 50 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row51 : RowCheck 51 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row52 : RowCheck 52 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row53 : RowCheck 53 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row54 : RowCheck 54 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row55 : RowCheck 55 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row56 : RowCheck 56 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row57 : RowCheck 57 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row58 : RowCheck 58 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row59 : RowCheck 59 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row60 : RowCheck 60 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row61 : RowCheck 61 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row62 : RowCheck 62 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row63 : RowCheck 63 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row64 : RowCheck 64 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row65 : RowCheck 65 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row66 : RowCheck 66 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row67 : RowCheck 67 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row68 : RowCheck 68 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row69 : RowCheck 69 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row70 : RowCheck 70 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row71 : RowCheck 71 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row72 : RowCheck 72 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row73 : RowCheck 73 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row74 : RowCheck 74 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row75 : RowCheck 75 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row76 : RowCheck 76 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row77 : RowCheck 77 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row78 : RowCheck 78 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row79 : RowCheck 79 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row80 : RowCheck 80 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row81 : RowCheck 81 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row82 : RowCheck 82 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row83 : RowCheck 83 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row84 : RowCheck 84 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row85 : RowCheck 85 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row86 : RowCheck 86 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row87 : RowCheck 87 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row88 : RowCheck 88 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row89 : RowCheck 89 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row90 : RowCheck 90 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row91 : RowCheck 91 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row92 : RowCheck 92 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row93 : RowCheck 93 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row94 : RowCheck 94 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row95 : RowCheck 95 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row96 : RowCheck 96 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row97 : RowCheck 97 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row98 : RowCheck 98 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row99 : RowCheck 99 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row100 : RowCheck 100 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row101 : RowCheck 101 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row102 : RowCheck 102 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row103 : RowCheck 103 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row104 : RowCheck 104 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row105 : RowCheck 105 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row106 : RowCheck 106 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row107 : RowCheck 107 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row108 : RowCheck 108 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row109 : RowCheck 109 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row110 : RowCheck 110 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row111 : RowCheck 111 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row112 : RowCheck 112 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row113 : RowCheck 113 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row114 : RowCheck 114 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row115 : RowCheck 115 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

private theorem row116 : RowCheck 116 := by
  unfold RowCheck packedCorrect checkBound
  decide +kernel

set_option maxHeartbeats 1700000 in
theorem row_checked (i : Fin 117) : RowCheck i := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116

end
end ThreeStateFitch.Tube
