module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14}
@[expose] def SixClassifyConstraints : Finset (Finset (Fin 15)) := {{10,11,12,13,14},{6,7,8,9,14},{3,4,5,9,13},{1,2,5,8,12},{0,2,4,7,11},{0,1,3,6,10}}
private def allow (S : Finset (Fin 15)) : Bool := decide (S ∈ SixClassifyConstraints)

private def c0 : Certificate 15 105 := .leaf 52
private def c1 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c2 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c3 : Certificate 15 105 := .split 14 c0 c1 c2
private def c4 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c5 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c6 : Certificate 15 105 := .split 13 c3 c4 c5
private def c7 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c8 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c9 : Certificate 15 105 := .leaf 67
private def c10 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c11 : Certificate 15 105 := .split 14 c8 c9 c10
private def c12 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c13 : Certificate 15 105 := .split 13 c7 c11 c12
private def c14 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c15 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c16 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c17 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c18 : Certificate 15 105 := .leaf 28
private def c19 : Certificate 15 105 := .split 14 c16 c17 c18
private def c20 : Certificate 15 105 := .split 13 c14 c15 c19
private def c21 : Certificate 15 105 := .split 9 c6 c13 c20
private def c22 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c23 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c24 : Certificate 15 105 := .split 12 c21 c22 c23
private def c25 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c26 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c27 : Certificate 15 105 := .split 8 c24 c25 c26
private def c28 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c29 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c30 : Certificate 15 105 := .split 11 c27 c28 c29
private def c31 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c32 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c33 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c34 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c35 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c36 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c37 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c38 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c39 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c40 : Certificate 15 105 := .leaf 78
private def c41 : Certificate 15 105 := .split 14 c38 c39 c40
private def c42 : Certificate 15 105 := .split 13 c36 c37 c41
private def c43 : Certificate 15 105 := .split 9 c34 c35 c42
private def c44 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c45 : Certificate 15 105 := .split 12 c33 c43 c44
private def c46 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c47 : Certificate 15 105 := .split 8 c32 c45 c46
private def c48 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c49 : Certificate 15 105 := .split 11 c31 c47 c48
private def c50 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c51 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c52 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c53 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c54 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c55 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c56 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c57 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c58 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c59 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c60 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c61 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c62 : Certificate 15 105 := .leaf 15
private def c63 : Certificate 15 105 := .split 14 c60 c61 c62
private def c64 : Certificate 15 105 := .split 13 c58 c59 c63
private def c65 : Certificate 15 105 := .split 9 c56 c57 c64
private def c66 : Certificate 15 105 := .split 12 c54 c55 c65
private def c67 : Certificate 15 105 := .split 8 c52 c53 c66
private def c68 : Certificate 15 105 := .split 11 c50 c51 c67
private def c69 : Certificate 15 105 := .split 7 c30 c49 c68
private def c70 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c71 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c72 : Certificate 15 105 := .split 10 c69 c70 c71
private def c73 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c74 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c75 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c76 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c77 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c78 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c79 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c80 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c81 : Certificate 15 105 := .leaf 63
private def c82 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c83 : Certificate 15 105 := .split 14 c80 c81 c82
private def c84 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c85 : Certificate 15 105 := .split 13 c79 c83 c84
private def c86 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c87 : Certificate 15 105 := .split 9 c78 c85 c86
private def c88 : Certificate 15 105 := .split 12 c76 c77 c87
private def c89 : Certificate 15 105 := .split 8 c74 c75 c88
private def c90 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c91 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c92 : Certificate 15 105 := .split 11 c89 c90 c91
private def c93 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c94 : Certificate 15 105 := .leaf 55
private def c95 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c96 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c97 : Certificate 15 105 := .split 14 c94 c95 c96
private def c98 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c99 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c100 : Certificate 15 105 := .split 12 c97 c98 c99
private def c101 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c102 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c103 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c104 : Certificate 15 105 := .leaf 82
private def c105 : Certificate 15 105 := .split 14 c102 c103 c104
private def c106 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c107 : Certificate 15 105 := .split 12 c101 c105 c106
private def c108 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c109 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c110 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c111 : Certificate 15 105 := .leaf 31
private def c112 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c113 : Certificate 15 105 := .split 14 c110 c111 c112
private def c114 : Certificate 15 105 := .split 12 c108 c109 c113
private def c115 : Certificate 15 105 := .split 8 c100 c107 c114
private def c116 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c117 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c118 : Certificate 15 105 := .split 13 c115 c116 c117
private def c119 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c120 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c121 : Certificate 15 105 := .split 9 c118 c119 c120
private def c122 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c123 : Certificate 15 105 := .split 11 c93 c121 c122
private def c124 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c125 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c126 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c127 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c128 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c129 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c130 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c131 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c132 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c133 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c134 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c135 : Certificate 15 105 := .leaf 17
private def c136 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c137 : Certificate 15 105 := .split 14 c134 c135 c136
private def c138 : Certificate 15 105 := .split 13 c132 c133 c137
private def c139 : Certificate 15 105 := .split 9 c130 c131 c138
private def c140 : Certificate 15 105 := .split 12 c128 c129 c139
private def c141 : Certificate 15 105 := .split 8 c126 c127 c140
private def c142 : Certificate 15 105 := .split 11 c124 c125 c141
private def c143 : Certificate 15 105 := .split 7 c92 c123 c142
private def c144 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c145 : Certificate 15 105 := .split 10 c73 c143 c144
private def c146 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c147 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c148 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c149 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c150 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c151 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c152 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c153 : Certificate 15 105 := .leaf 70
private def c154 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c155 : Certificate 15 105 := .split 14 c152 c153 c154
private def c156 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c157 : Certificate 15 105 := .split 13 c151 c155 c156
private def c158 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c159 : Certificate 15 105 := .split 9 c150 c157 c158
private def c160 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c161 : Certificate 15 105 := .split 12 c149 c159 c160
private def c162 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c163 : Certificate 15 105 := .split 8 c148 c161 c162
private def c164 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c165 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c166 : Certificate 15 105 := .split 11 c163 c164 c165
private def c167 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c168 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c169 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c170 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c171 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c172 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c173 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c174 : Certificate 15 105 := .leaf 85
private def c175 : Certificate 15 105 := .split 14 c172 c173 c174
private def c176 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c177 : Certificate 15 105 := .split 13 c171 c175 c176
private def c178 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c179 : Certificate 15 105 := .split 9 c170 c177 c178
private def c180 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c181 : Certificate 15 105 := .split 12 c169 c179 c180
private def c182 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c183 : Certificate 15 105 := .split 8 c168 c181 c182
private def c184 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c185 : Certificate 15 105 := .split 11 c167 c183 c184
private def c186 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c187 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c188 : Certificate 15 105 := .leaf 48
private def c189 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c190 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c191 : Certificate 15 105 := .split 13 c188 c189 c190
private def c192 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c193 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c194 : Certificate 15 105 := .split 12 c191 c192 c193
private def c195 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c196 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c197 : Certificate 15 105 := .split 9 c194 c195 c196
private def c198 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c199 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c200 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c201 : Certificate 15 105 := .leaf 34
private def c202 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c203 : Certificate 15 105 := .split 13 c200 c201 c202
private def c204 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c205 : Certificate 15 105 := .split 12 c199 c203 c204
private def c206 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c207 : Certificate 15 105 := .split 9 c198 c205 c206
private def c208 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c209 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c210 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c211 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c212 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c213 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c214 : Certificate 15 105 := .leaf 16
private def c215 : Certificate 15 105 := .split 13 c212 c213 c214
private def c216 : Certificate 15 105 := .split 12 c210 c211 c215
private def c217 : Certificate 15 105 := .split 9 c208 c209 c216
private def c218 : Certificate 15 105 := .split 8 c197 c207 c217
private def c219 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c220 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c221 : Certificate 15 105 := .split 14 c218 c219 c220
private def c222 : Certificate 15 105 := .split 11 c186 c187 c221
private def c223 : Certificate 15 105 := .split 7 c166 c185 c222
private def c224 : Certificate 15 105 := .split 10 c146 c147 c223
private def c225 : Certificate 15 105 := .split 6 c72 c145 c224
private def c226 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c227 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c228 : Certificate 15 105 := .split 5 c225 c226 c227
private def c229 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c230 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c231 : Certificate 15 105 := .split 4 c228 c229 c230
private def c232 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c233 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c234 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c235 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c236 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c237 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c238 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c239 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c240 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c241 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c242 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c243 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c244 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c245 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c246 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c247 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c248 : Certificate 15 105 := .leaf 90
private def c249 : Certificate 15 105 := .split 14 c246 c247 c248
private def c250 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c251 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c252 : Certificate 15 105 := .split 10 c249 c250 c251
private def c253 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c254 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c255 : Certificate 15 105 := .leaf 92
private def c256 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c257 : Certificate 15 105 := .split 14 c254 c255 c256
private def c258 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c259 : Certificate 15 105 := .split 10 c253 c257 c258
private def c260 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c261 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c262 : Certificate 15 105 := .leaf 91
private def c263 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c264 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c265 : Certificate 15 105 := .split 14 c262 c263 c264
private def c266 : Certificate 15 105 := .split 10 c260 c261 c265
private def c267 : Certificate 15 105 := .split 6 c252 c259 c266
private def c268 : Certificate 15 105 := .split 13 c244 c245 c267
private def c269 : Certificate 15 105 := .split 9 c242 c243 c268
private def c270 : Certificate 15 105 := .split 12 c240 c241 c269
private def c271 : Certificate 15 105 := .split 8 c238 c239 c270
private def c272 : Certificate 15 105 := .split 11 c236 c237 c271
private def c273 : Certificate 15 105 := .split 7 c234 c235 c272
private def c274 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c275 : Certificate 15 105 := .split 5 c233 c273 c274
private def c276 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c277 : Certificate 15 105 := .split 4 c232 c275 c276
private def c278 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c279 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c280 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c281 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c282 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c283 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c284 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c285 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c286 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c287 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c288 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c289 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c290 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c291 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c292 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c293 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c294 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c295 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c296 : Certificate 15 105 := .leaf 0
private def c297 : Certificate 15 105 := .split 14 c294 c295 c296
private def c298 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c299 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c300 : Certificate 15 105 := .split 10 c297 c298 c299
private def c301 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c302 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c303 : Certificate 15 105 := .leaf 2
private def c304 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c305 : Certificate 15 105 := .split 14 c302 c303 c304
private def c306 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c307 : Certificate 15 105 := .split 10 c301 c305 c306
private def c308 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c309 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c310 : Certificate 15 105 := .leaf 1
private def c311 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c312 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c313 : Certificate 15 105 := .split 14 c310 c311 c312
private def c314 : Certificate 15 105 := .split 10 c308 c309 c313
private def c315 : Certificate 15 105 := .split 6 c300 c307 c314
private def c316 : Certificate 15 105 := .split 13 c292 c293 c315
private def c317 : Certificate 15 105 := .split 9 c290 c291 c316
private def c318 : Certificate 15 105 := .split 12 c288 c289 c317
private def c319 : Certificate 15 105 := .split 8 c286 c287 c318
private def c320 : Certificate 15 105 := .split 11 c284 c285 c319
private def c321 : Certificate 15 105 := .split 7 c282 c283 c320
private def c322 : Certificate 15 105 := .split 5 c280 c281 c321
private def c323 : Certificate 15 105 := .split 4 c278 c279 c322
private def c324 : Certificate 15 105 := .split 2 c231 c277 c323
private def c325 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c326 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c327 : Certificate 15 105 := .split 3 c324 c325 c326
private def c328 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c329 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c330 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c331 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c332 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c333 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c334 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c335 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c336 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c337 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c338 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c339 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c340 : Certificate 15 105 := .leaf 69
private def c341 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c342 : Certificate 15 105 := .split 14 c339 c340 c341
private def c343 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c344 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c345 : Certificate 15 105 := .split 11 c342 c343 c344
private def c346 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c347 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c348 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c349 : Certificate 15 105 := .leaf 84
private def c350 : Certificate 15 105 := .split 14 c347 c348 c349
private def c351 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c352 : Certificate 15 105 := .split 11 c346 c350 c351
private def c353 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c354 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c355 : Certificate 15 105 := .leaf 33
private def c356 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c357 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c358 : Certificate 15 105 := .split 14 c355 c356 c357
private def c359 : Certificate 15 105 := .split 11 c353 c354 c358
private def c360 : Certificate 15 105 := .split 7 c345 c352 c359
private def c361 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c362 : Certificate 15 105 := .split 13 c338 c360 c361
private def c363 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c364 : Certificate 15 105 := .split 9 c337 c362 c363
private def c365 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c366 : Certificate 15 105 := .split 12 c336 c364 c365
private def c367 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c368 : Certificate 15 105 := .split 8 c335 c366 c367
private def c369 : Certificate 15 105 := .split 5 c333 c334 c368
private def c370 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c371 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c372 : Certificate 15 105 := .split 4 c369 c370 c371
private def c373 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c374 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c375 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c376 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c377 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c378 : Certificate 15 105 := .leaf 57
private def c379 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c380 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c381 : Certificate 15 105 := .split 13 c378 c379 c380
private def c382 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c383 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c384 : Certificate 15 105 := .split 12 c381 c382 c383
private def c385 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c386 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c387 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c388 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c389 : Certificate 15 105 := .leaf 96
private def c390 : Certificate 15 105 := .split 13 c387 c388 c389
private def c391 : Certificate 15 105 := .split 12 c385 c386 c390
private def c392 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c393 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c394 : Certificate 15 105 := .leaf 36
private def c395 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c396 : Certificate 15 105 := .split 13 c393 c394 c395
private def c397 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c398 : Certificate 15 105 := .split 12 c392 c396 c397
private def c399 : Certificate 15 105 := .split 5 c384 c391 c398
private def c400 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c401 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c402 : Certificate 15 105 := .split 14 c399 c400 c401
private def c403 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c404 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c405 : Certificate 15 105 := .split 9 c402 c403 c404
private def c406 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c407 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c408 : Certificate 15 105 := .split 8 c405 c406 c407
private def c409 : Certificate 15 105 := .split 11 c376 c377 c408
private def c410 : Certificate 15 105 := .split 7 c374 c375 c409
private def c411 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c412 : Certificate 15 105 := .split 4 c373 c410 c411
private def c413 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c414 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c415 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c416 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c417 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c418 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c419 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c420 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c421 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c422 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c423 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c424 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c425 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c426 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c427 : Certificate 15 105 := .leaf 5
private def c428 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c429 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c430 : Certificate 15 105 := .split 14 c427 c428 c429
private def c431 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c432 : Certificate 15 105 := .split 13 c426 c430 c431
private def c433 : Certificate 15 105 := .split 9 c424 c425 c432
private def c434 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c435 : Certificate 15 105 := .split 12 c423 c433 c434
private def c436 : Certificate 15 105 := .split 8 c421 c422 c435
private def c437 : Certificate 15 105 := .split 11 c419 c420 c436
private def c438 : Certificate 15 105 := .split 7 c417 c418 c437
private def c439 : Certificate 15 105 := .split 5 c415 c416 c438
private def c440 : Certificate 15 105 := .split 4 c413 c414 c439
private def c441 : Certificate 15 105 := .split 2 c372 c412 c440
private def c442 : Certificate 15 105 := .split 10 c331 c332 c441
private def c443 : Certificate 15 105 := .split 6 c329 c330 c442
private def c444 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c445 : Certificate 15 105 := .split 3 c328 c443 c444
private def c446 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c447 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c448 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c449 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c450 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c451 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c452 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c453 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c454 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c455 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c456 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c457 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c458 : Certificate 15 105 := .leaf 71
private def c459 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c460 : Certificate 15 105 := .split 14 c457 c458 c459
private def c461 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c462 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c463 : Certificate 15 105 := .split 11 c460 c461 c462
private def c464 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c465 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c466 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c467 : Certificate 15 105 := .leaf 86
private def c468 : Certificate 15 105 := .split 14 c465 c466 c467
private def c469 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c470 : Certificate 15 105 := .split 11 c464 c468 c469
private def c471 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c472 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c473 : Certificate 15 105 := .leaf 35
private def c474 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c475 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c476 : Certificate 15 105 := .split 14 c473 c474 c475
private def c477 : Certificate 15 105 := .split 11 c471 c472 c476
private def c478 : Certificate 15 105 := .split 7 c463 c470 c477
private def c479 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c480 : Certificate 15 105 := .split 13 c456 c478 c479
private def c481 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c482 : Certificate 15 105 := .split 9 c455 c480 c481
private def c483 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c484 : Certificate 15 105 := .split 12 c454 c482 c483
private def c485 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c486 : Certificate 15 105 := .split 8 c453 c484 c485
private def c487 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c488 : Certificate 15 105 := .split 5 c452 c486 c487
private def c489 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c490 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c491 : Certificate 15 105 := .split 4 c488 c489 c490
private def c492 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c493 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c494 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c495 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c496 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c497 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c498 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c499 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c500 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c501 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c502 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c503 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c504 : Certificate 15 105 := .leaf 95
private def c505 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c506 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c507 : Certificate 15 105 := .split 14 c504 c505 c506
private def c508 : Certificate 15 105 := .split 13 c502 c503 c507
private def c509 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c510 : Certificate 15 105 := .split 9 c501 c508 c509
private def c511 : Certificate 15 105 := .split 12 c499 c500 c510
private def c512 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c513 : Certificate 15 105 := .split 8 c498 c511 c512
private def c514 : Certificate 15 105 := .split 11 c496 c497 c513
private def c515 : Certificate 15 105 := .split 7 c494 c495 c514
private def c516 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c517 : Certificate 15 105 := .split 5 c493 c515 c516
private def c518 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c519 : Certificate 15 105 := .split 4 c492 c517 c518
private def c520 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c521 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c522 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c523 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c524 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c525 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c526 : Certificate 15 105 := .leaf 45
private def c527 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c528 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c529 : Certificate 15 105 := .split 9 c526 c527 c528
private def c530 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c531 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c532 : Certificate 15 105 := .split 8 c529 c530 c531
private def c533 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c534 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c535 : Certificate 15 105 := .leaf 24
private def c536 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c537 : Certificate 15 105 := .split 9 c534 c535 c536
private def c538 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c539 : Certificate 15 105 := .split 8 c533 c537 c538
private def c540 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c541 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c542 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c543 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c544 : Certificate 15 105 := .leaf 6
private def c545 : Certificate 15 105 := .split 9 c542 c543 c544
private def c546 : Certificate 15 105 := .split 8 c540 c541 c545
private def c547 : Certificate 15 105 := .split 5 c532 c539 c546
private def c548 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c549 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c550 : Certificate 15 105 := .split 14 c547 c548 c549
private def c551 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c552 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c553 : Certificate 15 105 := .split 13 c550 c551 c552
private def c554 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c555 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c556 : Certificate 15 105 := .split 12 c553 c554 c555
private def c557 : Certificate 15 105 := .split 11 c524 c525 c556
private def c558 : Certificate 15 105 := .split 7 c522 c523 c557
private def c559 : Certificate 15 105 := .split 4 c520 c521 c558
private def c560 : Certificate 15 105 := .split 2 c491 c519 c559
private def c561 : Certificate 15 105 := .split 10 c450 c451 c560
private def c562 : Certificate 15 105 := .split 6 c448 c449 c561
private def c563 : Certificate 15 105 := .split 3 c446 c447 c562
private def c564 : Certificate 15 105 := .split 1 c327 c445 c563
private def c565 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c566 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c567 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c568 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c569 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c570 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c571 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c572 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c573 : Certificate 15 105 := .leaf 54
private def c574 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c575 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c576 : Certificate 15 105 := .split 14 c573 c574 c575
private def c577 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c578 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c579 : Certificate 15 105 := .split 12 c576 c577 c578
private def c580 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c581 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c582 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c583 : Certificate 15 105 := .leaf 81
private def c584 : Certificate 15 105 := .split 14 c581 c582 c583
private def c585 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c586 : Certificate 15 105 := .split 12 c580 c584 c585
private def c587 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c588 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c589 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c590 : Certificate 15 105 := .leaf 30
private def c591 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c592 : Certificate 15 105 := .split 14 c589 c590 c591
private def c593 : Certificate 15 105 := .split 12 c587 c588 c592
private def c594 : Certificate 15 105 := .split 8 c579 c586 c593
private def c595 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c596 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c597 : Certificate 15 105 := .split 13 c594 c595 c596
private def c598 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c599 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c600 : Certificate 15 105 := .split 9 c597 c598 c599
private def c601 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c602 : Certificate 15 105 := .split 11 c572 c600 c601
private def c603 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c604 : Certificate 15 105 := .split 7 c571 c602 c603
private def c605 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c606 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c607 : Certificate 15 105 := .split 5 c604 c605 c606
private def c608 : Certificate 15 105 := .split 4 c569 c570 c607
private def c609 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c610 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c611 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c612 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c613 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c614 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c615 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c616 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c617 : Certificate 15 105 := .leaf 72
private def c618 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c619 : Certificate 15 105 := .split 13 c616 c617 c618
private def c620 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c621 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c622 : Certificate 15 105 := .split 11 c619 c620 c621
private def c623 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c624 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c625 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c626 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c627 : Certificate 15 105 := .leaf 99
private def c628 : Certificate 15 105 := .split 13 c625 c626 c627
private def c629 : Certificate 15 105 := .split 11 c623 c624 c628
private def c630 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c631 : Certificate 15 105 := .leaf 39
private def c632 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c633 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c634 : Certificate 15 105 := .split 13 c631 c632 c633
private def c635 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c636 : Certificate 15 105 := .split 11 c630 c634 c635
private def c637 : Certificate 15 105 := .split 4 c622 c629 c636
private def c638 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c639 : Certificate 15 105 := .split 14 c615 c637 c638
private def c640 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c641 : Certificate 15 105 := .split 9 c614 c639 c640
private def c642 : Certificate 15 105 := .split 12 c612 c613 c641
private def c643 : Certificate 15 105 := .split 8 c610 c611 c642
private def c644 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c645 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c646 : Certificate 15 105 := .split 7 c643 c644 c645
private def c647 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c648 : Certificate 15 105 := .split 5 c609 c646 c647
private def c649 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c650 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c651 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c652 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c653 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c654 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c655 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c656 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c657 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c658 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c659 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c660 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c661 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c662 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c663 : Certificate 15 105 := .leaf 4
private def c664 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c665 : Certificate 15 105 := .split 14 c662 c663 c664
private def c666 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c667 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c668 : Certificate 15 105 := .split 13 c665 c666 c667
private def c669 : Certificate 15 105 := .split 9 c660 c661 c668
private def c670 : Certificate 15 105 := .split 12 c658 c659 c669
private def c671 : Certificate 15 105 := .split 8 c656 c657 c670
private def c672 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c673 : Certificate 15 105 := .split 11 c655 c671 c672
private def c674 : Certificate 15 105 := .split 7 c653 c654 c673
private def c675 : Certificate 15 105 := .split 5 c651 c652 c674
private def c676 : Certificate 15 105 := .split 4 c649 c650 c675
private def c677 : Certificate 15 105 := .split 2 c608 c648 c676
private def c678 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c679 : Certificate 15 105 := .split 10 c568 c677 c678
private def c680 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c681 : Certificate 15 105 := .split 6 c567 c679 c680
private def c682 : Certificate 15 105 := .split 3 c565 c566 c681
private def c683 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c684 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c685 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c686 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c687 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c688 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c689 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c690 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c691 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c692 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c693 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c694 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c695 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c696 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c697 : Certificate 15 105 := .leaf 75
private def c698 : Certificate 15 105 := .split 13 c695 c696 c697
private def c699 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c700 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c701 : Certificate 15 105 := .split 10 c698 c699 c700
private def c702 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c703 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c704 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c705 : Certificate 15 105 := .leaf 77
private def c706 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c707 : Certificate 15 105 := .split 13 c704 c705 c706
private def c708 : Certificate 15 105 := .split 10 c702 c703 c707
private def c709 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c710 : Certificate 15 105 := .leaf 76
private def c711 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c712 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c713 : Certificate 15 105 := .split 13 c710 c711 c712
private def c714 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c715 : Certificate 15 105 := .split 10 c709 c713 c714
private def c716 : Certificate 15 105 := .split 3 c701 c708 c715
private def c717 : Certificate 15 105 := .split 14 c693 c694 c716
private def c718 : Certificate 15 105 := .split 9 c691 c692 c717
private def c719 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c720 : Certificate 15 105 := .split 12 c690 c718 c719
private def c721 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c722 : Certificate 15 105 := .split 8 c689 c720 c721
private def c723 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c724 : Certificate 15 105 := .split 11 c688 c722 c723
private def c725 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c726 : Certificate 15 105 := .split 7 c687 c724 c725
private def c727 : Certificate 15 105 := .split 5 c685 c686 c726
private def c728 : Certificate 15 105 := .split 4 c683 c684 c727
private def c729 : Certificate 15 105 := .leaf 53
private def c730 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c731 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c732 : Certificate 15 105 := .split 14 c729 c730 c731
private def c733 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c734 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c735 : Certificate 15 105 := .split 13 c732 c733 c734
private def c736 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c737 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c738 : Certificate 15 105 := .leaf 68
private def c739 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c740 : Certificate 15 105 := .split 14 c737 c738 c739
private def c741 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c742 : Certificate 15 105 := .split 13 c736 c740 c741
private def c743 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c744 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c745 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c746 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c747 : Certificate 15 105 := .leaf 29
private def c748 : Certificate 15 105 := .split 14 c745 c746 c747
private def c749 : Certificate 15 105 := .split 13 c743 c744 c748
private def c750 : Certificate 15 105 := .split 9 c735 c742 c749
private def c751 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c752 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c753 : Certificate 15 105 := .split 12 c750 c751 c752
private def c754 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c755 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c756 : Certificate 15 105 := .split 5 c753 c754 c755
private def c757 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c758 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c759 : Certificate 15 105 := .split 11 c756 c757 c758
private def c760 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c761 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c762 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c763 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c764 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c765 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c766 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c767 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c768 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c769 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c770 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c771 : Certificate 15 105 := .leaf 93
private def c772 : Certificate 15 105 := .split 14 c769 c770 c771
private def c773 : Certificate 15 105 := .split 13 c767 c768 c772
private def c774 : Certificate 15 105 := .split 9 c765 c766 c773
private def c775 : Certificate 15 105 := .split 12 c763 c764 c774
private def c776 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c777 : Certificate 15 105 := .split 5 c762 c775 c776
private def c778 : Certificate 15 105 := .split 11 c760 c761 c777
private def c779 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c780 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c781 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c782 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c783 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c784 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c785 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c786 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c787 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c788 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c789 : Certificate 15 105 := .leaf 18
private def c790 : Certificate 15 105 := .split 14 c787 c788 c789
private def c791 : Certificate 15 105 := .split 13 c785 c786 c790
private def c792 : Certificate 15 105 := .split 9 c783 c784 c791
private def c793 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c794 : Certificate 15 105 := .split 12 c782 c792 c793
private def c795 : Certificate 15 105 := .split 5 c780 c781 c794
private def c796 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c797 : Certificate 15 105 := .split 11 c779 c795 c796
private def c798 : Certificate 15 105 := .split 4 c759 c778 c797
private def c799 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c800 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c801 : Certificate 15 105 := .split 10 c798 c799 c800
private def c802 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c803 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c804 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c805 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c806 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c807 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c808 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c809 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c810 : Certificate 15 105 := .leaf 64
private def c811 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c812 : Certificate 15 105 := .split 14 c809 c810 c811
private def c813 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c814 : Certificate 15 105 := .split 13 c808 c812 c813
private def c815 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c816 : Certificate 15 105 := .split 9 c807 c814 c815
private def c817 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c818 : Certificate 15 105 := .split 12 c806 c816 c817
private def c819 : Certificate 15 105 := .split 5 c804 c805 c818
private def c820 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c821 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c822 : Certificate 15 105 := .split 11 c819 c820 c821
private def c823 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c824 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c825 : Certificate 15 105 := .leaf 58
private def c826 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c827 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c828 : Certificate 15 105 := .split 13 c825 c826 c827
private def c829 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c830 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c831 : Certificate 15 105 := .split 12 c828 c829 c830
private def c832 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c833 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c834 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c835 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c836 : Certificate 15 105 := .leaf 97
private def c837 : Certificate 15 105 := .split 13 c834 c835 c836
private def c838 : Certificate 15 105 := .split 12 c832 c833 c837
private def c839 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c840 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c841 : Certificate 15 105 := .leaf 37
private def c842 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c843 : Certificate 15 105 := .split 13 c840 c841 c842
private def c844 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c845 : Certificate 15 105 := .split 12 c839 c843 c844
private def c846 : Certificate 15 105 := .split 5 c831 c838 c845
private def c847 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c848 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c849 : Certificate 15 105 := .split 14 c846 c847 c848
private def c850 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c851 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c852 : Certificate 15 105 := .split 9 c849 c850 c851
private def c853 : Certificate 15 105 := .split 11 c823 c824 c852
private def c854 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c855 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c856 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c857 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c858 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c859 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c860 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c861 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c862 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c863 : Certificate 15 105 := .leaf 20
private def c864 : Certificate 15 105 := .split 14 c861 c862 c863
private def c865 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c866 : Certificate 15 105 := .split 13 c860 c864 c865
private def c867 : Certificate 15 105 := .split 9 c858 c859 c866
private def c868 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c869 : Certificate 15 105 := .split 12 c857 c867 c868
private def c870 : Certificate 15 105 := .split 5 c855 c856 c869
private def c871 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c872 : Certificate 15 105 := .split 11 c854 c870 c871
private def c873 : Certificate 15 105 := .split 4 c822 c853 c872
private def c874 : Certificate 15 105 := .split 10 c802 c803 c873
private def c875 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c876 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c877 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c878 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c879 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c880 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c881 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c882 : Certificate 15 105 := .leaf 73
private def c883 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c884 : Certificate 15 105 := .split 14 c881 c882 c883
private def c885 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c886 : Certificate 15 105 := .split 13 c880 c884 c885
private def c887 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c888 : Certificate 15 105 := .split 9 c879 c886 c887
private def c889 : Certificate 15 105 := .split 12 c877 c878 c888
private def c890 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c891 : Certificate 15 105 := .split 5 c876 c889 c890
private def c892 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c893 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c894 : Certificate 15 105 := .split 11 c891 c892 c893
private def c895 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c896 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c897 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c898 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c899 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c900 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c901 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c902 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c903 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c904 : Certificate 15 105 := .leaf 100
private def c905 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c906 : Certificate 15 105 := .split 14 c903 c904 c905
private def c907 : Certificate 15 105 := .split 13 c901 c902 c906
private def c908 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c909 : Certificate 15 105 := .split 9 c900 c907 c908
private def c910 : Certificate 15 105 := .split 12 c898 c899 c909
private def c911 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c912 : Certificate 15 105 := .split 5 c897 c910 c911
private def c913 : Certificate 15 105 := .split 11 c895 c896 c912
private def c914 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c915 : Certificate 15 105 := .leaf 49
private def c916 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c917 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c918 : Certificate 15 105 := .split 14 c915 c916 c917
private def c919 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c920 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c921 : Certificate 15 105 := .split 12 c918 c919 c920
private def c922 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c923 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c924 : Certificate 15 105 := .split 9 c921 c922 c923
private def c925 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c926 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c927 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c928 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c929 : Certificate 15 105 := .leaf 40
private def c930 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c931 : Certificate 15 105 := .split 14 c928 c929 c930
private def c932 : Certificate 15 105 := .split 12 c926 c927 c931
private def c933 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c934 : Certificate 15 105 := .split 9 c925 c932 c933
private def c935 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c936 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c937 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c938 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c939 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c940 : Certificate 15 105 := .leaf 19
private def c941 : Certificate 15 105 := .split 14 c938 c939 c940
private def c942 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c943 : Certificate 15 105 := .split 12 c937 c941 c942
private def c944 : Certificate 15 105 := .split 9 c935 c936 c943
private def c945 : Certificate 15 105 := .split 5 c924 c934 c944
private def c946 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c947 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c948 : Certificate 15 105 := .split 13 c945 c946 c947
private def c949 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c950 : Certificate 15 105 := .split 11 c914 c948 c949
private def c951 : Certificate 15 105 := .split 4 c894 c913 c950
private def c952 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c953 : Certificate 15 105 := .split 10 c875 c951 c952
private def c954 : Certificate 15 105 := .split 3 c801 c874 c953
private def c955 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c956 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c957 : Certificate 15 105 := .split 8 c954 c955 c956
private def c958 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c959 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c960 : Certificate 15 105 := .split 7 c957 c958 c959
private def c961 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c962 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c963 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c964 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c965 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c966 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c967 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c968 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c969 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c970 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c971 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c972 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c973 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c974 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c975 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c976 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c977 : Certificate 15 105 := .leaf 12
private def c978 : Certificate 15 105 := .split 13 c975 c976 c977
private def c979 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c980 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c981 : Certificate 15 105 := .split 10 c978 c979 c980
private def c982 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c983 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c984 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c985 : Certificate 15 105 := .leaf 14
private def c986 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c987 : Certificate 15 105 := .split 13 c984 c985 c986
private def c988 : Certificate 15 105 := .split 10 c982 c983 c987
private def c989 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c990 : Certificate 15 105 := .leaf 13
private def c991 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c992 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c993 : Certificate 15 105 := .split 13 c990 c991 c992
private def c994 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c995 : Certificate 15 105 := .split 10 c989 c993 c994
private def c996 : Certificate 15 105 := .split 3 c981 c988 c995
private def c997 : Certificate 15 105 := .split 14 c973 c974 c996
private def c998 : Certificate 15 105 := .split 9 c971 c972 c997
private def c999 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1000 : Certificate 15 105 := .split 12 c970 c998 c999
private def c1001 : Certificate 15 105 := .split 8 c968 c969 c1000
private def c1002 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1003 : Certificate 15 105 := .split 11 c967 c1001 c1002
private def c1004 : Certificate 15 105 := .split 7 c965 c966 c1003
private def c1005 : Certificate 15 105 := .split 5 c963 c964 c1004
private def c1006 : Certificate 15 105 := .split 4 c961 c962 c1005
private def c1007 : Certificate 15 105 := .split 2 c728 c960 c1006
private def c1008 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1009 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1010 : Certificate 15 105 := .split 6 c1007 c1008 c1009
private def c1011 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1012 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1013 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1014 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1015 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1016 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1017 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1018 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1019 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1020 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1021 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1022 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1023 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1024 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1025 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1026 : Certificate 15 105 := .leaf 80
private def c1027 : Certificate 15 105 := .split 14 c1024 c1025 c1026
private def c1028 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1029 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1030 : Certificate 15 105 := .split 13 c1027 c1028 c1029
private def c1031 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1032 : Certificate 15 105 := .split 9 c1023 c1030 c1031
private def c1033 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1034 : Certificate 15 105 := .split 12 c1022 c1032 c1033
private def c1035 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1036 : Certificate 15 105 := .split 8 c1021 c1034 c1035
private def c1037 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1038 : Certificate 15 105 := .split 11 c1020 c1036 c1037
private def c1039 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1040 : Certificate 15 105 := .split 7 c1019 c1038 c1039
private def c1041 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1042 : Certificate 15 105 := .split 5 c1018 c1040 c1041
private def c1043 : Certificate 15 105 := .split 4 c1016 c1017 c1042
private def c1044 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1045 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1046 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1047 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1048 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1049 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1050 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1051 : Certificate 15 105 := .leaf 74
private def c1052 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1053 : Certificate 15 105 := .split 13 c1050 c1051 c1052
private def c1054 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1055 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1056 : Certificate 15 105 := .split 11 c1053 c1054 c1055
private def c1057 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1058 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1059 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1060 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1061 : Certificate 15 105 := .leaf 101
private def c1062 : Certificate 15 105 := .split 13 c1059 c1060 c1061
private def c1063 : Certificate 15 105 := .split 11 c1057 c1058 c1062
private def c1064 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1065 : Certificate 15 105 := .leaf 41
private def c1066 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1067 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1068 : Certificate 15 105 := .split 13 c1065 c1066 c1067
private def c1069 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1070 : Certificate 15 105 := .split 11 c1064 c1068 c1069
private def c1071 : Certificate 15 105 := .split 4 c1056 c1063 c1070
private def c1072 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1073 : Certificate 15 105 := .split 14 c1049 c1071 c1072
private def c1074 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1075 : Certificate 15 105 := .split 9 c1048 c1073 c1074
private def c1076 : Certificate 15 105 := .split 12 c1046 c1047 c1075
private def c1077 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1078 : Certificate 15 105 := .split 8 c1045 c1076 c1077
private def c1079 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1080 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1081 : Certificate 15 105 := .split 7 c1078 c1079 c1080
private def c1082 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1083 : Certificate 15 105 := .split 5 c1044 c1081 c1082
private def c1084 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1085 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1086 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1087 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1088 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1089 : Certificate 15 105 := .leaf 47
private def c1090 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1091 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1092 : Certificate 15 105 := .split 9 c1089 c1090 c1091
private def c1093 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1094 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1095 : Certificate 15 105 := .split 8 c1092 c1093 c1094
private def c1096 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1097 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1098 : Certificate 15 105 := .leaf 26
private def c1099 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1100 : Certificate 15 105 := .split 9 c1097 c1098 c1099
private def c1101 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1102 : Certificate 15 105 := .split 8 c1096 c1100 c1101
private def c1103 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1104 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1105 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1106 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1107 : Certificate 15 105 := .leaf 8
private def c1108 : Certificate 15 105 := .split 9 c1105 c1106 c1107
private def c1109 : Certificate 15 105 := .split 8 c1103 c1104 c1108
private def c1110 : Certificate 15 105 := .split 5 c1095 c1102 c1109
private def c1111 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1112 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1113 : Certificate 15 105 := .split 14 c1110 c1111 c1112
private def c1114 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1115 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1116 : Certificate 15 105 := .split 13 c1113 c1114 c1115
private def c1117 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1118 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1119 : Certificate 15 105 := .split 12 c1116 c1117 c1118
private def c1120 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1121 : Certificate 15 105 := .split 11 c1088 c1119 c1120
private def c1122 : Certificate 15 105 := .split 7 c1086 c1087 c1121
private def c1123 : Certificate 15 105 := .split 4 c1084 c1085 c1122
private def c1124 : Certificate 15 105 := .split 2 c1043 c1083 c1123
private def c1125 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1126 : Certificate 15 105 := .split 10 c1015 c1124 c1125
private def c1127 : Certificate 15 105 := .split 6 c1013 c1014 c1126
private def c1128 : Certificate 15 105 := .split 3 c1011 c1012 c1127
private def c1129 : Certificate 15 105 := .split 1 c682 c1010 c1128
private def c1130 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1131 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1132 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1133 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1134 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1135 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1136 : Certificate 15 105 := .leaf 56
private def c1137 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1138 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1139 : Certificate 15 105 := .split 14 c1136 c1137 c1138
private def c1140 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1141 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1142 : Certificate 15 105 := .split 12 c1139 c1140 c1141
private def c1143 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1144 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1145 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1146 : Certificate 15 105 := .leaf 83
private def c1147 : Certificate 15 105 := .split 14 c1144 c1145 c1146
private def c1148 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1149 : Certificate 15 105 := .split 12 c1143 c1147 c1148
private def c1150 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1151 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1152 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1153 : Certificate 15 105 := .leaf 32
private def c1154 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1155 : Certificate 15 105 := .split 14 c1152 c1153 c1154
private def c1156 : Certificate 15 105 := .split 12 c1150 c1151 c1155
private def c1157 : Certificate 15 105 := .split 8 c1142 c1149 c1156
private def c1158 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1159 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1160 : Certificate 15 105 := .split 13 c1157 c1158 c1159
private def c1161 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1162 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1163 : Certificate 15 105 := .split 9 c1160 c1161 c1162
private def c1164 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1165 : Certificate 15 105 := .split 11 c1135 c1163 c1164
private def c1166 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1167 : Certificate 15 105 := .split 7 c1134 c1165 c1166
private def c1168 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1169 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1170 : Certificate 15 105 := .split 5 c1167 c1168 c1169
private def c1171 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1172 : Certificate 15 105 := .split 4 c1133 c1170 c1171
private def c1173 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1174 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1175 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1176 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1177 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1178 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1179 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1180 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1181 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1182 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1183 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1184 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1185 : Certificate 15 105 := .leaf 94
private def c1186 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1187 : Certificate 15 105 := .split 14 c1184 c1185 c1186
private def c1188 : Certificate 15 105 := .split 13 c1182 c1183 c1187
private def c1189 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1190 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1191 : Certificate 15 105 := .split 9 c1188 c1189 c1190
private def c1192 : Certificate 15 105 := .split 12 c1180 c1181 c1191
private def c1193 : Certificate 15 105 := .split 8 c1178 c1179 c1192
private def c1194 : Certificate 15 105 := .split 11 c1176 c1177 c1193
private def c1195 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1196 : Certificate 15 105 := .split 7 c1175 c1194 c1195
private def c1197 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1198 : Certificate 15 105 := .split 5 c1174 c1196 c1197
private def c1199 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1200 : Certificate 15 105 := .split 4 c1173 c1198 c1199
private def c1201 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1202 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1203 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1204 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1205 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1206 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1207 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1208 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1209 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1210 : Certificate 15 105 := .leaf 60
private def c1211 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1212 : Certificate 15 105 := .split 9 c1209 c1210 c1211
private def c1213 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1214 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1215 : Certificate 15 105 := .split 7 c1212 c1213 c1214
private def c1216 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1217 : Certificate 15 105 := .leaf 21
private def c1218 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1219 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1220 : Certificate 15 105 := .split 9 c1217 c1218 c1219
private def c1221 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1222 : Certificate 15 105 := .split 7 c1216 c1220 c1221
private def c1223 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1224 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1225 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1226 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1227 : Certificate 15 105 := .leaf 9
private def c1228 : Certificate 15 105 := .split 9 c1225 c1226 c1227
private def c1229 : Certificate 15 105 := .split 7 c1223 c1224 c1228
private def c1230 : Certificate 15 105 := .split 4 c1215 c1222 c1229
private def c1231 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1232 : Certificate 15 105 := .split 14 c1208 c1230 c1231
private def c1233 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1234 : Certificate 15 105 := .split 13 c1207 c1232 c1233
private def c1235 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1236 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1237 : Certificate 15 105 := .split 11 c1234 c1235 c1236
private def c1238 : Certificate 15 105 := .split 12 c1205 c1206 c1237
private def c1239 : Certificate 15 105 := .split 8 c1203 c1204 c1238
private def c1240 : Certificate 15 105 := .split 5 c1201 c1202 c1239
private def c1241 : Certificate 15 105 := .split 2 c1172 c1200 c1240
private def c1242 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1243 : Certificate 15 105 := .split 10 c1132 c1241 c1242
private def c1244 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1245 : Certificate 15 105 := .split 6 c1131 c1243 c1244
private def c1246 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1247 : Certificate 15 105 := .split 3 c1130 c1245 c1246
private def c1248 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1249 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1250 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1251 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1252 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1253 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1254 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1255 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1256 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1257 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1258 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1259 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1260 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1261 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1262 : Certificate 15 105 := .leaf 79
private def c1263 : Certificate 15 105 := .split 14 c1260 c1261 c1262
private def c1264 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1265 : Certificate 15 105 := .split 13 c1259 c1263 c1264
private def c1266 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1267 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1268 : Certificate 15 105 := .split 9 c1265 c1266 c1267
private def c1269 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1270 : Certificate 15 105 := .split 12 c1258 c1268 c1269
private def c1271 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1272 : Certificate 15 105 := .split 8 c1257 c1270 c1271
private def c1273 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1274 : Certificate 15 105 := .split 11 c1256 c1272 c1273
private def c1275 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1276 : Certificate 15 105 := .split 7 c1255 c1274 c1275
private def c1277 : Certificate 15 105 := .split 5 c1253 c1254 c1276
private def c1278 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1279 : Certificate 15 105 := .split 4 c1252 c1277 c1278
private def c1280 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1281 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1282 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1283 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1284 : Certificate 15 105 := .leaf 59
private def c1285 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1286 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1287 : Certificate 15 105 := .split 13 c1284 c1285 c1286
private def c1288 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1289 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1290 : Certificate 15 105 := .split 12 c1287 c1288 c1289
private def c1291 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1292 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1293 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1294 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1295 : Certificate 15 105 := .leaf 98
private def c1296 : Certificate 15 105 := .split 13 c1293 c1294 c1295
private def c1297 : Certificate 15 105 := .split 12 c1291 c1292 c1296
private def c1298 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1299 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1300 : Certificate 15 105 := .leaf 38
private def c1301 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1302 : Certificate 15 105 := .split 13 c1299 c1300 c1301
private def c1303 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1304 : Certificate 15 105 := .split 12 c1298 c1302 c1303
private def c1305 : Certificate 15 105 := .split 5 c1290 c1297 c1304
private def c1306 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1307 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1308 : Certificate 15 105 := .split 14 c1305 c1306 c1307
private def c1309 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1310 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1311 : Certificate 15 105 := .split 9 c1308 c1309 c1310
private def c1312 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1313 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1314 : Certificate 15 105 := .split 8 c1311 c1312 c1313
private def c1315 : Certificate 15 105 := .split 11 c1282 c1283 c1314
private def c1316 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1317 : Certificate 15 105 := .split 7 c1281 c1315 c1316
private def c1318 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1319 : Certificate 15 105 := .split 4 c1280 c1317 c1318
private def c1320 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1321 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1322 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1323 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1324 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1325 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1326 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1327 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1328 : Certificate 15 105 := .leaf 62
private def c1329 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1330 : Certificate 15 105 := .split 9 c1327 c1328 c1329
private def c1331 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1332 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1333 : Certificate 15 105 := .split 7 c1330 c1331 c1332
private def c1334 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1335 : Certificate 15 105 := .leaf 23
private def c1336 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1337 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1338 : Certificate 15 105 := .split 9 c1335 c1336 c1337
private def c1339 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1340 : Certificate 15 105 := .split 7 c1334 c1338 c1339
private def c1341 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1342 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1343 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1344 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1345 : Certificate 15 105 := .leaf 11
private def c1346 : Certificate 15 105 := .split 9 c1343 c1344 c1345
private def c1347 : Certificate 15 105 := .split 7 c1341 c1342 c1346
private def c1348 : Certificate 15 105 := .split 4 c1333 c1340 c1347
private def c1349 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1350 : Certificate 15 105 := .split 14 c1326 c1348 c1349
private def c1351 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1352 : Certificate 15 105 := .split 13 c1325 c1350 c1351
private def c1353 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1354 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1355 : Certificate 15 105 := .split 11 c1352 c1353 c1354
private def c1356 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1357 : Certificate 15 105 := .split 12 c1324 c1355 c1356
private def c1358 : Certificate 15 105 := .split 8 c1322 c1323 c1357
private def c1359 : Certificate 15 105 := .split 5 c1320 c1321 c1358
private def c1360 : Certificate 15 105 := .split 2 c1279 c1319 c1359
private def c1361 : Certificate 15 105 := .split 10 c1250 c1251 c1360
private def c1362 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1363 : Certificate 15 105 := .split 6 c1249 c1361 c1362
private def c1364 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1365 : Certificate 15 105 := .split 3 c1248 c1363 c1364
private def c1366 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1367 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1368 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1369 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1370 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1371 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1372 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1373 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1374 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1375 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1376 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1377 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1378 : Certificate 15 105 := .leaf 87
private def c1379 : Certificate 15 105 := .split 9 c1376 c1377 c1378
private def c1380 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1381 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1382 : Certificate 15 105 := .split 6 c1379 c1380 c1381
private def c1383 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1384 : Certificate 15 105 := .leaf 88
private def c1385 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1386 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1387 : Certificate 15 105 := .split 9 c1384 c1385 c1386
private def c1388 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1389 : Certificate 15 105 := .split 6 c1383 c1387 c1388
private def c1390 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1391 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1392 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1393 : Certificate 15 105 := .leaf 89
private def c1394 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1395 : Certificate 15 105 := .split 9 c1392 c1393 c1394
private def c1396 : Certificate 15 105 := .split 6 c1390 c1391 c1395
private def c1397 : Certificate 15 105 := .split 3 c1382 c1389 c1396
private def c1398 : Certificate 15 105 := .split 14 c1374 c1375 c1397
private def c1399 : Certificate 15 105 := .split 13 c1372 c1373 c1398
private def c1400 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1401 : Certificate 15 105 := .split 12 c1371 c1399 c1400
private def c1402 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1403 : Certificate 15 105 := .split 8 c1370 c1401 c1402
private def c1404 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1405 : Certificate 15 105 := .split 11 c1369 c1403 c1404
private def c1406 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1407 : Certificate 15 105 := .split 7 c1368 c1405 c1406
private def c1408 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1409 : Certificate 15 105 := .split 5 c1367 c1407 c1408
private def c1410 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1411 : Certificate 15 105 := .split 4 c1366 c1409 c1410
private def c1412 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1413 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1414 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1415 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1416 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1417 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1418 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1419 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1420 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1421 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1422 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1423 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1424 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1425 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1426 : Certificate 15 105 := .leaf 102
private def c1427 : Certificate 15 105 := .split 9 c1424 c1425 c1426
private def c1428 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1429 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1430 : Certificate 15 105 := .split 6 c1427 c1428 c1429
private def c1431 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1432 : Certificate 15 105 := .leaf 103
private def c1433 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1434 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1435 : Certificate 15 105 := .split 9 c1432 c1433 c1434
private def c1436 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1437 : Certificate 15 105 := .split 6 c1431 c1435 c1436
private def c1438 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1439 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1440 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1441 : Certificate 15 105 := .leaf 104
private def c1442 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1443 : Certificate 15 105 := .split 9 c1440 c1441 c1442
private def c1444 : Certificate 15 105 := .split 6 c1438 c1439 c1443
private def c1445 : Certificate 15 105 := .split 3 c1430 c1437 c1444
private def c1446 : Certificate 15 105 := .split 14 c1422 c1423 c1445
private def c1447 : Certificate 15 105 := .split 13 c1420 c1421 c1446
private def c1448 : Certificate 15 105 := .split 12 c1418 c1419 c1447
private def c1449 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1450 : Certificate 15 105 := .split 8 c1417 c1448 c1449
private def c1451 : Certificate 15 105 := .split 11 c1415 c1416 c1450
private def c1452 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1453 : Certificate 15 105 := .split 7 c1414 c1451 c1452
private def c1454 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1455 : Certificate 15 105 := .split 5 c1413 c1453 c1454
private def c1456 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1457 : Certificate 15 105 := .split 4 c1412 c1455 c1456
private def c1458 : Certificate 15 105 := .leaf 51
private def c1459 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1460 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1461 : Certificate 15 105 := .split 14 c1458 c1459 c1460
private def c1462 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1463 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1464 : Certificate 15 105 := .split 13 c1461 c1462 c1463
private def c1465 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1466 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1467 : Certificate 15 105 := .leaf 66
private def c1468 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1469 : Certificate 15 105 := .split 14 c1466 c1467 c1468
private def c1470 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1471 : Certificate 15 105 := .split 13 c1465 c1469 c1470
private def c1472 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1473 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1474 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1475 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1476 : Certificate 15 105 := .leaf 27
private def c1477 : Certificate 15 105 := .split 14 c1474 c1475 c1476
private def c1478 : Certificate 15 105 := .split 13 c1472 c1473 c1477
private def c1479 : Certificate 15 105 := .split 9 c1464 c1471 c1478
private def c1480 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1481 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1482 : Certificate 15 105 := .split 8 c1479 c1480 c1481
private def c1483 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1484 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1485 : Certificate 15 105 := .split 5 c1482 c1483 c1484
private def c1486 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1487 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1488 : Certificate 15 105 := .split 7 c1485 c1486 c1487
private def c1489 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1490 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1491 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1492 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1493 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1494 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1495 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1496 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1497 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1498 : Certificate 15 105 := .leaf 42
private def c1499 : Certificate 15 105 := .split 14 c1496 c1497 c1498
private def c1500 : Certificate 15 105 := .split 13 c1494 c1495 c1499
private def c1501 : Certificate 15 105 := .split 9 c1492 c1493 c1500
private def c1502 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1503 : Certificate 15 105 := .split 8 c1491 c1501 c1502
private def c1504 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1505 : Certificate 15 105 := .split 5 c1490 c1503 c1504
private def c1506 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1507 : Certificate 15 105 := .split 7 c1489 c1505 c1506
private def c1508 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1509 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1510 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1511 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1512 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1513 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1514 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1515 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1516 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1517 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1518 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1519 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1520 : Certificate 15 105 := .leaf 3
private def c1521 : Certificate 15 105 := .split 14 c1518 c1519 c1520
private def c1522 : Certificate 15 105 := .split 13 c1516 c1517 c1521
private def c1523 : Certificate 15 105 := .split 9 c1514 c1515 c1522
private def c1524 : Certificate 15 105 := .split 8 c1512 c1513 c1523
private def c1525 : Certificate 15 105 := .split 5 c1510 c1511 c1524
private def c1526 : Certificate 15 105 := .split 7 c1508 c1509 c1525
private def c1527 : Certificate 15 105 := .split 4 c1488 c1507 c1526
private def c1528 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1529 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1530 : Certificate 15 105 := .split 6 c1527 c1528 c1529
private def c1531 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1532 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1533 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1534 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1535 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1536 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1537 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1538 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1539 : Certificate 15 105 := .leaf 61
private def c1540 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1541 : Certificate 15 105 := .split 14 c1538 c1539 c1540
private def c1542 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1543 : Certificate 15 105 := .split 13 c1537 c1541 c1542
private def c1544 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1545 : Certificate 15 105 := .split 9 c1536 c1543 c1544
private def c1546 : Certificate 15 105 := .split 8 c1534 c1535 c1545
private def c1547 : Certificate 15 105 := .split 5 c1532 c1533 c1546
private def c1548 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1549 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1550 : Certificate 15 105 := .split 7 c1547 c1548 c1549
private def c1551 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1552 : Certificate 15 105 := .leaf 50
private def c1553 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1554 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1555 : Certificate 15 105 := .split 14 c1552 c1553 c1554
private def c1556 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1557 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1558 : Certificate 15 105 := .split 13 c1555 c1556 c1557
private def c1559 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1560 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1561 : Certificate 15 105 := .split 8 c1558 c1559 c1560
private def c1562 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1563 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1564 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1565 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1566 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1567 : Certificate 15 105 := .leaf 43
private def c1568 : Certificate 15 105 := .split 14 c1565 c1566 c1567
private def c1569 : Certificate 15 105 := .split 13 c1563 c1564 c1568
private def c1570 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1571 : Certificate 15 105 := .split 8 c1562 c1569 c1570
private def c1572 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1573 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1574 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1575 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1576 : Certificate 15 105 := .leaf 22
private def c1577 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1578 : Certificate 15 105 := .split 14 c1575 c1576 c1577
private def c1579 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1580 : Certificate 15 105 := .split 13 c1574 c1578 c1579
private def c1581 : Certificate 15 105 := .split 8 c1572 c1573 c1580
private def c1582 : Certificate 15 105 := .split 5 c1561 c1571 c1581
private def c1583 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1584 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1585 : Certificate 15 105 := .split 9 c1582 c1583 c1584
private def c1586 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1587 : Certificate 15 105 := .split 7 c1551 c1585 c1586
private def c1588 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1589 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1590 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1591 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1592 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1593 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1594 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1595 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1596 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1597 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1598 : Certificate 15 105 := .leaf 10
private def c1599 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1600 : Certificate 15 105 := .split 14 c1597 c1598 c1599
private def c1601 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1602 : Certificate 15 105 := .split 13 c1596 c1600 c1601
private def c1603 : Certificate 15 105 := .split 9 c1594 c1595 c1602
private def c1604 : Certificate 15 105 := .split 8 c1592 c1593 c1603
private def c1605 : Certificate 15 105 := .split 5 c1590 c1591 c1604
private def c1606 : Certificate 15 105 := .split 7 c1588 c1589 c1605
private def c1607 : Certificate 15 105 := .split 4 c1550 c1587 c1606
private def c1608 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1609 : Certificate 15 105 := .split 6 c1531 c1607 c1608
private def c1610 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1611 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1612 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1613 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1614 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1615 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1616 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1617 : Certificate 15 105 := .leaf 65
private def c1618 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1619 : Certificate 15 105 := .split 14 c1616 c1617 c1618
private def c1620 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1621 : Certificate 15 105 := .split 13 c1615 c1619 c1620
private def c1622 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1623 : Certificate 15 105 := .split 9 c1614 c1621 c1622
private def c1624 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1625 : Certificate 15 105 := .split 8 c1613 c1623 c1624
private def c1626 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1627 : Certificate 15 105 := .split 5 c1612 c1625 c1626
private def c1628 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1629 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1630 : Certificate 15 105 := .split 7 c1627 c1628 c1629
private def c1631 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1632 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1633 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1634 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1635 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1636 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1637 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1638 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1639 : Certificate 15 105 := .leaf 44
private def c1640 : Certificate 15 105 := .split 14 c1637 c1638 c1639
private def c1641 : Certificate 15 105 := .split 13 c1635 c1636 c1640
private def c1642 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1643 : Certificate 15 105 := .split 9 c1634 c1641 c1642
private def c1644 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1645 : Certificate 15 105 := .split 8 c1633 c1643 c1644
private def c1646 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1647 : Certificate 15 105 := .split 5 c1632 c1645 c1646
private def c1648 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1649 : Certificate 15 105 := .split 7 c1631 c1647 c1648
private def c1650 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1651 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1652 : Certificate 15 105 := .leaf 46
private def c1653 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1654 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1655 : Certificate 15 105 := .split 9 c1652 c1653 c1654
private def c1656 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1657 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1658 : Certificate 15 105 := .split 8 c1655 c1656 c1657
private def c1659 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1660 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1661 : Certificate 15 105 := .leaf 25
private def c1662 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1663 : Certificate 15 105 := .split 9 c1660 c1661 c1662
private def c1664 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1665 : Certificate 15 105 := .split 8 c1659 c1663 c1664
private def c1666 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1667 : Certificate 15 105 := .bad {1,2,5,8,12}
private def c1668 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1669 : Certificate 15 105 := .bad {6,7,8,9,14}
private def c1670 : Certificate 15 105 := .leaf 7
private def c1671 : Certificate 15 105 := .split 9 c1668 c1669 c1670
private def c1672 : Certificate 15 105 := .split 8 c1666 c1667 c1671
private def c1673 : Certificate 15 105 := .split 5 c1658 c1665 c1672
private def c1674 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1675 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1676 : Certificate 15 105 := .split 14 c1673 c1674 c1675
private def c1677 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1678 : Certificate 15 105 := .bad {3,4,5,9,13}
private def c1679 : Certificate 15 105 := .split 13 c1676 c1677 c1678
private def c1680 : Certificate 15 105 := .split 7 c1650 c1651 c1679
private def c1681 : Certificate 15 105 := .split 4 c1630 c1649 c1680
private def c1682 : Certificate 15 105 := .split 6 c1610 c1611 c1681
private def c1683 : Certificate 15 105 := .split 3 c1530 c1609 c1682
private def c1684 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1685 : Certificate 15 105 := .bad {10,11,12,13,14}
private def c1686 : Certificate 15 105 := .split 12 c1683 c1684 c1685
private def c1687 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1688 : Certificate 15 105 := .bad {0,2,4,7,11}
private def c1689 : Certificate 15 105 := .split 11 c1686 c1687 c1688
private def c1690 : Certificate 15 105 := .split 2 c1411 c1457 c1689
private def c1691 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1692 : Certificate 15 105 := .bad {0,1,3,6,10}
private def c1693 : Certificate 15 105 := .split 10 c1690 c1691 c1692
private def c1694 : Certificate 15 105 := .split 1 c1247 c1365 c1693
private def c1695 : Certificate 15 105 := .split 0 c564 c1129 c1694

def SixClassifyCertificate : Certificate 15 105 := c1695

private def p1695 : Fin 15 → Option (Fin 3) := fun _ => none
private def p564 : Fin 15 → Option (Fin 3) := Function.update p1695 0 (some 0)
private def p327 : Fin 15 → Option (Fin 3) := Function.update p564 1 (some 0)
private def p324 : Fin 15 → Option (Fin 3) := Function.update p327 3 (some 0)
private def p231 : Fin 15 → Option (Fin 3) := Function.update p324 2 (some 0)
private def p228 : Fin 15 → Option (Fin 3) := Function.update p231 4 (some 0)
private def p225 : Fin 15 → Option (Fin 3) := Function.update p228 5 (some 0)
private def p72 : Fin 15 → Option (Fin 3) := Function.update p225 6 (some 0)
private def p69 : Fin 15 → Option (Fin 3) := Function.update p72 10 (some 0)
private def p30 : Fin 15 → Option (Fin 3) := Function.update p69 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked30 : checkCertificateUsing sixRows domain allow p30 c30 = true := by
  decide +kernel

private def p49 : Fin 15 → Option (Fin 3) := Function.update p69 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked49 : checkCertificateUsing sixRows domain allow p49 c49 = true := by
  decide +kernel

private def p68 : Fin 15 → Option (Fin 3) := Function.update p69 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked68 : checkCertificateUsing sixRows domain allow p68 c68 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked69 : checkCertificateUsing sixRows domain allow p69 c69 = true := by
  change (checkCertificateUsing sixRows domain allow p30 c30 && checkCertificateUsing sixRows domain allow p49 c49 && checkCertificateUsing sixRows domain allow p68 c68) = true
  simp only [checked30, checked49, checked68] <;> rfl

private def p70 : Fin 15 → Option (Fin 3) := Function.update p72 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked70 : checkCertificateUsing sixRows domain allow p70 c70 = true := by
  decide +kernel

private def p71 : Fin 15 → Option (Fin 3) := Function.update p72 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked71 : checkCertificateUsing sixRows domain allow p71 c71 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked72 : checkCertificateUsing sixRows domain allow p72 c72 = true := by
  change (checkCertificateUsing sixRows domain allow p69 c69 && checkCertificateUsing sixRows domain allow p70 c70 && checkCertificateUsing sixRows domain allow p71 c71) = true
  simp only [checked69, checked70, checked71] <;> rfl

private def p145 : Fin 15 → Option (Fin 3) := Function.update p225 6 (some 1)
private def p73 : Fin 15 → Option (Fin 3) := Function.update p145 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked73 : checkCertificateUsing sixRows domain allow p73 c73 = true := by
  decide +kernel

private def p143 : Fin 15 → Option (Fin 3) := Function.update p145 10 (some 1)
private def p92 : Fin 15 → Option (Fin 3) := Function.update p143 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked92 : checkCertificateUsing sixRows domain allow p92 c92 = true := by
  decide +kernel

private def p123 : Fin 15 → Option (Fin 3) := Function.update p143 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked123 : checkCertificateUsing sixRows domain allow p123 c123 = true := by
  decide +kernel

private def p142 : Fin 15 → Option (Fin 3) := Function.update p143 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked142 : checkCertificateUsing sixRows domain allow p142 c142 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked143 : checkCertificateUsing sixRows domain allow p143 c143 = true := by
  change (checkCertificateUsing sixRows domain allow p92 c92 && checkCertificateUsing sixRows domain allow p123 c123 && checkCertificateUsing sixRows domain allow p142 c142) = true
  simp only [checked92, checked123, checked142] <;> rfl

private def p144 : Fin 15 → Option (Fin 3) := Function.update p145 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked144 : checkCertificateUsing sixRows domain allow p144 c144 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked145 : checkCertificateUsing sixRows domain allow p145 c145 = true := by
  change (checkCertificateUsing sixRows domain allow p73 c73 && checkCertificateUsing sixRows domain allow p143 c143 && checkCertificateUsing sixRows domain allow p144 c144) = true
  simp only [checked73, checked143, checked144] <;> rfl

private def p224 : Fin 15 → Option (Fin 3) := Function.update p225 6 (some 2)
private def p146 : Fin 15 → Option (Fin 3) := Function.update p224 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked146 : checkCertificateUsing sixRows domain allow p146 c146 = true := by
  decide +kernel

private def p147 : Fin 15 → Option (Fin 3) := Function.update p224 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked147 : checkCertificateUsing sixRows domain allow p147 c147 = true := by
  decide +kernel

private def p223 : Fin 15 → Option (Fin 3) := Function.update p224 10 (some 2)
private def p166 : Fin 15 → Option (Fin 3) := Function.update p223 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked166 : checkCertificateUsing sixRows domain allow p166 c166 = true := by
  decide +kernel

private def p185 : Fin 15 → Option (Fin 3) := Function.update p223 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked185 : checkCertificateUsing sixRows domain allow p185 c185 = true := by
  decide +kernel

private def p222 : Fin 15 → Option (Fin 3) := Function.update p223 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked222 : checkCertificateUsing sixRows domain allow p222 c222 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked223 : checkCertificateUsing sixRows domain allow p223 c223 = true := by
  change (checkCertificateUsing sixRows domain allow p166 c166 && checkCertificateUsing sixRows domain allow p185 c185 && checkCertificateUsing sixRows domain allow p222 c222) = true
  simp only [checked166, checked185, checked222] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked224 : checkCertificateUsing sixRows domain allow p224 c224 = true := by
  change (checkCertificateUsing sixRows domain allow p146 c146 && checkCertificateUsing sixRows domain allow p147 c147 && checkCertificateUsing sixRows domain allow p223 c223) = true
  simp only [checked146, checked147, checked223] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked225 : checkCertificateUsing sixRows domain allow p225 c225 = true := by
  change (checkCertificateUsing sixRows domain allow p72 c72 && checkCertificateUsing sixRows domain allow p145 c145 && checkCertificateUsing sixRows domain allow p224 c224) = true
  simp only [checked72, checked145, checked224] <;> rfl

private def p226 : Fin 15 → Option (Fin 3) := Function.update p228 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked226 : checkCertificateUsing sixRows domain allow p226 c226 = true := by
  decide +kernel

private def p227 : Fin 15 → Option (Fin 3) := Function.update p228 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked227 : checkCertificateUsing sixRows domain allow p227 c227 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked228 : checkCertificateUsing sixRows domain allow p228 c228 = true := by
  change (checkCertificateUsing sixRows domain allow p225 c225 && checkCertificateUsing sixRows domain allow p226 c226 && checkCertificateUsing sixRows domain allow p227 c227) = true
  simp only [checked225, checked226, checked227] <;> rfl

private def p229 : Fin 15 → Option (Fin 3) := Function.update p231 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked229 : checkCertificateUsing sixRows domain allow p229 c229 = true := by
  decide +kernel

private def p230 : Fin 15 → Option (Fin 3) := Function.update p231 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked230 : checkCertificateUsing sixRows domain allow p230 c230 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked231 : checkCertificateUsing sixRows domain allow p231 c231 = true := by
  change (checkCertificateUsing sixRows domain allow p228 c228 && checkCertificateUsing sixRows domain allow p229 c229 && checkCertificateUsing sixRows domain allow p230 c230) = true
  simp only [checked228, checked229, checked230] <;> rfl

private def p277 : Fin 15 → Option (Fin 3) := Function.update p324 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked277 : checkCertificateUsing sixRows domain allow p277 c277 = true := by
  decide +kernel

private def p323 : Fin 15 → Option (Fin 3) := Function.update p324 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked323 : checkCertificateUsing sixRows domain allow p323 c323 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked324 : checkCertificateUsing sixRows domain allow p324 c324 = true := by
  change (checkCertificateUsing sixRows domain allow p231 c231 && checkCertificateUsing sixRows domain allow p277 c277 && checkCertificateUsing sixRows domain allow p323 c323) = true
  simp only [checked231, checked277, checked323] <;> rfl

private def p325 : Fin 15 → Option (Fin 3) := Function.update p327 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked325 : checkCertificateUsing sixRows domain allow p325 c325 = true := by
  decide +kernel

private def p326 : Fin 15 → Option (Fin 3) := Function.update p327 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked326 : checkCertificateUsing sixRows domain allow p326 c326 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked327 : checkCertificateUsing sixRows domain allow p327 c327 = true := by
  change (checkCertificateUsing sixRows domain allow p324 c324 && checkCertificateUsing sixRows domain allow p325 c325 && checkCertificateUsing sixRows domain allow p326 c326) = true
  simp only [checked324, checked325, checked326] <;> rfl

private def p445 : Fin 15 → Option (Fin 3) := Function.update p564 1 (some 1)
private def p328 : Fin 15 → Option (Fin 3) := Function.update p445 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked328 : checkCertificateUsing sixRows domain allow p328 c328 = true := by
  decide +kernel

private def p443 : Fin 15 → Option (Fin 3) := Function.update p445 3 (some 1)
private def p329 : Fin 15 → Option (Fin 3) := Function.update p443 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked329 : checkCertificateUsing sixRows domain allow p329 c329 = true := by
  decide +kernel

private def p330 : Fin 15 → Option (Fin 3) := Function.update p443 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked330 : checkCertificateUsing sixRows domain allow p330 c330 = true := by
  decide +kernel

private def p442 : Fin 15 → Option (Fin 3) := Function.update p443 6 (some 2)
private def p331 : Fin 15 → Option (Fin 3) := Function.update p442 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked331 : checkCertificateUsing sixRows domain allow p331 c331 = true := by
  decide +kernel

private def p332 : Fin 15 → Option (Fin 3) := Function.update p442 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked332 : checkCertificateUsing sixRows domain allow p332 c332 = true := by
  decide +kernel

private def p441 : Fin 15 → Option (Fin 3) := Function.update p442 10 (some 2)
private def p372 : Fin 15 → Option (Fin 3) := Function.update p441 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked372 : checkCertificateUsing sixRows domain allow p372 c372 = true := by
  decide +kernel

private def p412 : Fin 15 → Option (Fin 3) := Function.update p441 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked412 : checkCertificateUsing sixRows domain allow p412 c412 = true := by
  decide +kernel

private def p440 : Fin 15 → Option (Fin 3) := Function.update p441 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked440 : checkCertificateUsing sixRows domain allow p440 c440 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked441 : checkCertificateUsing sixRows domain allow p441 c441 = true := by
  change (checkCertificateUsing sixRows domain allow p372 c372 && checkCertificateUsing sixRows domain allow p412 c412 && checkCertificateUsing sixRows domain allow p440 c440) = true
  simp only [checked372, checked412, checked440] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked442 : checkCertificateUsing sixRows domain allow p442 c442 = true := by
  change (checkCertificateUsing sixRows domain allow p331 c331 && checkCertificateUsing sixRows domain allow p332 c332 && checkCertificateUsing sixRows domain allow p441 c441) = true
  simp only [checked331, checked332, checked441] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked443 : checkCertificateUsing sixRows domain allow p443 c443 = true := by
  change (checkCertificateUsing sixRows domain allow p329 c329 && checkCertificateUsing sixRows domain allow p330 c330 && checkCertificateUsing sixRows domain allow p442 c442) = true
  simp only [checked329, checked330, checked442] <;> rfl

private def p444 : Fin 15 → Option (Fin 3) := Function.update p445 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked444 : checkCertificateUsing sixRows domain allow p444 c444 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked445 : checkCertificateUsing sixRows domain allow p445 c445 = true := by
  change (checkCertificateUsing sixRows domain allow p328 c328 && checkCertificateUsing sixRows domain allow p443 c443 && checkCertificateUsing sixRows domain allow p444 c444) = true
  simp only [checked328, checked443, checked444] <;> rfl

private def p563 : Fin 15 → Option (Fin 3) := Function.update p564 1 (some 2)
private def p446 : Fin 15 → Option (Fin 3) := Function.update p563 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked446 : checkCertificateUsing sixRows domain allow p446 c446 = true := by
  decide +kernel

private def p447 : Fin 15 → Option (Fin 3) := Function.update p563 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked447 : checkCertificateUsing sixRows domain allow p447 c447 = true := by
  decide +kernel

private def p562 : Fin 15 → Option (Fin 3) := Function.update p563 3 (some 2)
private def p448 : Fin 15 → Option (Fin 3) := Function.update p562 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked448 : checkCertificateUsing sixRows domain allow p448 c448 = true := by
  decide +kernel

private def p449 : Fin 15 → Option (Fin 3) := Function.update p562 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked449 : checkCertificateUsing sixRows domain allow p449 c449 = true := by
  decide +kernel

private def p561 : Fin 15 → Option (Fin 3) := Function.update p562 6 (some 2)
private def p450 : Fin 15 → Option (Fin 3) := Function.update p561 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked450 : checkCertificateUsing sixRows domain allow p450 c450 = true := by
  decide +kernel

private def p451 : Fin 15 → Option (Fin 3) := Function.update p561 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked451 : checkCertificateUsing sixRows domain allow p451 c451 = true := by
  decide +kernel

private def p560 : Fin 15 → Option (Fin 3) := Function.update p561 10 (some 2)
private def p491 : Fin 15 → Option (Fin 3) := Function.update p560 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked491 : checkCertificateUsing sixRows domain allow p491 c491 = true := by
  decide +kernel

private def p519 : Fin 15 → Option (Fin 3) := Function.update p560 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked519 : checkCertificateUsing sixRows domain allow p519 c519 = true := by
  decide +kernel

private def p559 : Fin 15 → Option (Fin 3) := Function.update p560 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked559 : checkCertificateUsing sixRows domain allow p559 c559 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked560 : checkCertificateUsing sixRows domain allow p560 c560 = true := by
  change (checkCertificateUsing sixRows domain allow p491 c491 && checkCertificateUsing sixRows domain allow p519 c519 && checkCertificateUsing sixRows domain allow p559 c559) = true
  simp only [checked491, checked519, checked559] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked561 : checkCertificateUsing sixRows domain allow p561 c561 = true := by
  change (checkCertificateUsing sixRows domain allow p450 c450 && checkCertificateUsing sixRows domain allow p451 c451 && checkCertificateUsing sixRows domain allow p560 c560) = true
  simp only [checked450, checked451, checked560] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked562 : checkCertificateUsing sixRows domain allow p562 c562 = true := by
  change (checkCertificateUsing sixRows domain allow p448 c448 && checkCertificateUsing sixRows domain allow p449 c449 && checkCertificateUsing sixRows domain allow p561 c561) = true
  simp only [checked448, checked449, checked561] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked563 : checkCertificateUsing sixRows domain allow p563 c563 = true := by
  change (checkCertificateUsing sixRows domain allow p446 c446 && checkCertificateUsing sixRows domain allow p447 c447 && checkCertificateUsing sixRows domain allow p562 c562) = true
  simp only [checked446, checked447, checked562] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked564 : checkCertificateUsing sixRows domain allow p564 c564 = true := by
  change (checkCertificateUsing sixRows domain allow p327 c327 && checkCertificateUsing sixRows domain allow p445 c445 && checkCertificateUsing sixRows domain allow p563 c563) = true
  simp only [checked327, checked445, checked563] <;> rfl

private def p1129 : Fin 15 → Option (Fin 3) := Function.update p1695 0 (some 1)
private def p682 : Fin 15 → Option (Fin 3) := Function.update p1129 1 (some 0)
private def p565 : Fin 15 → Option (Fin 3) := Function.update p682 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked565 : checkCertificateUsing sixRows domain allow p565 c565 = true := by
  decide +kernel

private def p566 : Fin 15 → Option (Fin 3) := Function.update p682 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked566 : checkCertificateUsing sixRows domain allow p566 c566 = true := by
  decide +kernel

private def p681 : Fin 15 → Option (Fin 3) := Function.update p682 3 (some 2)
private def p567 : Fin 15 → Option (Fin 3) := Function.update p681 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked567 : checkCertificateUsing sixRows domain allow p567 c567 = true := by
  decide +kernel

private def p679 : Fin 15 → Option (Fin 3) := Function.update p681 6 (some 1)
private def p568 : Fin 15 → Option (Fin 3) := Function.update p679 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked568 : checkCertificateUsing sixRows domain allow p568 c568 = true := by
  decide +kernel

private def p677 : Fin 15 → Option (Fin 3) := Function.update p679 10 (some 1)
private def p608 : Fin 15 → Option (Fin 3) := Function.update p677 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked608 : checkCertificateUsing sixRows domain allow p608 c608 = true := by
  decide +kernel

private def p648 : Fin 15 → Option (Fin 3) := Function.update p677 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked648 : checkCertificateUsing sixRows domain allow p648 c648 = true := by
  decide +kernel

private def p676 : Fin 15 → Option (Fin 3) := Function.update p677 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked676 : checkCertificateUsing sixRows domain allow p676 c676 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked677 : checkCertificateUsing sixRows domain allow p677 c677 = true := by
  change (checkCertificateUsing sixRows domain allow p608 c608 && checkCertificateUsing sixRows domain allow p648 c648 && checkCertificateUsing sixRows domain allow p676 c676) = true
  simp only [checked608, checked648, checked676] <;> rfl

private def p678 : Fin 15 → Option (Fin 3) := Function.update p679 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked678 : checkCertificateUsing sixRows domain allow p678 c678 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked679 : checkCertificateUsing sixRows domain allow p679 c679 = true := by
  change (checkCertificateUsing sixRows domain allow p568 c568 && checkCertificateUsing sixRows domain allow p677 c677 && checkCertificateUsing sixRows domain allow p678 c678) = true
  simp only [checked568, checked677, checked678] <;> rfl

private def p680 : Fin 15 → Option (Fin 3) := Function.update p681 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked680 : checkCertificateUsing sixRows domain allow p680 c680 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked681 : checkCertificateUsing sixRows domain allow p681 c681 = true := by
  change (checkCertificateUsing sixRows domain allow p567 c567 && checkCertificateUsing sixRows domain allow p679 c679 && checkCertificateUsing sixRows domain allow p680 c680) = true
  simp only [checked567, checked679, checked680] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked682 : checkCertificateUsing sixRows domain allow p682 c682 = true := by
  change (checkCertificateUsing sixRows domain allow p565 c565 && checkCertificateUsing sixRows domain allow p566 c566 && checkCertificateUsing sixRows domain allow p681 c681) = true
  simp only [checked565, checked566, checked681] <;> rfl

private def p1010 : Fin 15 → Option (Fin 3) := Function.update p1129 1 (some 1)
private def p1007 : Fin 15 → Option (Fin 3) := Function.update p1010 6 (some 0)
private def p728 : Fin 15 → Option (Fin 3) := Function.update p1007 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked728 : checkCertificateUsing sixRows domain allow p728 c728 = true := by
  decide +kernel

private def p960 : Fin 15 → Option (Fin 3) := Function.update p1007 2 (some 1)
private def p957 : Fin 15 → Option (Fin 3) := Function.update p960 7 (some 0)
private def p954 : Fin 15 → Option (Fin 3) := Function.update p957 8 (some 0)
private def p801 : Fin 15 → Option (Fin 3) := Function.update p954 3 (some 0)
private def p798 : Fin 15 → Option (Fin 3) := Function.update p801 10 (some 0)
private def p759 : Fin 15 → Option (Fin 3) := Function.update p798 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked759 : checkCertificateUsing sixRows domain allow p759 c759 = true := by
  decide +kernel

private def p778 : Fin 15 → Option (Fin 3) := Function.update p798 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked778 : checkCertificateUsing sixRows domain allow p778 c778 = true := by
  decide +kernel

private def p797 : Fin 15 → Option (Fin 3) := Function.update p798 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked797 : checkCertificateUsing sixRows domain allow p797 c797 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked798 : checkCertificateUsing sixRows domain allow p798 c798 = true := by
  change (checkCertificateUsing sixRows domain allow p759 c759 && checkCertificateUsing sixRows domain allow p778 c778 && checkCertificateUsing sixRows domain allow p797 c797) = true
  simp only [checked759, checked778, checked797] <;> rfl

private def p799 : Fin 15 → Option (Fin 3) := Function.update p801 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked799 : checkCertificateUsing sixRows domain allow p799 c799 = true := by
  decide +kernel

private def p800 : Fin 15 → Option (Fin 3) := Function.update p801 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked800 : checkCertificateUsing sixRows domain allow p800 c800 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked801 : checkCertificateUsing sixRows domain allow p801 c801 = true := by
  change (checkCertificateUsing sixRows domain allow p798 c798 && checkCertificateUsing sixRows domain allow p799 c799 && checkCertificateUsing sixRows domain allow p800 c800) = true
  simp only [checked798, checked799, checked800] <;> rfl

private def p874 : Fin 15 → Option (Fin 3) := Function.update p954 3 (some 1)
private def p802 : Fin 15 → Option (Fin 3) := Function.update p874 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked802 : checkCertificateUsing sixRows domain allow p802 c802 = true := by
  decide +kernel

private def p803 : Fin 15 → Option (Fin 3) := Function.update p874 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked803 : checkCertificateUsing sixRows domain allow p803 c803 = true := by
  decide +kernel

private def p873 : Fin 15 → Option (Fin 3) := Function.update p874 10 (some 2)
private def p822 : Fin 15 → Option (Fin 3) := Function.update p873 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked822 : checkCertificateUsing sixRows domain allow p822 c822 = true := by
  decide +kernel

private def p853 : Fin 15 → Option (Fin 3) := Function.update p873 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked853 : checkCertificateUsing sixRows domain allow p853 c853 = true := by
  decide +kernel

private def p872 : Fin 15 → Option (Fin 3) := Function.update p873 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked872 : checkCertificateUsing sixRows domain allow p872 c872 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked873 : checkCertificateUsing sixRows domain allow p873 c873 = true := by
  change (checkCertificateUsing sixRows domain allow p822 c822 && checkCertificateUsing sixRows domain allow p853 c853 && checkCertificateUsing sixRows domain allow p872 c872) = true
  simp only [checked822, checked853, checked872] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked874 : checkCertificateUsing sixRows domain allow p874 c874 = true := by
  change (checkCertificateUsing sixRows domain allow p802 c802 && checkCertificateUsing sixRows domain allow p803 c803 && checkCertificateUsing sixRows domain allow p873 c873) = true
  simp only [checked802, checked803, checked873] <;> rfl

private def p953 : Fin 15 → Option (Fin 3) := Function.update p954 3 (some 2)
private def p875 : Fin 15 → Option (Fin 3) := Function.update p953 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked875 : checkCertificateUsing sixRows domain allow p875 c875 = true := by
  decide +kernel

private def p951 : Fin 15 → Option (Fin 3) := Function.update p953 10 (some 1)
private def p894 : Fin 15 → Option (Fin 3) := Function.update p951 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked894 : checkCertificateUsing sixRows domain allow p894 c894 = true := by
  decide +kernel

private def p913 : Fin 15 → Option (Fin 3) := Function.update p951 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked913 : checkCertificateUsing sixRows domain allow p913 c913 = true := by
  decide +kernel

private def p950 : Fin 15 → Option (Fin 3) := Function.update p951 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked950 : checkCertificateUsing sixRows domain allow p950 c950 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked951 : checkCertificateUsing sixRows domain allow p951 c951 = true := by
  change (checkCertificateUsing sixRows domain allow p894 c894 && checkCertificateUsing sixRows domain allow p913 c913 && checkCertificateUsing sixRows domain allow p950 c950) = true
  simp only [checked894, checked913, checked950] <;> rfl

private def p952 : Fin 15 → Option (Fin 3) := Function.update p953 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked952 : checkCertificateUsing sixRows domain allow p952 c952 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked953 : checkCertificateUsing sixRows domain allow p953 c953 = true := by
  change (checkCertificateUsing sixRows domain allow p875 c875 && checkCertificateUsing sixRows domain allow p951 c951 && checkCertificateUsing sixRows domain allow p952 c952) = true
  simp only [checked875, checked951, checked952] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked954 : checkCertificateUsing sixRows domain allow p954 c954 = true := by
  change (checkCertificateUsing sixRows domain allow p801 c801 && checkCertificateUsing sixRows domain allow p874 c874 && checkCertificateUsing sixRows domain allow p953 c953) = true
  simp only [checked801, checked874, checked953] <;> rfl

private def p955 : Fin 15 → Option (Fin 3) := Function.update p957 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked955 : checkCertificateUsing sixRows domain allow p955 c955 = true := by
  decide +kernel

private def p956 : Fin 15 → Option (Fin 3) := Function.update p957 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked956 : checkCertificateUsing sixRows domain allow p956 c956 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked957 : checkCertificateUsing sixRows domain allow p957 c957 = true := by
  change (checkCertificateUsing sixRows domain allow p954 c954 && checkCertificateUsing sixRows domain allow p955 c955 && checkCertificateUsing sixRows domain allow p956 c956) = true
  simp only [checked954, checked955, checked956] <;> rfl

private def p958 : Fin 15 → Option (Fin 3) := Function.update p960 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked958 : checkCertificateUsing sixRows domain allow p958 c958 = true := by
  decide +kernel

private def p959 : Fin 15 → Option (Fin 3) := Function.update p960 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked959 : checkCertificateUsing sixRows domain allow p959 c959 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked960 : checkCertificateUsing sixRows domain allow p960 c960 = true := by
  change (checkCertificateUsing sixRows domain allow p957 c957 && checkCertificateUsing sixRows domain allow p958 c958 && checkCertificateUsing sixRows domain allow p959 c959) = true
  simp only [checked957, checked958, checked959] <;> rfl

private def p1006 : Fin 15 → Option (Fin 3) := Function.update p1007 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1006 : checkCertificateUsing sixRows domain allow p1006 c1006 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1007 : checkCertificateUsing sixRows domain allow p1007 c1007 = true := by
  change (checkCertificateUsing sixRows domain allow p728 c728 && checkCertificateUsing sixRows domain allow p960 c960 && checkCertificateUsing sixRows domain allow p1006 c1006) = true
  simp only [checked728, checked960, checked1006] <;> rfl

private def p1008 : Fin 15 → Option (Fin 3) := Function.update p1010 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1008 : checkCertificateUsing sixRows domain allow p1008 c1008 = true := by
  decide +kernel

private def p1009 : Fin 15 → Option (Fin 3) := Function.update p1010 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1009 : checkCertificateUsing sixRows domain allow p1009 c1009 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1010 : checkCertificateUsing sixRows domain allow p1010 c1010 = true := by
  change (checkCertificateUsing sixRows domain allow p1007 c1007 && checkCertificateUsing sixRows domain allow p1008 c1008 && checkCertificateUsing sixRows domain allow p1009 c1009) = true
  simp only [checked1007, checked1008, checked1009] <;> rfl

private def p1128 : Fin 15 → Option (Fin 3) := Function.update p1129 1 (some 2)
private def p1011 : Fin 15 → Option (Fin 3) := Function.update p1128 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1011 : checkCertificateUsing sixRows domain allow p1011 c1011 = true := by
  decide +kernel

private def p1012 : Fin 15 → Option (Fin 3) := Function.update p1128 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1012 : checkCertificateUsing sixRows domain allow p1012 c1012 = true := by
  decide +kernel

private def p1127 : Fin 15 → Option (Fin 3) := Function.update p1128 3 (some 2)
private def p1013 : Fin 15 → Option (Fin 3) := Function.update p1127 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1013 : checkCertificateUsing sixRows domain allow p1013 c1013 = true := by
  decide +kernel

private def p1014 : Fin 15 → Option (Fin 3) := Function.update p1127 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1014 : checkCertificateUsing sixRows domain allow p1014 c1014 = true := by
  decide +kernel

private def p1126 : Fin 15 → Option (Fin 3) := Function.update p1127 6 (some 2)
private def p1015 : Fin 15 → Option (Fin 3) := Function.update p1126 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1015 : checkCertificateUsing sixRows domain allow p1015 c1015 = true := by
  decide +kernel

private def p1124 : Fin 15 → Option (Fin 3) := Function.update p1126 10 (some 1)
private def p1043 : Fin 15 → Option (Fin 3) := Function.update p1124 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1043 : checkCertificateUsing sixRows domain allow p1043 c1043 = true := by
  decide +kernel

private def p1083 : Fin 15 → Option (Fin 3) := Function.update p1124 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1083 : checkCertificateUsing sixRows domain allow p1083 c1083 = true := by
  decide +kernel

private def p1123 : Fin 15 → Option (Fin 3) := Function.update p1124 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1123 : checkCertificateUsing sixRows domain allow p1123 c1123 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1124 : checkCertificateUsing sixRows domain allow p1124 c1124 = true := by
  change (checkCertificateUsing sixRows domain allow p1043 c1043 && checkCertificateUsing sixRows domain allow p1083 c1083 && checkCertificateUsing sixRows domain allow p1123 c1123) = true
  simp only [checked1043, checked1083, checked1123] <;> rfl

private def p1125 : Fin 15 → Option (Fin 3) := Function.update p1126 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1125 : checkCertificateUsing sixRows domain allow p1125 c1125 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1126 : checkCertificateUsing sixRows domain allow p1126 c1126 = true := by
  change (checkCertificateUsing sixRows domain allow p1015 c1015 && checkCertificateUsing sixRows domain allow p1124 c1124 && checkCertificateUsing sixRows domain allow p1125 c1125) = true
  simp only [checked1015, checked1124, checked1125] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1127 : checkCertificateUsing sixRows domain allow p1127 c1127 = true := by
  change (checkCertificateUsing sixRows domain allow p1013 c1013 && checkCertificateUsing sixRows domain allow p1014 c1014 && checkCertificateUsing sixRows domain allow p1126 c1126) = true
  simp only [checked1013, checked1014, checked1126] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1128 : checkCertificateUsing sixRows domain allow p1128 c1128 = true := by
  change (checkCertificateUsing sixRows domain allow p1011 c1011 && checkCertificateUsing sixRows domain allow p1012 c1012 && checkCertificateUsing sixRows domain allow p1127 c1127) = true
  simp only [checked1011, checked1012, checked1127] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1129 : checkCertificateUsing sixRows domain allow p1129 c1129 = true := by
  change (checkCertificateUsing sixRows domain allow p682 c682 && checkCertificateUsing sixRows domain allow p1010 c1010 && checkCertificateUsing sixRows domain allow p1128 c1128) = true
  simp only [checked682, checked1010, checked1128] <;> rfl

private def p1694 : Fin 15 → Option (Fin 3) := Function.update p1695 0 (some 2)
private def p1247 : Fin 15 → Option (Fin 3) := Function.update p1694 1 (some 0)
private def p1130 : Fin 15 → Option (Fin 3) := Function.update p1247 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1130 : checkCertificateUsing sixRows domain allow p1130 c1130 = true := by
  decide +kernel

private def p1245 : Fin 15 → Option (Fin 3) := Function.update p1247 3 (some 1)
private def p1131 : Fin 15 → Option (Fin 3) := Function.update p1245 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1131 : checkCertificateUsing sixRows domain allow p1131 c1131 = true := by
  decide +kernel

private def p1243 : Fin 15 → Option (Fin 3) := Function.update p1245 6 (some 1)
private def p1132 : Fin 15 → Option (Fin 3) := Function.update p1243 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1132 : checkCertificateUsing sixRows domain allow p1132 c1132 = true := by
  decide +kernel

private def p1241 : Fin 15 → Option (Fin 3) := Function.update p1243 10 (some 1)
private def p1172 : Fin 15 → Option (Fin 3) := Function.update p1241 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1172 : checkCertificateUsing sixRows domain allow p1172 c1172 = true := by
  decide +kernel

private def p1200 : Fin 15 → Option (Fin 3) := Function.update p1241 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1200 : checkCertificateUsing sixRows domain allow p1200 c1200 = true := by
  decide +kernel

private def p1240 : Fin 15 → Option (Fin 3) := Function.update p1241 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1240 : checkCertificateUsing sixRows domain allow p1240 c1240 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1241 : checkCertificateUsing sixRows domain allow p1241 c1241 = true := by
  change (checkCertificateUsing sixRows domain allow p1172 c1172 && checkCertificateUsing sixRows domain allow p1200 c1200 && checkCertificateUsing sixRows domain allow p1240 c1240) = true
  simp only [checked1172, checked1200, checked1240] <;> rfl

private def p1242 : Fin 15 → Option (Fin 3) := Function.update p1243 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1242 : checkCertificateUsing sixRows domain allow p1242 c1242 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1243 : checkCertificateUsing sixRows domain allow p1243 c1243 = true := by
  change (checkCertificateUsing sixRows domain allow p1132 c1132 && checkCertificateUsing sixRows domain allow p1241 c1241 && checkCertificateUsing sixRows domain allow p1242 c1242) = true
  simp only [checked1132, checked1241, checked1242] <;> rfl

private def p1244 : Fin 15 → Option (Fin 3) := Function.update p1245 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1244 : checkCertificateUsing sixRows domain allow p1244 c1244 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1245 : checkCertificateUsing sixRows domain allow p1245 c1245 = true := by
  change (checkCertificateUsing sixRows domain allow p1131 c1131 && checkCertificateUsing sixRows domain allow p1243 c1243 && checkCertificateUsing sixRows domain allow p1244 c1244) = true
  simp only [checked1131, checked1243, checked1244] <;> rfl

private def p1246 : Fin 15 → Option (Fin 3) := Function.update p1247 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1246 : checkCertificateUsing sixRows domain allow p1246 c1246 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1247 : checkCertificateUsing sixRows domain allow p1247 c1247 = true := by
  change (checkCertificateUsing sixRows domain allow p1130 c1130 && checkCertificateUsing sixRows domain allow p1245 c1245 && checkCertificateUsing sixRows domain allow p1246 c1246) = true
  simp only [checked1130, checked1245, checked1246] <;> rfl

private def p1365 : Fin 15 → Option (Fin 3) := Function.update p1694 1 (some 1)
private def p1248 : Fin 15 → Option (Fin 3) := Function.update p1365 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1248 : checkCertificateUsing sixRows domain allow p1248 c1248 = true := by
  decide +kernel

private def p1363 : Fin 15 → Option (Fin 3) := Function.update p1365 3 (some 1)
private def p1249 : Fin 15 → Option (Fin 3) := Function.update p1363 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1249 : checkCertificateUsing sixRows domain allow p1249 c1249 = true := by
  decide +kernel

private def p1361 : Fin 15 → Option (Fin 3) := Function.update p1363 6 (some 1)
private def p1250 : Fin 15 → Option (Fin 3) := Function.update p1361 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1250 : checkCertificateUsing sixRows domain allow p1250 c1250 = true := by
  decide +kernel

private def p1251 : Fin 15 → Option (Fin 3) := Function.update p1361 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1251 : checkCertificateUsing sixRows domain allow p1251 c1251 = true := by
  decide +kernel

private def p1360 : Fin 15 → Option (Fin 3) := Function.update p1361 10 (some 2)
private def p1279 : Fin 15 → Option (Fin 3) := Function.update p1360 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1279 : checkCertificateUsing sixRows domain allow p1279 c1279 = true := by
  decide +kernel

private def p1319 : Fin 15 → Option (Fin 3) := Function.update p1360 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1319 : checkCertificateUsing sixRows domain allow p1319 c1319 = true := by
  decide +kernel

private def p1359 : Fin 15 → Option (Fin 3) := Function.update p1360 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1359 : checkCertificateUsing sixRows domain allow p1359 c1359 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1360 : checkCertificateUsing sixRows domain allow p1360 c1360 = true := by
  change (checkCertificateUsing sixRows domain allow p1279 c1279 && checkCertificateUsing sixRows domain allow p1319 c1319 && checkCertificateUsing sixRows domain allow p1359 c1359) = true
  simp only [checked1279, checked1319, checked1359] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1361 : checkCertificateUsing sixRows domain allow p1361 c1361 = true := by
  change (checkCertificateUsing sixRows domain allow p1250 c1250 && checkCertificateUsing sixRows domain allow p1251 c1251 && checkCertificateUsing sixRows domain allow p1360 c1360) = true
  simp only [checked1250, checked1251, checked1360] <;> rfl

private def p1362 : Fin 15 → Option (Fin 3) := Function.update p1363 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1362 : checkCertificateUsing sixRows domain allow p1362 c1362 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1363 : checkCertificateUsing sixRows domain allow p1363 c1363 = true := by
  change (checkCertificateUsing sixRows domain allow p1249 c1249 && checkCertificateUsing sixRows domain allow p1361 c1361 && checkCertificateUsing sixRows domain allow p1362 c1362) = true
  simp only [checked1249, checked1361, checked1362] <;> rfl

private def p1364 : Fin 15 → Option (Fin 3) := Function.update p1365 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1364 : checkCertificateUsing sixRows domain allow p1364 c1364 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1365 : checkCertificateUsing sixRows domain allow p1365 c1365 = true := by
  change (checkCertificateUsing sixRows domain allow p1248 c1248 && checkCertificateUsing sixRows domain allow p1363 c1363 && checkCertificateUsing sixRows domain allow p1364 c1364) = true
  simp only [checked1248, checked1363, checked1364] <;> rfl

private def p1693 : Fin 15 → Option (Fin 3) := Function.update p1694 1 (some 2)
private def p1690 : Fin 15 → Option (Fin 3) := Function.update p1693 10 (some 0)
private def p1411 : Fin 15 → Option (Fin 3) := Function.update p1690 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1411 : checkCertificateUsing sixRows domain allow p1411 c1411 = true := by
  decide +kernel

private def p1457 : Fin 15 → Option (Fin 3) := Function.update p1690 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1457 : checkCertificateUsing sixRows domain allow p1457 c1457 = true := by
  decide +kernel

private def p1689 : Fin 15 → Option (Fin 3) := Function.update p1690 2 (some 2)
private def p1686 : Fin 15 → Option (Fin 3) := Function.update p1689 11 (some 0)
private def p1683 : Fin 15 → Option (Fin 3) := Function.update p1686 12 (some 0)
private def p1530 : Fin 15 → Option (Fin 3) := Function.update p1683 3 (some 0)
private def p1527 : Fin 15 → Option (Fin 3) := Function.update p1530 6 (some 0)
private def p1488 : Fin 15 → Option (Fin 3) := Function.update p1527 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1488 : checkCertificateUsing sixRows domain allow p1488 c1488 = true := by
  decide +kernel

private def p1507 : Fin 15 → Option (Fin 3) := Function.update p1527 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1507 : checkCertificateUsing sixRows domain allow p1507 c1507 = true := by
  decide +kernel

private def p1526 : Fin 15 → Option (Fin 3) := Function.update p1527 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1526 : checkCertificateUsing sixRows domain allow p1526 c1526 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1527 : checkCertificateUsing sixRows domain allow p1527 c1527 = true := by
  change (checkCertificateUsing sixRows domain allow p1488 c1488 && checkCertificateUsing sixRows domain allow p1507 c1507 && checkCertificateUsing sixRows domain allow p1526 c1526) = true
  simp only [checked1488, checked1507, checked1526] <;> rfl

private def p1528 : Fin 15 → Option (Fin 3) := Function.update p1530 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1528 : checkCertificateUsing sixRows domain allow p1528 c1528 = true := by
  decide +kernel

private def p1529 : Fin 15 → Option (Fin 3) := Function.update p1530 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1529 : checkCertificateUsing sixRows domain allow p1529 c1529 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1530 : checkCertificateUsing sixRows domain allow p1530 c1530 = true := by
  change (checkCertificateUsing sixRows domain allow p1527 c1527 && checkCertificateUsing sixRows domain allow p1528 c1528 && checkCertificateUsing sixRows domain allow p1529 c1529) = true
  simp only [checked1527, checked1528, checked1529] <;> rfl

private def p1609 : Fin 15 → Option (Fin 3) := Function.update p1683 3 (some 1)
private def p1531 : Fin 15 → Option (Fin 3) := Function.update p1609 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1531 : checkCertificateUsing sixRows domain allow p1531 c1531 = true := by
  decide +kernel

private def p1607 : Fin 15 → Option (Fin 3) := Function.update p1609 6 (some 1)
private def p1550 : Fin 15 → Option (Fin 3) := Function.update p1607 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1550 : checkCertificateUsing sixRows domain allow p1550 c1550 = true := by
  decide +kernel

private def p1587 : Fin 15 → Option (Fin 3) := Function.update p1607 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1587 : checkCertificateUsing sixRows domain allow p1587 c1587 = true := by
  decide +kernel

private def p1606 : Fin 15 → Option (Fin 3) := Function.update p1607 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1606 : checkCertificateUsing sixRows domain allow p1606 c1606 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1607 : checkCertificateUsing sixRows domain allow p1607 c1607 = true := by
  change (checkCertificateUsing sixRows domain allow p1550 c1550 && checkCertificateUsing sixRows domain allow p1587 c1587 && checkCertificateUsing sixRows domain allow p1606 c1606) = true
  simp only [checked1550, checked1587, checked1606] <;> rfl

private def p1608 : Fin 15 → Option (Fin 3) := Function.update p1609 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1608 : checkCertificateUsing sixRows domain allow p1608 c1608 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1609 : checkCertificateUsing sixRows domain allow p1609 c1609 = true := by
  change (checkCertificateUsing sixRows domain allow p1531 c1531 && checkCertificateUsing sixRows domain allow p1607 c1607 && checkCertificateUsing sixRows domain allow p1608 c1608) = true
  simp only [checked1531, checked1607, checked1608] <;> rfl

private def p1682 : Fin 15 → Option (Fin 3) := Function.update p1683 3 (some 2)
private def p1610 : Fin 15 → Option (Fin 3) := Function.update p1682 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1610 : checkCertificateUsing sixRows domain allow p1610 c1610 = true := by
  decide +kernel

private def p1611 : Fin 15 → Option (Fin 3) := Function.update p1682 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1611 : checkCertificateUsing sixRows domain allow p1611 c1611 = true := by
  decide +kernel

private def p1681 : Fin 15 → Option (Fin 3) := Function.update p1682 6 (some 2)
private def p1630 : Fin 15 → Option (Fin 3) := Function.update p1681 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1630 : checkCertificateUsing sixRows domain allow p1630 c1630 = true := by
  decide +kernel

private def p1649 : Fin 15 → Option (Fin 3) := Function.update p1681 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1649 : checkCertificateUsing sixRows domain allow p1649 c1649 = true := by
  decide +kernel

private def p1680 : Fin 15 → Option (Fin 3) := Function.update p1681 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1680 : checkCertificateUsing sixRows domain allow p1680 c1680 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1681 : checkCertificateUsing sixRows domain allow p1681 c1681 = true := by
  change (checkCertificateUsing sixRows domain allow p1630 c1630 && checkCertificateUsing sixRows domain allow p1649 c1649 && checkCertificateUsing sixRows domain allow p1680 c1680) = true
  simp only [checked1630, checked1649, checked1680] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1682 : checkCertificateUsing sixRows domain allow p1682 c1682 = true := by
  change (checkCertificateUsing sixRows domain allow p1610 c1610 && checkCertificateUsing sixRows domain allow p1611 c1611 && checkCertificateUsing sixRows domain allow p1681 c1681) = true
  simp only [checked1610, checked1611, checked1681] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1683 : checkCertificateUsing sixRows domain allow p1683 c1683 = true := by
  change (checkCertificateUsing sixRows domain allow p1530 c1530 && checkCertificateUsing sixRows domain allow p1609 c1609 && checkCertificateUsing sixRows domain allow p1682 c1682) = true
  simp only [checked1530, checked1609, checked1682] <;> rfl

private def p1684 : Fin 15 → Option (Fin 3) := Function.update p1686 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1684 : checkCertificateUsing sixRows domain allow p1684 c1684 = true := by
  decide +kernel

private def p1685 : Fin 15 → Option (Fin 3) := Function.update p1686 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1685 : checkCertificateUsing sixRows domain allow p1685 c1685 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1686 : checkCertificateUsing sixRows domain allow p1686 c1686 = true := by
  change (checkCertificateUsing sixRows domain allow p1683 c1683 && checkCertificateUsing sixRows domain allow p1684 c1684 && checkCertificateUsing sixRows domain allow p1685 c1685) = true
  simp only [checked1683, checked1684, checked1685] <;> rfl

private def p1687 : Fin 15 → Option (Fin 3) := Function.update p1689 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1687 : checkCertificateUsing sixRows domain allow p1687 c1687 = true := by
  decide +kernel

private def p1688 : Fin 15 → Option (Fin 3) := Function.update p1689 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1688 : checkCertificateUsing sixRows domain allow p1688 c1688 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1689 : checkCertificateUsing sixRows domain allow p1689 c1689 = true := by
  change (checkCertificateUsing sixRows domain allow p1686 c1686 && checkCertificateUsing sixRows domain allow p1687 c1687 && checkCertificateUsing sixRows domain allow p1688 c1688) = true
  simp only [checked1686, checked1687, checked1688] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1690 : checkCertificateUsing sixRows domain allow p1690 c1690 = true := by
  change (checkCertificateUsing sixRows domain allow p1411 c1411 && checkCertificateUsing sixRows domain allow p1457 c1457 && checkCertificateUsing sixRows domain allow p1689 c1689) = true
  simp only [checked1411, checked1457, checked1689] <;> rfl

private def p1691 : Fin 15 → Option (Fin 3) := Function.update p1693 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1691 : checkCertificateUsing sixRows domain allow p1691 c1691 = true := by
  decide +kernel

private def p1692 : Fin 15 → Option (Fin 3) := Function.update p1693 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1692 : checkCertificateUsing sixRows domain allow p1692 c1692 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1693 : checkCertificateUsing sixRows domain allow p1693 c1693 = true := by
  change (checkCertificateUsing sixRows domain allow p1690 c1690 && checkCertificateUsing sixRows domain allow p1691 c1691 && checkCertificateUsing sixRows domain allow p1692 c1692) = true
  simp only [checked1690, checked1691, checked1692] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1694 : checkCertificateUsing sixRows domain allow p1694 c1694 = true := by
  change (checkCertificateUsing sixRows domain allow p1247 c1247 && checkCertificateUsing sixRows domain allow p1365 c1365 && checkCertificateUsing sixRows domain allow p1693 c1693) = true
  simp only [checked1247, checked1365, checked1693] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1695 : checkCertificateUsing sixRows domain allow p1695 c1695 = true := by
  change (checkCertificateUsing sixRows domain allow p564 c564 && checkCertificateUsing sixRows domain allow p1129 c1129 && checkCertificateUsing sixRows domain allow p1694 c1694) = true
  simp only [checked564, checked1129, checked1694] <;> rfl

theorem SixClassify_checked :
    checkCertificate sixRows {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14} SixClassifyConstraints
      (fun _ => none) SixClassifyCertificate = true := by
  exact checked1695

end LinearQuartets
