module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,2,3,4,5,6,7,8,9,10,11,13,14}
@[expose] def SixHole12Constraints : Finset (Finset (Fin 15)) := triples ({0,1,2,3,4,5,6,7,8,9,10,11,13,14} : Finset (Fin 15))
private def allow (S : Finset (Fin 15)) : Bool := decide (S ⊆ domain ∧ S.card = 3)

private def c0 : Certificate 15 105 := .leaf 52
private def c1 : Certificate 15 105 := .bad {6,9,14}
private def c2 : Certificate 15 105 := .bad {6,9,14}
private def c3 : Certificate 15 105 := .split 14 c0 c1 c2
private def c4 : Certificate 15 105 := .bad {3,9,13}
private def c5 : Certificate 15 105 := .bad {3,9,13}
private def c6 : Certificate 15 105 := .split 13 c3 c4 c5
private def c7 : Certificate 15 105 := .bad {3,9,13}
private def c8 : Certificate 15 105 := .bad {6,9,14}
private def c9 : Certificate 15 105 := .leaf 67
private def c10 : Certificate 15 105 := .bad {6,9,14}
private def c11 : Certificate 15 105 := .split 14 c8 c9 c10
private def c12 : Certificate 15 105 := .bad {3,9,13}
private def c13 : Certificate 15 105 := .split 13 c7 c11 c12
private def c14 : Certificate 15 105 := .bad {3,9,13}
private def c15 : Certificate 15 105 := .bad {3,9,13}
private def c16 : Certificate 15 105 := .bad {6,9,14}
private def c17 : Certificate 15 105 := .bad {6,9,14}
private def c18 : Certificate 15 105 := .leaf 28
private def c19 : Certificate 15 105 := .split 14 c16 c17 c18
private def c20 : Certificate 15 105 := .split 13 c14 c15 c19
private def c21 : Certificate 15 105 := .split 9 c6 c13 c20
private def c22 : Certificate 15 105 := .bad {0,7,11}
private def c23 : Certificate 15 105 := .bad {0,7,11}
private def c24 : Certificate 15 105 := .split 11 c21 c22 c23
private def c25 : Certificate 15 105 := .bad {6,7,8}
private def c26 : Certificate 15 105 := .bad {6,7,8}
private def c27 : Certificate 15 105 := .split 8 c24 c25 c26
private def c28 : Certificate 15 105 := .bad {6,7,8}
private def c29 : Certificate 15 105 := .bad {6,7,9}
private def c30 : Certificate 15 105 := .bad {6,7,9}
private def c31 : Certificate 15 105 := .bad {0,7,11}
private def c32 : Certificate 15 105 := .bad {3,9,13}
private def c33 : Certificate 15 105 := .bad {3,9,13}
private def c34 : Certificate 15 105 := .bad {6,7,14}
private def c35 : Certificate 15 105 := .bad {6,7,14}
private def c36 : Certificate 15 105 := .leaf 78
private def c37 : Certificate 15 105 := .split 14 c34 c35 c36
private def c38 : Certificate 15 105 := .split 13 c32 c33 c37
private def c39 : Certificate 15 105 := .bad {0,7,11}
private def c40 : Certificate 15 105 := .split 11 c31 c38 c39
private def c41 : Certificate 15 105 := .split 9 c29 c30 c40
private def c42 : Certificate 15 105 := .bad {6,7,8}
private def c43 : Certificate 15 105 := .split 8 c28 c41 c42
private def c44 : Certificate 15 105 := .bad {6,7,8}
private def c45 : Certificate 15 105 := .bad {6,7,8}
private def c46 : Certificate 15 105 := .bad {6,7,9}
private def c47 : Certificate 15 105 := .bad {6,7,9}
private def c48 : Certificate 15 105 := .bad {0,7,11}
private def c49 : Certificate 15 105 := .bad {0,7,11}
private def c50 : Certificate 15 105 := .bad {3,9,13}
private def c51 : Certificate 15 105 := .bad {3,9,13}
private def c52 : Certificate 15 105 := .bad {6,7,14}
private def c53 : Certificate 15 105 := .bad {6,7,14}
private def c54 : Certificate 15 105 := .leaf 15
private def c55 : Certificate 15 105 := .split 14 c52 c53 c54
private def c56 : Certificate 15 105 := .split 13 c50 c51 c55
private def c57 : Certificate 15 105 := .split 11 c48 c49 c56
private def c58 : Certificate 15 105 := .split 9 c46 c47 c57
private def c59 : Certificate 15 105 := .split 8 c44 c45 c58
private def c60 : Certificate 15 105 := .split 7 c27 c43 c59
private def c61 : Certificate 15 105 := .bad {0,6,10}
private def c62 : Certificate 15 105 := .bad {0,6,10}
private def c63 : Certificate 15 105 := .split 10 c60 c61 c62
private def c64 : Certificate 15 105 := .bad {0,6,10}
private def c65 : Certificate 15 105 := .bad {6,7,8}
private def c66 : Certificate 15 105 := .bad {6,7,8}
private def c67 : Certificate 15 105 := .bad {6,7,9}
private def c68 : Certificate 15 105 := .bad {3,9,13}
private def c69 : Certificate 15 105 := .bad {6,7,14}
private def c70 : Certificate 15 105 := .leaf 63
private def c71 : Certificate 15 105 := .bad {6,7,14}
private def c72 : Certificate 15 105 := .split 14 c69 c70 c71
private def c73 : Certificate 15 105 := .bad {3,9,13}
private def c74 : Certificate 15 105 := .split 13 c68 c72 c73
private def c75 : Certificate 15 105 := .bad {0,7,11}
private def c76 : Certificate 15 105 := .bad {0,7,11}
private def c77 : Certificate 15 105 := .split 11 c74 c75 c76
private def c78 : Certificate 15 105 := .bad {6,7,9}
private def c79 : Certificate 15 105 := .split 9 c67 c77 c78
private def c80 : Certificate 15 105 := .split 8 c65 c66 c79
private def c81 : Certificate 15 105 := .bad {0,7,11}
private def c82 : Certificate 15 105 := .leaf 55
private def c83 : Certificate 15 105 := .bad {6,8,14}
private def c84 : Certificate 15 105 := .bad {6,8,14}
private def c85 : Certificate 15 105 := .split 14 c82 c83 c84
private def c86 : Certificate 15 105 := .bad {6,8,14}
private def c87 : Certificate 15 105 := .bad {6,8,14}
private def c88 : Certificate 15 105 := .leaf 82
private def c89 : Certificate 15 105 := .split 14 c86 c87 c88
private def c90 : Certificate 15 105 := .bad {6,8,14}
private def c91 : Certificate 15 105 := .leaf 31
private def c92 : Certificate 15 105 := .bad {6,8,14}
private def c93 : Certificate 15 105 := .split 14 c90 c91 c92
private def c94 : Certificate 15 105 := .split 8 c85 c89 c93
private def c95 : Certificate 15 105 := .bad {3,9,13}
private def c96 : Certificate 15 105 := .bad {3,9,13}
private def c97 : Certificate 15 105 := .split 13 c94 c95 c96
private def c98 : Certificate 15 105 := .bad {0,7,11}
private def c99 : Certificate 15 105 := .split 11 c81 c97 c98
private def c100 : Certificate 15 105 := .bad {6,7,9}
private def c101 : Certificate 15 105 := .bad {6,7,9}
private def c102 : Certificate 15 105 := .split 9 c99 c100 c101
private def c103 : Certificate 15 105 := .bad {6,7,8}
private def c104 : Certificate 15 105 := .bad {6,7,8}
private def c105 : Certificate 15 105 := .bad {6,7,9}
private def c106 : Certificate 15 105 := .bad {6,7,9}
private def c107 : Certificate 15 105 := .bad {0,7,11}
private def c108 : Certificate 15 105 := .bad {0,7,11}
private def c109 : Certificate 15 105 := .bad {3,9,13}
private def c110 : Certificate 15 105 := .bad {3,9,13}
private def c111 : Certificate 15 105 := .bad {6,7,14}
private def c112 : Certificate 15 105 := .leaf 17
private def c113 : Certificate 15 105 := .bad {6,7,14}
private def c114 : Certificate 15 105 := .split 14 c111 c112 c113
private def c115 : Certificate 15 105 := .split 13 c109 c110 c114
private def c116 : Certificate 15 105 := .split 11 c107 c108 c115
private def c117 : Certificate 15 105 := .split 9 c105 c106 c116
private def c118 : Certificate 15 105 := .split 8 c103 c104 c117
private def c119 : Certificate 15 105 := .split 7 c80 c102 c118
private def c120 : Certificate 15 105 := .bad {0,6,10}
private def c121 : Certificate 15 105 := .split 10 c64 c119 c120
private def c122 : Certificate 15 105 := .bad {0,6,10}
private def c123 : Certificate 15 105 := .bad {0,6,10}
private def c124 : Certificate 15 105 := .bad {6,7,8}
private def c125 : Certificate 15 105 := .bad {6,7,9}
private def c126 : Certificate 15 105 := .bad {3,9,13}
private def c127 : Certificate 15 105 := .bad {6,7,14}
private def c128 : Certificate 15 105 := .leaf 70
private def c129 : Certificate 15 105 := .bad {6,7,14}
private def c130 : Certificate 15 105 := .split 14 c127 c128 c129
private def c131 : Certificate 15 105 := .bad {3,9,13}
private def c132 : Certificate 15 105 := .split 13 c126 c130 c131
private def c133 : Certificate 15 105 := .bad {0,7,11}
private def c134 : Certificate 15 105 := .bad {0,7,11}
private def c135 : Certificate 15 105 := .split 11 c132 c133 c134
private def c136 : Certificate 15 105 := .bad {6,7,9}
private def c137 : Certificate 15 105 := .split 9 c125 c135 c136
private def c138 : Certificate 15 105 := .bad {6,7,8}
private def c139 : Certificate 15 105 := .split 8 c124 c137 c138
private def c140 : Certificate 15 105 := .bad {6,7,8}
private def c141 : Certificate 15 105 := .bad {6,7,9}
private def c142 : Certificate 15 105 := .bad {0,7,11}
private def c143 : Certificate 15 105 := .bad {3,9,13}
private def c144 : Certificate 15 105 := .bad {6,7,14}
private def c145 : Certificate 15 105 := .bad {6,7,14}
private def c146 : Certificate 15 105 := .leaf 85
private def c147 : Certificate 15 105 := .split 14 c144 c145 c146
private def c148 : Certificate 15 105 := .bad {3,9,13}
private def c149 : Certificate 15 105 := .split 13 c143 c147 c148
private def c150 : Certificate 15 105 := .bad {0,7,11}
private def c151 : Certificate 15 105 := .split 11 c142 c149 c150
private def c152 : Certificate 15 105 := .bad {6,7,9}
private def c153 : Certificate 15 105 := .split 9 c141 c151 c152
private def c154 : Certificate 15 105 := .bad {6,7,8}
private def c155 : Certificate 15 105 := .split 8 c140 c153 c154
private def c156 : Certificate 15 105 := .bad {0,7,11}
private def c157 : Certificate 15 105 := .bad {0,7,11}
private def c158 : Certificate 15 105 := .leaf 48
private def c159 : Certificate 15 105 := .bad {3,9,13}
private def c160 : Certificate 15 105 := .bad {3,9,13}
private def c161 : Certificate 15 105 := .split 13 c158 c159 c160
private def c162 : Certificate 15 105 := .bad {6,8,9}
private def c163 : Certificate 15 105 := .bad {6,8,9}
private def c164 : Certificate 15 105 := .split 9 c161 c162 c163
private def c165 : Certificate 15 105 := .bad {6,8,9}
private def c166 : Certificate 15 105 := .bad {3,9,13}
private def c167 : Certificate 15 105 := .leaf 34
private def c168 : Certificate 15 105 := .bad {3,9,13}
private def c169 : Certificate 15 105 := .split 13 c166 c167 c168
private def c170 : Certificate 15 105 := .bad {6,8,9}
private def c171 : Certificate 15 105 := .split 9 c165 c169 c170
private def c172 : Certificate 15 105 := .bad {6,8,9}
private def c173 : Certificate 15 105 := .bad {6,8,9}
private def c174 : Certificate 15 105 := .bad {3,9,13}
private def c175 : Certificate 15 105 := .bad {3,9,13}
private def c176 : Certificate 15 105 := .leaf 16
private def c177 : Certificate 15 105 := .split 13 c174 c175 c176
private def c178 : Certificate 15 105 := .split 9 c172 c173 c177
private def c179 : Certificate 15 105 := .split 8 c164 c171 c178
private def c180 : Certificate 15 105 := .bad {6,7,14}
private def c181 : Certificate 15 105 := .bad {6,7,14}
private def c182 : Certificate 15 105 := .split 14 c179 c180 c181
private def c183 : Certificate 15 105 := .split 11 c156 c157 c182
private def c184 : Certificate 15 105 := .split 7 c139 c155 c183
private def c185 : Certificate 15 105 := .split 10 c122 c123 c184
private def c186 : Certificate 15 105 := .split 6 c63 c121 c185
private def c187 : Certificate 15 105 := .bad {1,2,5}
private def c188 : Certificate 15 105 := .bad {1,2,5}
private def c189 : Certificate 15 105 := .split 5 c186 c187 c188
private def c190 : Certificate 15 105 := .bad {0,2,4}
private def c191 : Certificate 15 105 := .bad {0,2,4}
private def c192 : Certificate 15 105 := .split 4 c189 c190 c191
private def c193 : Certificate 15 105 := .bad {0,2,4}
private def c194 : Certificate 15 105 := .bad {1,2,5}
private def c195 : Certificate 15 105 := .bad {0,2,7}
private def c196 : Certificate 15 105 := .bad {0,2,7}
private def c197 : Certificate 15 105 := .bad {1,2,8}
private def c198 : Certificate 15 105 := .bad {1,2,8}
private def c199 : Certificate 15 105 := .bad {3,4,9}
private def c200 : Certificate 15 105 := .bad {3,4,9}
private def c201 : Certificate 15 105 := .bad {0,2,11}
private def c202 : Certificate 15 105 := .bad {0,2,11}
private def c203 : Certificate 15 105 := .bad {3,4,13}
private def c204 : Certificate 15 105 := .bad {3,4,13}
private def c205 : Certificate 15 105 := .bad {6,7,14}
private def c206 : Certificate 15 105 := .bad {6,7,14}
private def c207 : Certificate 15 105 := .leaf 90
private def c208 : Certificate 15 105 := .split 14 c205 c206 c207
private def c209 : Certificate 15 105 := .bad {0,6,10}
private def c210 : Certificate 15 105 := .bad {0,6,10}
private def c211 : Certificate 15 105 := .split 10 c208 c209 c210
private def c212 : Certificate 15 105 := .bad {0,6,10}
private def c213 : Certificate 15 105 := .bad {6,7,14}
private def c214 : Certificate 15 105 := .leaf 92
private def c215 : Certificate 15 105 := .bad {6,7,14}
private def c216 : Certificate 15 105 := .split 14 c213 c214 c215
private def c217 : Certificate 15 105 := .bad {0,6,10}
private def c218 : Certificate 15 105 := .split 10 c212 c216 c217
private def c219 : Certificate 15 105 := .bad {0,6,10}
private def c220 : Certificate 15 105 := .bad {0,6,10}
private def c221 : Certificate 15 105 := .leaf 91
private def c222 : Certificate 15 105 := .bad {6,7,14}
private def c223 : Certificate 15 105 := .bad {6,7,14}
private def c224 : Certificate 15 105 := .split 14 c221 c222 c223
private def c225 : Certificate 15 105 := .split 10 c219 c220 c224
private def c226 : Certificate 15 105 := .split 6 c211 c218 c225
private def c227 : Certificate 15 105 := .split 13 c203 c204 c226
private def c228 : Certificate 15 105 := .split 11 c201 c202 c227
private def c229 : Certificate 15 105 := .split 9 c199 c200 c228
private def c230 : Certificate 15 105 := .split 8 c197 c198 c229
private def c231 : Certificate 15 105 := .split 7 c195 c196 c230
private def c232 : Certificate 15 105 := .bad {1,2,5}
private def c233 : Certificate 15 105 := .split 5 c194 c231 c232
private def c234 : Certificate 15 105 := .bad {0,2,4}
private def c235 : Certificate 15 105 := .split 4 c193 c233 c234
private def c236 : Certificate 15 105 := .bad {0,2,4}
private def c237 : Certificate 15 105 := .bad {0,2,4}
private def c238 : Certificate 15 105 := .bad {1,2,5}
private def c239 : Certificate 15 105 := .bad {1,2,5}
private def c240 : Certificate 15 105 := .bad {0,2,7}
private def c241 : Certificate 15 105 := .bad {0,2,7}
private def c242 : Certificate 15 105 := .bad {1,2,8}
private def c243 : Certificate 15 105 := .bad {1,2,8}
private def c244 : Certificate 15 105 := .bad {3,4,9}
private def c245 : Certificate 15 105 := .bad {3,4,9}
private def c246 : Certificate 15 105 := .bad {0,2,11}
private def c247 : Certificate 15 105 := .bad {0,2,11}
private def c248 : Certificate 15 105 := .bad {3,4,13}
private def c249 : Certificate 15 105 := .bad {3,4,13}
private def c250 : Certificate 15 105 := .bad {6,7,14}
private def c251 : Certificate 15 105 := .bad {6,7,14}
private def c252 : Certificate 15 105 := .leaf 0
private def c253 : Certificate 15 105 := .split 14 c250 c251 c252
private def c254 : Certificate 15 105 := .bad {0,6,10}
private def c255 : Certificate 15 105 := .bad {0,6,10}
private def c256 : Certificate 15 105 := .split 10 c253 c254 c255
private def c257 : Certificate 15 105 := .bad {0,6,10}
private def c258 : Certificate 15 105 := .bad {6,7,14}
private def c259 : Certificate 15 105 := .leaf 2
private def c260 : Certificate 15 105 := .bad {6,7,14}
private def c261 : Certificate 15 105 := .split 14 c258 c259 c260
private def c262 : Certificate 15 105 := .bad {0,6,10}
private def c263 : Certificate 15 105 := .split 10 c257 c261 c262
private def c264 : Certificate 15 105 := .bad {0,6,10}
private def c265 : Certificate 15 105 := .bad {0,6,10}
private def c266 : Certificate 15 105 := .leaf 1
private def c267 : Certificate 15 105 := .bad {6,7,14}
private def c268 : Certificate 15 105 := .bad {6,7,14}
private def c269 : Certificate 15 105 := .split 14 c266 c267 c268
private def c270 : Certificate 15 105 := .split 10 c264 c265 c269
private def c271 : Certificate 15 105 := .split 6 c256 c263 c270
private def c272 : Certificate 15 105 := .split 13 c248 c249 c271
private def c273 : Certificate 15 105 := .split 11 c246 c247 c272
private def c274 : Certificate 15 105 := .split 9 c244 c245 c273
private def c275 : Certificate 15 105 := .split 8 c242 c243 c274
private def c276 : Certificate 15 105 := .split 7 c240 c241 c275
private def c277 : Certificate 15 105 := .split 5 c238 c239 c276
private def c278 : Certificate 15 105 := .split 4 c236 c237 c277
private def c279 : Certificate 15 105 := .split 2 c192 c235 c278
private def c280 : Certificate 15 105 := .bad {0,1,3}
private def c281 : Certificate 15 105 := .bad {0,1,3}
private def c282 : Certificate 15 105 := .split 3 c279 c280 c281
private def c283 : Certificate 15 105 := .bad {0,1,3}
private def c284 : Certificate 15 105 := .bad {0,1,6}
private def c285 : Certificate 15 105 := .bad {0,1,6}
private def c286 : Certificate 15 105 := .bad {0,1,10}
private def c287 : Certificate 15 105 := .bad {0,1,10}
private def c288 : Certificate 15 105 := .bad {1,2,5}
private def c289 : Certificate 15 105 := .bad {1,2,5}
private def c290 : Certificate 15 105 := .bad {1,2,8}
private def c291 : Certificate 15 105 := .bad {3,4,9}
private def c292 : Certificate 15 105 := .bad {3,4,13}
private def c293 : Certificate 15 105 := .bad {6,7,14}
private def c294 : Certificate 15 105 := .leaf 69
private def c295 : Certificate 15 105 := .bad {6,7,14}
private def c296 : Certificate 15 105 := .split 14 c293 c294 c295
private def c297 : Certificate 15 105 := .bad {0,7,11}
private def c298 : Certificate 15 105 := .bad {0,7,11}
private def c299 : Certificate 15 105 := .split 11 c296 c297 c298
private def c300 : Certificate 15 105 := .bad {0,7,11}
private def c301 : Certificate 15 105 := .bad {6,7,14}
private def c302 : Certificate 15 105 := .bad {6,7,14}
private def c303 : Certificate 15 105 := .leaf 84
private def c304 : Certificate 15 105 := .split 14 c301 c302 c303
private def c305 : Certificate 15 105 := .bad {0,7,11}
private def c306 : Certificate 15 105 := .split 11 c300 c304 c305
private def c307 : Certificate 15 105 := .bad {0,7,11}
private def c308 : Certificate 15 105 := .bad {0,7,11}
private def c309 : Certificate 15 105 := .leaf 33
private def c310 : Certificate 15 105 := .bad {6,7,14}
private def c311 : Certificate 15 105 := .bad {6,7,14}
private def c312 : Certificate 15 105 := .split 14 c309 c310 c311
private def c313 : Certificate 15 105 := .split 11 c307 c308 c312
private def c314 : Certificate 15 105 := .split 7 c299 c306 c313
private def c315 : Certificate 15 105 := .bad {3,4,13}
private def c316 : Certificate 15 105 := .split 13 c292 c314 c315
private def c317 : Certificate 15 105 := .bad {3,4,9}
private def c318 : Certificate 15 105 := .split 9 c291 c316 c317
private def c319 : Certificate 15 105 := .bad {1,2,8}
private def c320 : Certificate 15 105 := .split 8 c290 c318 c319
private def c321 : Certificate 15 105 := .split 5 c288 c289 c320
private def c322 : Certificate 15 105 := .bad {0,2,4}
private def c323 : Certificate 15 105 := .bad {0,2,4}
private def c324 : Certificate 15 105 := .split 4 c321 c322 c323
private def c325 : Certificate 15 105 := .bad {0,2,4}
private def c326 : Certificate 15 105 := .bad {0,2,7}
private def c327 : Certificate 15 105 := .bad {0,2,7}
private def c328 : Certificate 15 105 := .bad {0,2,11}
private def c329 : Certificate 15 105 := .bad {0,2,11}
private def c330 : Certificate 15 105 := .leaf 57
private def c331 : Certificate 15 105 := .bad {3,5,13}
private def c332 : Certificate 15 105 := .bad {3,5,13}
private def c333 : Certificate 15 105 := .split 13 c330 c331 c332
private def c334 : Certificate 15 105 := .bad {3,5,13}
private def c335 : Certificate 15 105 := .bad {3,5,13}
private def c336 : Certificate 15 105 := .leaf 96
private def c337 : Certificate 15 105 := .split 13 c334 c335 c336
private def c338 : Certificate 15 105 := .bad {3,5,13}
private def c339 : Certificate 15 105 := .leaf 36
private def c340 : Certificate 15 105 := .bad {3,5,13}
private def c341 : Certificate 15 105 := .split 13 c338 c339 c340
private def c342 : Certificate 15 105 := .split 5 c333 c337 c341
private def c343 : Certificate 15 105 := .bad {6,7,14}
private def c344 : Certificate 15 105 := .bad {6,7,14}
private def c345 : Certificate 15 105 := .split 14 c342 c343 c344
private def c346 : Certificate 15 105 := .split 11 c328 c329 c345
private def c347 : Certificate 15 105 := .bad {3,4,9}
private def c348 : Certificate 15 105 := .bad {3,4,9}
private def c349 : Certificate 15 105 := .split 9 c346 c347 c348
private def c350 : Certificate 15 105 := .bad {1,2,8}
private def c351 : Certificate 15 105 := .bad {1,2,8}
private def c352 : Certificate 15 105 := .split 8 c349 c350 c351
private def c353 : Certificate 15 105 := .split 7 c326 c327 c352
private def c354 : Certificate 15 105 := .bad {0,2,4}
private def c355 : Certificate 15 105 := .split 4 c325 c353 c354
private def c356 : Certificate 15 105 := .bad {0,2,4}
private def c357 : Certificate 15 105 := .bad {0,2,4}
private def c358 : Certificate 15 105 := .bad {1,2,5}
private def c359 : Certificate 15 105 := .bad {1,2,5}
private def c360 : Certificate 15 105 := .bad {0,2,7}
private def c361 : Certificate 15 105 := .bad {0,2,7}
private def c362 : Certificate 15 105 := .bad {1,2,8}
private def c363 : Certificate 15 105 := .bad {1,2,8}
private def c364 : Certificate 15 105 := .bad {3,4,9}
private def c365 : Certificate 15 105 := .bad {3,4,9}
private def c366 : Certificate 15 105 := .bad {0,2,11}
private def c367 : Certificate 15 105 := .bad {0,2,11}
private def c368 : Certificate 15 105 := .bad {3,4,13}
private def c369 : Certificate 15 105 := .leaf 5
private def c370 : Certificate 15 105 := .bad {6,7,14}
private def c371 : Certificate 15 105 := .bad {6,7,14}
private def c372 : Certificate 15 105 := .split 14 c369 c370 c371
private def c373 : Certificate 15 105 := .bad {3,4,13}
private def c374 : Certificate 15 105 := .split 13 c368 c372 c373
private def c375 : Certificate 15 105 := .split 11 c366 c367 c374
private def c376 : Certificate 15 105 := .split 9 c364 c365 c375
private def c377 : Certificate 15 105 := .split 8 c362 c363 c376
private def c378 : Certificate 15 105 := .split 7 c360 c361 c377
private def c379 : Certificate 15 105 := .split 5 c358 c359 c378
private def c380 : Certificate 15 105 := .split 4 c356 c357 c379
private def c381 : Certificate 15 105 := .split 2 c324 c355 c380
private def c382 : Certificate 15 105 := .split 10 c286 c287 c381
private def c383 : Certificate 15 105 := .split 6 c284 c285 c382
private def c384 : Certificate 15 105 := .bad {0,1,3}
private def c385 : Certificate 15 105 := .split 3 c283 c383 c384
private def c386 : Certificate 15 105 := .bad {0,1,3}
private def c387 : Certificate 15 105 := .bad {0,1,3}
private def c388 : Certificate 15 105 := .bad {0,1,6}
private def c389 : Certificate 15 105 := .bad {0,1,6}
private def c390 : Certificate 15 105 := .bad {0,1,10}
private def c391 : Certificate 15 105 := .bad {0,1,10}
private def c392 : Certificate 15 105 := .bad {1,2,5}
private def c393 : Certificate 15 105 := .bad {1,2,8}
private def c394 : Certificate 15 105 := .bad {3,4,9}
private def c395 : Certificate 15 105 := .bad {3,4,13}
private def c396 : Certificate 15 105 := .bad {6,7,14}
private def c397 : Certificate 15 105 := .leaf 71
private def c398 : Certificate 15 105 := .bad {6,7,14}
private def c399 : Certificate 15 105 := .split 14 c396 c397 c398
private def c400 : Certificate 15 105 := .bad {0,7,11}
private def c401 : Certificate 15 105 := .bad {0,7,11}
private def c402 : Certificate 15 105 := .split 11 c399 c400 c401
private def c403 : Certificate 15 105 := .bad {0,7,11}
private def c404 : Certificate 15 105 := .bad {6,7,14}
private def c405 : Certificate 15 105 := .bad {6,7,14}
private def c406 : Certificate 15 105 := .leaf 86
private def c407 : Certificate 15 105 := .split 14 c404 c405 c406
private def c408 : Certificate 15 105 := .bad {0,7,11}
private def c409 : Certificate 15 105 := .split 11 c403 c407 c408
private def c410 : Certificate 15 105 := .bad {0,7,11}
private def c411 : Certificate 15 105 := .bad {0,7,11}
private def c412 : Certificate 15 105 := .leaf 35
private def c413 : Certificate 15 105 := .bad {6,7,14}
private def c414 : Certificate 15 105 := .bad {6,7,14}
private def c415 : Certificate 15 105 := .split 14 c412 c413 c414
private def c416 : Certificate 15 105 := .split 11 c410 c411 c415
private def c417 : Certificate 15 105 := .split 7 c402 c409 c416
private def c418 : Certificate 15 105 := .bad {3,4,13}
private def c419 : Certificate 15 105 := .split 13 c395 c417 c418
private def c420 : Certificate 15 105 := .bad {3,4,9}
private def c421 : Certificate 15 105 := .split 9 c394 c419 c420
private def c422 : Certificate 15 105 := .bad {1,2,8}
private def c423 : Certificate 15 105 := .split 8 c393 c421 c422
private def c424 : Certificate 15 105 := .bad {1,2,5}
private def c425 : Certificate 15 105 := .split 5 c392 c423 c424
private def c426 : Certificate 15 105 := .bad {0,2,4}
private def c427 : Certificate 15 105 := .bad {0,2,4}
private def c428 : Certificate 15 105 := .split 4 c425 c426 c427
private def c429 : Certificate 15 105 := .bad {0,2,4}
private def c430 : Certificate 15 105 := .bad {1,2,5}
private def c431 : Certificate 15 105 := .bad {0,2,7}
private def c432 : Certificate 15 105 := .bad {0,2,7}
private def c433 : Certificate 15 105 := .bad {1,2,8}
private def c434 : Certificate 15 105 := .bad {3,4,9}
private def c435 : Certificate 15 105 := .bad {0,2,11}
private def c436 : Certificate 15 105 := .bad {0,2,11}
private def c437 : Certificate 15 105 := .bad {3,4,13}
private def c438 : Certificate 15 105 := .bad {3,4,13}
private def c439 : Certificate 15 105 := .leaf 95
private def c440 : Certificate 15 105 := .bad {6,7,14}
private def c441 : Certificate 15 105 := .bad {6,7,14}
private def c442 : Certificate 15 105 := .split 14 c439 c440 c441
private def c443 : Certificate 15 105 := .split 13 c437 c438 c442
private def c444 : Certificate 15 105 := .split 11 c435 c436 c443
private def c445 : Certificate 15 105 := .bad {3,4,9}
private def c446 : Certificate 15 105 := .split 9 c434 c444 c445
private def c447 : Certificate 15 105 := .bad {1,2,8}
private def c448 : Certificate 15 105 := .split 8 c433 c446 c447
private def c449 : Certificate 15 105 := .split 7 c431 c432 c448
private def c450 : Certificate 15 105 := .bad {1,2,5}
private def c451 : Certificate 15 105 := .split 5 c430 c449 c450
private def c452 : Certificate 15 105 := .bad {0,2,4}
private def c453 : Certificate 15 105 := .split 4 c429 c451 c452
private def c454 : Certificate 15 105 := .bad {0,2,4}
private def c455 : Certificate 15 105 := .bad {0,2,4}
private def c456 : Certificate 15 105 := .bad {0,2,7}
private def c457 : Certificate 15 105 := .bad {0,2,7}
private def c458 : Certificate 15 105 := .bad {0,2,11}
private def c459 : Certificate 15 105 := .bad {0,2,11}
private def c460 : Certificate 15 105 := .leaf 45
private def c461 : Certificate 15 105 := .bad {3,5,9}
private def c462 : Certificate 15 105 := .bad {3,5,9}
private def c463 : Certificate 15 105 := .split 9 c460 c461 c462
private def c464 : Certificate 15 105 := .bad {1,5,8}
private def c465 : Certificate 15 105 := .bad {1,5,8}
private def c466 : Certificate 15 105 := .split 8 c463 c464 c465
private def c467 : Certificate 15 105 := .bad {1,5,8}
private def c468 : Certificate 15 105 := .bad {3,5,9}
private def c469 : Certificate 15 105 := .leaf 24
private def c470 : Certificate 15 105 := .bad {3,5,9}
private def c471 : Certificate 15 105 := .split 9 c468 c469 c470
private def c472 : Certificate 15 105 := .bad {1,5,8}
private def c473 : Certificate 15 105 := .split 8 c467 c471 c472
private def c474 : Certificate 15 105 := .bad {1,5,8}
private def c475 : Certificate 15 105 := .bad {1,5,8}
private def c476 : Certificate 15 105 := .bad {3,5,9}
private def c477 : Certificate 15 105 := .bad {3,5,9}
private def c478 : Certificate 15 105 := .leaf 6
private def c479 : Certificate 15 105 := .split 9 c476 c477 c478
private def c480 : Certificate 15 105 := .split 8 c474 c475 c479
private def c481 : Certificate 15 105 := .split 5 c466 c473 c480
private def c482 : Certificate 15 105 := .bad {6,7,14}
private def c483 : Certificate 15 105 := .bad {6,7,14}
private def c484 : Certificate 15 105 := .split 14 c481 c482 c483
private def c485 : Certificate 15 105 := .bad {3,4,13}
private def c486 : Certificate 15 105 := .bad {3,4,13}
private def c487 : Certificate 15 105 := .split 13 c484 c485 c486
private def c488 : Certificate 15 105 := .split 11 c458 c459 c487
private def c489 : Certificate 15 105 := .split 7 c456 c457 c488
private def c490 : Certificate 15 105 := .split 4 c454 c455 c489
private def c491 : Certificate 15 105 := .split 2 c428 c453 c490
private def c492 : Certificate 15 105 := .split 10 c390 c391 c491
private def c493 : Certificate 15 105 := .split 6 c388 c389 c492
private def c494 : Certificate 15 105 := .split 3 c386 c387 c493
private def c495 : Certificate 15 105 := .split 1 c282 c385 c494
private def c496 : Certificate 15 105 := .bad {0,1,3}
private def c497 : Certificate 15 105 := .bad {0,1,3}
private def c498 : Certificate 15 105 := .bad {0,1,6}
private def c499 : Certificate 15 105 := .bad {0,1,10}
private def c500 : Certificate 15 105 := .bad {0,2,4}
private def c501 : Certificate 15 105 := .bad {0,2,4}
private def c502 : Certificate 15 105 := .bad {0,2,7}
private def c503 : Certificate 15 105 := .bad {0,2,11}
private def c504 : Certificate 15 105 := .leaf 54
private def c505 : Certificate 15 105 := .bad {6,8,14}
private def c506 : Certificate 15 105 := .bad {6,8,14}
private def c507 : Certificate 15 105 := .split 14 c504 c505 c506
private def c508 : Certificate 15 105 := .bad {6,8,14}
private def c509 : Certificate 15 105 := .bad {6,8,14}
private def c510 : Certificate 15 105 := .leaf 81
private def c511 : Certificate 15 105 := .split 14 c508 c509 c510
private def c512 : Certificate 15 105 := .bad {6,8,14}
private def c513 : Certificate 15 105 := .leaf 30
private def c514 : Certificate 15 105 := .bad {6,8,14}
private def c515 : Certificate 15 105 := .split 14 c512 c513 c514
private def c516 : Certificate 15 105 := .split 8 c507 c511 c515
private def c517 : Certificate 15 105 := .bad {3,4,13}
private def c518 : Certificate 15 105 := .bad {3,4,13}
private def c519 : Certificate 15 105 := .split 13 c516 c517 c518
private def c520 : Certificate 15 105 := .bad {0,2,11}
private def c521 : Certificate 15 105 := .split 11 c503 c519 c520
private def c522 : Certificate 15 105 := .bad {3,5,9}
private def c523 : Certificate 15 105 := .bad {3,5,9}
private def c524 : Certificate 15 105 := .split 9 c521 c522 c523
private def c525 : Certificate 15 105 := .bad {0,2,7}
private def c526 : Certificate 15 105 := .split 7 c502 c524 c525
private def c527 : Certificate 15 105 := .bad {1,2,5}
private def c528 : Certificate 15 105 := .bad {1,2,5}
private def c529 : Certificate 15 105 := .split 5 c526 c527 c528
private def c530 : Certificate 15 105 := .split 4 c500 c501 c529
private def c531 : Certificate 15 105 := .bad {1,2,5}
private def c532 : Certificate 15 105 := .bad {1,2,8}
private def c533 : Certificate 15 105 := .bad {1,2,8}
private def c534 : Certificate 15 105 := .bad {3,5,9}
private def c535 : Certificate 15 105 := .bad {6,7,14}
private def c536 : Certificate 15 105 := .bad {3,4,13}
private def c537 : Certificate 15 105 := .leaf 72
private def c538 : Certificate 15 105 := .bad {3,4,13}
private def c539 : Certificate 15 105 := .split 13 c536 c537 c538
private def c540 : Certificate 15 105 := .bad {0,4,11}
private def c541 : Certificate 15 105 := .bad {0,4,11}
private def c542 : Certificate 15 105 := .split 11 c539 c540 c541
private def c543 : Certificate 15 105 := .bad {0,4,11}
private def c544 : Certificate 15 105 := .bad {0,4,11}
private def c545 : Certificate 15 105 := .bad {3,4,13}
private def c546 : Certificate 15 105 := .bad {3,4,13}
private def c547 : Certificate 15 105 := .leaf 99
private def c548 : Certificate 15 105 := .split 13 c545 c546 c547
private def c549 : Certificate 15 105 := .split 11 c543 c544 c548
private def c550 : Certificate 15 105 := .bad {0,4,11}
private def c551 : Certificate 15 105 := .leaf 39
private def c552 : Certificate 15 105 := .bad {3,4,13}
private def c553 : Certificate 15 105 := .bad {3,4,13}
private def c554 : Certificate 15 105 := .split 13 c551 c552 c553
private def c555 : Certificate 15 105 := .bad {0,4,11}
private def c556 : Certificate 15 105 := .split 11 c550 c554 c555
private def c557 : Certificate 15 105 := .split 4 c542 c549 c556
private def c558 : Certificate 15 105 := .bad {6,7,14}
private def c559 : Certificate 15 105 := .split 14 c535 c557 c558
private def c560 : Certificate 15 105 := .bad {3,5,9}
private def c561 : Certificate 15 105 := .split 9 c534 c559 c560
private def c562 : Certificate 15 105 := .split 8 c532 c533 c561
private def c563 : Certificate 15 105 := .bad {0,2,7}
private def c564 : Certificate 15 105 := .bad {0,2,7}
private def c565 : Certificate 15 105 := .split 7 c562 c563 c564
private def c566 : Certificate 15 105 := .bad {1,2,5}
private def c567 : Certificate 15 105 := .split 5 c531 c565 c566
private def c568 : Certificate 15 105 := .bad {0,2,4}
private def c569 : Certificate 15 105 := .bad {0,2,4}
private def c570 : Certificate 15 105 := .bad {1,2,5}
private def c571 : Certificate 15 105 := .bad {1,2,5}
private def c572 : Certificate 15 105 := .bad {0,2,7}
private def c573 : Certificate 15 105 := .bad {0,2,7}
private def c574 : Certificate 15 105 := .bad {1,2,8}
private def c575 : Certificate 15 105 := .bad {1,2,8}
private def c576 : Certificate 15 105 := .bad {3,5,9}
private def c577 : Certificate 15 105 := .bad {3,5,9}
private def c578 : Certificate 15 105 := .bad {0,2,11}
private def c579 : Certificate 15 105 := .bad {6,7,14}
private def c580 : Certificate 15 105 := .leaf 4
private def c581 : Certificate 15 105 := .bad {6,7,14}
private def c582 : Certificate 15 105 := .split 14 c579 c580 c581
private def c583 : Certificate 15 105 := .bad {3,4,13}
private def c584 : Certificate 15 105 := .bad {3,4,13}
private def c585 : Certificate 15 105 := .split 13 c582 c583 c584
private def c586 : Certificate 15 105 := .bad {0,2,11}
private def c587 : Certificate 15 105 := .split 11 c578 c585 c586
private def c588 : Certificate 15 105 := .split 9 c576 c577 c587
private def c589 : Certificate 15 105 := .split 8 c574 c575 c588
private def c590 : Certificate 15 105 := .split 7 c572 c573 c589
private def c591 : Certificate 15 105 := .split 5 c570 c571 c590
private def c592 : Certificate 15 105 := .split 4 c568 c569 c591
private def c593 : Certificate 15 105 := .split 2 c530 c567 c592
private def c594 : Certificate 15 105 := .bad {0,1,10}
private def c595 : Certificate 15 105 := .split 10 c499 c593 c594
private def c596 : Certificate 15 105 := .bad {0,1,6}
private def c597 : Certificate 15 105 := .split 6 c498 c595 c596
private def c598 : Certificate 15 105 := .split 3 c496 c497 c597
private def c599 : Certificate 15 105 := .bad {0,2,4}
private def c600 : Certificate 15 105 := .bad {0,2,4}
private def c601 : Certificate 15 105 := .bad {1,2,5}
private def c602 : Certificate 15 105 := .bad {1,2,5}
private def c603 : Certificate 15 105 := .bad {0,2,7}
private def c604 : Certificate 15 105 := .bad {1,2,8}
private def c605 : Certificate 15 105 := .bad {4,5,9}
private def c606 : Certificate 15 105 := .bad {4,5,9}
private def c607 : Certificate 15 105 := .bad {0,2,11}
private def c608 : Certificate 15 105 := .bad {6,7,14}
private def c609 : Certificate 15 105 := .bad {6,7,14}
private def c610 : Certificate 15 105 := .bad {3,4,13}
private def c611 : Certificate 15 105 := .bad {3,4,13}
private def c612 : Certificate 15 105 := .leaf 75
private def c613 : Certificate 15 105 := .split 13 c610 c611 c612
private def c614 : Certificate 15 105 := .bad {0,3,10}
private def c615 : Certificate 15 105 := .bad {0,3,10}
private def c616 : Certificate 15 105 := .split 10 c613 c614 c615
private def c617 : Certificate 15 105 := .bad {0,3,10}
private def c618 : Certificate 15 105 := .bad {0,3,10}
private def c619 : Certificate 15 105 := .bad {3,4,13}
private def c620 : Certificate 15 105 := .leaf 77
private def c621 : Certificate 15 105 := .bad {3,4,13}
private def c622 : Certificate 15 105 := .split 13 c619 c620 c621
private def c623 : Certificate 15 105 := .split 10 c617 c618 c622
private def c624 : Certificate 15 105 := .bad {0,3,10}
private def c625 : Certificate 15 105 := .leaf 76
private def c626 : Certificate 15 105 := .bad {3,4,13}
private def c627 : Certificate 15 105 := .bad {3,4,13}
private def c628 : Certificate 15 105 := .split 13 c625 c626 c627
private def c629 : Certificate 15 105 := .bad {0,3,10}
private def c630 : Certificate 15 105 := .split 10 c624 c628 c629
private def c631 : Certificate 15 105 := .split 3 c616 c623 c630
private def c632 : Certificate 15 105 := .split 14 c608 c609 c631
private def c633 : Certificate 15 105 := .bad {0,2,11}
private def c634 : Certificate 15 105 := .split 11 c607 c632 c633
private def c635 : Certificate 15 105 := .split 9 c605 c606 c634
private def c636 : Certificate 15 105 := .bad {1,2,8}
private def c637 : Certificate 15 105 := .split 8 c604 c635 c636
private def c638 : Certificate 15 105 := .bad {0,2,7}
private def c639 : Certificate 15 105 := .split 7 c603 c637 c638
private def c640 : Certificate 15 105 := .split 5 c601 c602 c639
private def c641 : Certificate 15 105 := .split 4 c599 c600 c640
private def c642 : Certificate 15 105 := .leaf 53
private def c643 : Certificate 15 105 := .bad {6,9,14}
private def c644 : Certificate 15 105 := .bad {6,9,14}
private def c645 : Certificate 15 105 := .split 14 c642 c643 c644
private def c646 : Certificate 15 105 := .bad {3,9,13}
private def c647 : Certificate 15 105 := .bad {3,9,13}
private def c648 : Certificate 15 105 := .split 13 c645 c646 c647
private def c649 : Certificate 15 105 := .bad {3,9,13}
private def c650 : Certificate 15 105 := .bad {6,9,14}
private def c651 : Certificate 15 105 := .leaf 68
private def c652 : Certificate 15 105 := .bad {6,9,14}
private def c653 : Certificate 15 105 := .split 14 c650 c651 c652
private def c654 : Certificate 15 105 := .bad {3,9,13}
private def c655 : Certificate 15 105 := .split 13 c649 c653 c654
private def c656 : Certificate 15 105 := .bad {3,9,13}
private def c657 : Certificate 15 105 := .bad {3,9,13}
private def c658 : Certificate 15 105 := .bad {6,9,14}
private def c659 : Certificate 15 105 := .bad {6,9,14}
private def c660 : Certificate 15 105 := .leaf 29
private def c661 : Certificate 15 105 := .split 14 c658 c659 c660
private def c662 : Certificate 15 105 := .split 13 c656 c657 c661
private def c663 : Certificate 15 105 := .split 9 c648 c655 c662
private def c664 : Certificate 15 105 := .bad {0,4,11}
private def c665 : Certificate 15 105 := .bad {0,4,11}
private def c666 : Certificate 15 105 := .split 11 c663 c664 c665
private def c667 : Certificate 15 105 := .bad {3,4,5}
private def c668 : Certificate 15 105 := .bad {3,4,5}
private def c669 : Certificate 15 105 := .split 5 c666 c667 c668
private def c670 : Certificate 15 105 := .bad {3,4,5}
private def c671 : Certificate 15 105 := .bad {3,4,9}
private def c672 : Certificate 15 105 := .bad {3,4,9}
private def c673 : Certificate 15 105 := .bad {0,4,11}
private def c674 : Certificate 15 105 := .bad {0,4,11}
private def c675 : Certificate 15 105 := .bad {3,4,13}
private def c676 : Certificate 15 105 := .bad {3,4,13}
private def c677 : Certificate 15 105 := .bad {6,9,14}
private def c678 : Certificate 15 105 := .bad {6,9,14}
private def c679 : Certificate 15 105 := .leaf 93
private def c680 : Certificate 15 105 := .split 14 c677 c678 c679
private def c681 : Certificate 15 105 := .split 13 c675 c676 c680
private def c682 : Certificate 15 105 := .split 11 c673 c674 c681
private def c683 : Certificate 15 105 := .split 9 c671 c672 c682
private def c684 : Certificate 15 105 := .bad {3,4,5}
private def c685 : Certificate 15 105 := .split 5 c670 c683 c684
private def c686 : Certificate 15 105 := .bad {3,4,5}
private def c687 : Certificate 15 105 := .bad {3,4,5}
private def c688 : Certificate 15 105 := .bad {3,4,9}
private def c689 : Certificate 15 105 := .bad {3,4,9}
private def c690 : Certificate 15 105 := .bad {0,4,11}
private def c691 : Certificate 15 105 := .bad {3,4,13}
private def c692 : Certificate 15 105 := .bad {3,4,13}
private def c693 : Certificate 15 105 := .bad {6,9,14}
private def c694 : Certificate 15 105 := .bad {6,9,14}
private def c695 : Certificate 15 105 := .leaf 18
private def c696 : Certificate 15 105 := .split 14 c693 c694 c695
private def c697 : Certificate 15 105 := .split 13 c691 c692 c696
private def c698 : Certificate 15 105 := .bad {0,4,11}
private def c699 : Certificate 15 105 := .split 11 c690 c697 c698
private def c700 : Certificate 15 105 := .split 9 c688 c689 c699
private def c701 : Certificate 15 105 := .split 5 c686 c687 c700
private def c702 : Certificate 15 105 := .split 4 c669 c685 c701
private def c703 : Certificate 15 105 := .bad {0,3,10}
private def c704 : Certificate 15 105 := .bad {0,3,10}
private def c705 : Certificate 15 105 := .split 10 c702 c703 c704
private def c706 : Certificate 15 105 := .bad {0,3,10}
private def c707 : Certificate 15 105 := .bad {0,3,10}
private def c708 : Certificate 15 105 := .bad {3,4,5}
private def c709 : Certificate 15 105 := .bad {3,4,5}
private def c710 : Certificate 15 105 := .bad {3,4,9}
private def c711 : Certificate 15 105 := .bad {3,4,13}
private def c712 : Certificate 15 105 := .bad {6,9,14}
private def c713 : Certificate 15 105 := .leaf 64
private def c714 : Certificate 15 105 := .bad {6,9,14}
private def c715 : Certificate 15 105 := .split 14 c712 c713 c714
private def c716 : Certificate 15 105 := .bad {3,4,13}
private def c717 : Certificate 15 105 := .split 13 c711 c715 c716
private def c718 : Certificate 15 105 := .bad {0,4,11}
private def c719 : Certificate 15 105 := .bad {0,4,11}
private def c720 : Certificate 15 105 := .split 11 c717 c718 c719
private def c721 : Certificate 15 105 := .bad {3,4,9}
private def c722 : Certificate 15 105 := .split 9 c710 c720 c721
private def c723 : Certificate 15 105 := .split 5 c708 c709 c722
private def c724 : Certificate 15 105 := .bad {0,4,11}
private def c725 : Certificate 15 105 := .bad {0,4,11}
private def c726 : Certificate 15 105 := .leaf 58
private def c727 : Certificate 15 105 := .bad {3,5,13}
private def c728 : Certificate 15 105 := .bad {3,5,13}
private def c729 : Certificate 15 105 := .split 13 c726 c727 c728
private def c730 : Certificate 15 105 := .bad {3,5,13}
private def c731 : Certificate 15 105 := .bad {3,5,13}
private def c732 : Certificate 15 105 := .leaf 97
private def c733 : Certificate 15 105 := .split 13 c730 c731 c732
private def c734 : Certificate 15 105 := .bad {3,5,13}
private def c735 : Certificate 15 105 := .leaf 37
private def c736 : Certificate 15 105 := .bad {3,5,13}
private def c737 : Certificate 15 105 := .split 13 c734 c735 c736
private def c738 : Certificate 15 105 := .split 5 c729 c733 c737
private def c739 : Certificate 15 105 := .bad {6,9,14}
private def c740 : Certificate 15 105 := .bad {6,9,14}
private def c741 : Certificate 15 105 := .split 14 c738 c739 c740
private def c742 : Certificate 15 105 := .split 11 c724 c725 c741
private def c743 : Certificate 15 105 := .bad {3,4,9}
private def c744 : Certificate 15 105 := .bad {3,4,9}
private def c745 : Certificate 15 105 := .split 9 c742 c743 c744
private def c746 : Certificate 15 105 := .bad {3,4,5}
private def c747 : Certificate 15 105 := .bad {3,4,5}
private def c748 : Certificate 15 105 := .bad {3,4,9}
private def c749 : Certificate 15 105 := .bad {3,4,9}
private def c750 : Certificate 15 105 := .bad {0,4,11}
private def c751 : Certificate 15 105 := .bad {3,4,13}
private def c752 : Certificate 15 105 := .bad {6,9,14}
private def c753 : Certificate 15 105 := .bad {6,9,14}
private def c754 : Certificate 15 105 := .leaf 20
private def c755 : Certificate 15 105 := .split 14 c752 c753 c754
private def c756 : Certificate 15 105 := .bad {3,4,13}
private def c757 : Certificate 15 105 := .split 13 c751 c755 c756
private def c758 : Certificate 15 105 := .bad {0,4,11}
private def c759 : Certificate 15 105 := .split 11 c750 c757 c758
private def c760 : Certificate 15 105 := .split 9 c748 c749 c759
private def c761 : Certificate 15 105 := .split 5 c746 c747 c760
private def c762 : Certificate 15 105 := .split 4 c723 c745 c761
private def c763 : Certificate 15 105 := .split 10 c706 c707 c762
private def c764 : Certificate 15 105 := .bad {0,3,10}
private def c765 : Certificate 15 105 := .bad {3,4,5}
private def c766 : Certificate 15 105 := .bad {3,4,9}
private def c767 : Certificate 15 105 := .bad {3,4,13}
private def c768 : Certificate 15 105 := .bad {6,9,14}
private def c769 : Certificate 15 105 := .leaf 73
private def c770 : Certificate 15 105 := .bad {6,9,14}
private def c771 : Certificate 15 105 := .split 14 c768 c769 c770
private def c772 : Certificate 15 105 := .bad {3,4,13}
private def c773 : Certificate 15 105 := .split 13 c767 c771 c772
private def c774 : Certificate 15 105 := .bad {0,4,11}
private def c775 : Certificate 15 105 := .bad {0,4,11}
private def c776 : Certificate 15 105 := .split 11 c773 c774 c775
private def c777 : Certificate 15 105 := .bad {3,4,9}
private def c778 : Certificate 15 105 := .split 9 c766 c776 c777
private def c779 : Certificate 15 105 := .bad {3,4,5}
private def c780 : Certificate 15 105 := .split 5 c765 c778 c779
private def c781 : Certificate 15 105 := .bad {3,4,5}
private def c782 : Certificate 15 105 := .bad {3,4,9}
private def c783 : Certificate 15 105 := .bad {0,4,11}
private def c784 : Certificate 15 105 := .bad {0,4,11}
private def c785 : Certificate 15 105 := .bad {3,4,13}
private def c786 : Certificate 15 105 := .bad {3,4,13}
private def c787 : Certificate 15 105 := .bad {6,9,14}
private def c788 : Certificate 15 105 := .leaf 100
private def c789 : Certificate 15 105 := .bad {6,9,14}
private def c790 : Certificate 15 105 := .split 14 c787 c788 c789
private def c791 : Certificate 15 105 := .split 13 c785 c786 c790
private def c792 : Certificate 15 105 := .split 11 c783 c784 c791
private def c793 : Certificate 15 105 := .bad {3,4,9}
private def c794 : Certificate 15 105 := .split 9 c782 c792 c793
private def c795 : Certificate 15 105 := .bad {3,4,5}
private def c796 : Certificate 15 105 := .split 5 c781 c794 c795
private def c797 : Certificate 15 105 := .bad {0,4,11}
private def c798 : Certificate 15 105 := .leaf 49
private def c799 : Certificate 15 105 := .bad {6,9,14}
private def c800 : Certificate 15 105 := .bad {6,9,14}
private def c801 : Certificate 15 105 := .split 14 c798 c799 c800
private def c802 : Certificate 15 105 := .bad {3,5,9}
private def c803 : Certificate 15 105 := .bad {3,5,9}
private def c804 : Certificate 15 105 := .split 9 c801 c802 c803
private def c805 : Certificate 15 105 := .bad {3,5,9}
private def c806 : Certificate 15 105 := .bad {6,9,14}
private def c807 : Certificate 15 105 := .leaf 40
private def c808 : Certificate 15 105 := .bad {6,9,14}
private def c809 : Certificate 15 105 := .split 14 c806 c807 c808
private def c810 : Certificate 15 105 := .bad {3,5,9}
private def c811 : Certificate 15 105 := .split 9 c805 c809 c810
private def c812 : Certificate 15 105 := .bad {3,5,9}
private def c813 : Certificate 15 105 := .bad {3,5,9}
private def c814 : Certificate 15 105 := .bad {6,9,14}
private def c815 : Certificate 15 105 := .bad {6,9,14}
private def c816 : Certificate 15 105 := .leaf 19
private def c817 : Certificate 15 105 := .split 14 c814 c815 c816
private def c818 : Certificate 15 105 := .split 9 c812 c813 c817
private def c819 : Certificate 15 105 := .split 5 c804 c811 c818
private def c820 : Certificate 15 105 := .bad {3,4,13}
private def c821 : Certificate 15 105 := .bad {3,4,13}
private def c822 : Certificate 15 105 := .split 13 c819 c820 c821
private def c823 : Certificate 15 105 := .bad {0,4,11}
private def c824 : Certificate 15 105 := .split 11 c797 c822 c823
private def c825 : Certificate 15 105 := .split 4 c780 c796 c824
private def c826 : Certificate 15 105 := .bad {0,3,10}
private def c827 : Certificate 15 105 := .split 10 c764 c825 c826
private def c828 : Certificate 15 105 := .split 3 c705 c763 c827
private def c829 : Certificate 15 105 := .bad {1,2,8}
private def c830 : Certificate 15 105 := .bad {1,2,8}
private def c831 : Certificate 15 105 := .split 8 c828 c829 c830
private def c832 : Certificate 15 105 := .bad {0,2,7}
private def c833 : Certificate 15 105 := .bad {0,2,7}
private def c834 : Certificate 15 105 := .split 7 c831 c832 c833
private def c835 : Certificate 15 105 := .bad {0,2,4}
private def c836 : Certificate 15 105 := .bad {0,2,4}
private def c837 : Certificate 15 105 := .bad {1,2,5}
private def c838 : Certificate 15 105 := .bad {1,2,5}
private def c839 : Certificate 15 105 := .bad {0,2,7}
private def c840 : Certificate 15 105 := .bad {0,2,7}
private def c841 : Certificate 15 105 := .bad {1,2,8}
private def c842 : Certificate 15 105 := .bad {1,2,8}
private def c843 : Certificate 15 105 := .bad {4,5,9}
private def c844 : Certificate 15 105 := .bad {4,5,9}
private def c845 : Certificate 15 105 := .bad {0,2,11}
private def c846 : Certificate 15 105 := .bad {6,7,14}
private def c847 : Certificate 15 105 := .bad {6,7,14}
private def c848 : Certificate 15 105 := .bad {3,4,13}
private def c849 : Certificate 15 105 := .bad {3,4,13}
private def c850 : Certificate 15 105 := .leaf 12
private def c851 : Certificate 15 105 := .split 13 c848 c849 c850
private def c852 : Certificate 15 105 := .bad {0,3,10}
private def c853 : Certificate 15 105 := .bad {0,3,10}
private def c854 : Certificate 15 105 := .split 10 c851 c852 c853
private def c855 : Certificate 15 105 := .bad {0,3,10}
private def c856 : Certificate 15 105 := .bad {0,3,10}
private def c857 : Certificate 15 105 := .bad {3,4,13}
private def c858 : Certificate 15 105 := .leaf 14
private def c859 : Certificate 15 105 := .bad {3,4,13}
private def c860 : Certificate 15 105 := .split 13 c857 c858 c859
private def c861 : Certificate 15 105 := .split 10 c855 c856 c860
private def c862 : Certificate 15 105 := .bad {0,3,10}
private def c863 : Certificate 15 105 := .leaf 13
private def c864 : Certificate 15 105 := .bad {3,4,13}
private def c865 : Certificate 15 105 := .bad {3,4,13}
private def c866 : Certificate 15 105 := .split 13 c863 c864 c865
private def c867 : Certificate 15 105 := .bad {0,3,10}
private def c868 : Certificate 15 105 := .split 10 c862 c866 c867
private def c869 : Certificate 15 105 := .split 3 c854 c861 c868
private def c870 : Certificate 15 105 := .split 14 c846 c847 c869
private def c871 : Certificate 15 105 := .bad {0,2,11}
private def c872 : Certificate 15 105 := .split 11 c845 c870 c871
private def c873 : Certificate 15 105 := .split 9 c843 c844 c872
private def c874 : Certificate 15 105 := .split 8 c841 c842 c873
private def c875 : Certificate 15 105 := .split 7 c839 c840 c874
private def c876 : Certificate 15 105 := .split 5 c837 c838 c875
private def c877 : Certificate 15 105 := .split 4 c835 c836 c876
private def c878 : Certificate 15 105 := .split 2 c641 c834 c877
private def c879 : Certificate 15 105 := .bad {0,1,6}
private def c880 : Certificate 15 105 := .bad {0,1,6}
private def c881 : Certificate 15 105 := .split 6 c878 c879 c880
private def c882 : Certificate 15 105 := .bad {0,1,3}
private def c883 : Certificate 15 105 := .bad {0,1,3}
private def c884 : Certificate 15 105 := .bad {0,1,6}
private def c885 : Certificate 15 105 := .bad {0,1,6}
private def c886 : Certificate 15 105 := .bad {0,1,10}
private def c887 : Certificate 15 105 := .bad {0,2,4}
private def c888 : Certificate 15 105 := .bad {0,2,4}
private def c889 : Certificate 15 105 := .bad {1,2,5}
private def c890 : Certificate 15 105 := .bad {0,2,7}
private def c891 : Certificate 15 105 := .bad {1,2,8}
private def c892 : Certificate 15 105 := .bad {3,5,9}
private def c893 : Certificate 15 105 := .bad {0,2,11}
private def c894 : Certificate 15 105 := .bad {6,7,14}
private def c895 : Certificate 15 105 := .bad {6,7,14}
private def c896 : Certificate 15 105 := .leaf 80
private def c897 : Certificate 15 105 := .split 14 c894 c895 c896
private def c898 : Certificate 15 105 := .bad {3,4,13}
private def c899 : Certificate 15 105 := .bad {3,4,13}
private def c900 : Certificate 15 105 := .split 13 c897 c898 c899
private def c901 : Certificate 15 105 := .bad {0,2,11}
private def c902 : Certificate 15 105 := .split 11 c893 c900 c901
private def c903 : Certificate 15 105 := .bad {3,5,9}
private def c904 : Certificate 15 105 := .split 9 c892 c902 c903
private def c905 : Certificate 15 105 := .bad {1,2,8}
private def c906 : Certificate 15 105 := .split 8 c891 c904 c905
private def c907 : Certificate 15 105 := .bad {0,2,7}
private def c908 : Certificate 15 105 := .split 7 c890 c906 c907
private def c909 : Certificate 15 105 := .bad {1,2,5}
private def c910 : Certificate 15 105 := .split 5 c889 c908 c909
private def c911 : Certificate 15 105 := .split 4 c887 c888 c910
private def c912 : Certificate 15 105 := .bad {1,2,5}
private def c913 : Certificate 15 105 := .bad {1,2,8}
private def c914 : Certificate 15 105 := .bad {3,5,9}
private def c915 : Certificate 15 105 := .bad {6,7,14}
private def c916 : Certificate 15 105 := .bad {3,4,13}
private def c917 : Certificate 15 105 := .leaf 74
private def c918 : Certificate 15 105 := .bad {3,4,13}
private def c919 : Certificate 15 105 := .split 13 c916 c917 c918
private def c920 : Certificate 15 105 := .bad {0,4,11}
private def c921 : Certificate 15 105 := .bad {0,4,11}
private def c922 : Certificate 15 105 := .split 11 c919 c920 c921
private def c923 : Certificate 15 105 := .bad {0,4,11}
private def c924 : Certificate 15 105 := .bad {0,4,11}
private def c925 : Certificate 15 105 := .bad {3,4,13}
private def c926 : Certificate 15 105 := .bad {3,4,13}
private def c927 : Certificate 15 105 := .leaf 101
private def c928 : Certificate 15 105 := .split 13 c925 c926 c927
private def c929 : Certificate 15 105 := .split 11 c923 c924 c928
private def c930 : Certificate 15 105 := .bad {0,4,11}
private def c931 : Certificate 15 105 := .leaf 41
private def c932 : Certificate 15 105 := .bad {3,4,13}
private def c933 : Certificate 15 105 := .bad {3,4,13}
private def c934 : Certificate 15 105 := .split 13 c931 c932 c933
private def c935 : Certificate 15 105 := .bad {0,4,11}
private def c936 : Certificate 15 105 := .split 11 c930 c934 c935
private def c937 : Certificate 15 105 := .split 4 c922 c929 c936
private def c938 : Certificate 15 105 := .bad {6,7,14}
private def c939 : Certificate 15 105 := .split 14 c915 c937 c938
private def c940 : Certificate 15 105 := .bad {3,5,9}
private def c941 : Certificate 15 105 := .split 9 c914 c939 c940
private def c942 : Certificate 15 105 := .bad {1,2,8}
private def c943 : Certificate 15 105 := .split 8 c913 c941 c942
private def c944 : Certificate 15 105 := .bad {0,2,7}
private def c945 : Certificate 15 105 := .bad {0,2,7}
private def c946 : Certificate 15 105 := .split 7 c943 c944 c945
private def c947 : Certificate 15 105 := .bad {1,2,5}
private def c948 : Certificate 15 105 := .split 5 c912 c946 c947
private def c949 : Certificate 15 105 := .bad {0,2,4}
private def c950 : Certificate 15 105 := .bad {0,2,4}
private def c951 : Certificate 15 105 := .bad {0,2,7}
private def c952 : Certificate 15 105 := .bad {0,2,7}
private def c953 : Certificate 15 105 := .bad {0,2,11}
private def c954 : Certificate 15 105 := .leaf 47
private def c955 : Certificate 15 105 := .bad {3,5,9}
private def c956 : Certificate 15 105 := .bad {3,5,9}
private def c957 : Certificate 15 105 := .split 9 c954 c955 c956
private def c958 : Certificate 15 105 := .bad {1,5,8}
private def c959 : Certificate 15 105 := .bad {1,5,8}
private def c960 : Certificate 15 105 := .split 8 c957 c958 c959
private def c961 : Certificate 15 105 := .bad {1,5,8}
private def c962 : Certificate 15 105 := .bad {3,5,9}
private def c963 : Certificate 15 105 := .leaf 26
private def c964 : Certificate 15 105 := .bad {3,5,9}
private def c965 : Certificate 15 105 := .split 9 c962 c963 c964
private def c966 : Certificate 15 105 := .bad {1,5,8}
private def c967 : Certificate 15 105 := .split 8 c961 c965 c966
private def c968 : Certificate 15 105 := .bad {1,5,8}
private def c969 : Certificate 15 105 := .bad {1,5,8}
private def c970 : Certificate 15 105 := .bad {3,5,9}
private def c971 : Certificate 15 105 := .bad {3,5,9}
private def c972 : Certificate 15 105 := .leaf 8
private def c973 : Certificate 15 105 := .split 9 c970 c971 c972
private def c974 : Certificate 15 105 := .split 8 c968 c969 c973
private def c975 : Certificate 15 105 := .split 5 c960 c967 c974
private def c976 : Certificate 15 105 := .bad {6,7,14}
private def c977 : Certificate 15 105 := .bad {6,7,14}
private def c978 : Certificate 15 105 := .split 14 c975 c976 c977
private def c979 : Certificate 15 105 := .bad {3,4,13}
private def c980 : Certificate 15 105 := .bad {3,4,13}
private def c981 : Certificate 15 105 := .split 13 c978 c979 c980
private def c982 : Certificate 15 105 := .bad {0,2,11}
private def c983 : Certificate 15 105 := .split 11 c953 c981 c982
private def c984 : Certificate 15 105 := .split 7 c951 c952 c983
private def c985 : Certificate 15 105 := .split 4 c949 c950 c984
private def c986 : Certificate 15 105 := .split 2 c911 c948 c985
private def c987 : Certificate 15 105 := .bad {0,1,10}
private def c988 : Certificate 15 105 := .split 10 c886 c986 c987
private def c989 : Certificate 15 105 := .split 6 c884 c885 c988
private def c990 : Certificate 15 105 := .split 3 c882 c883 c989
private def c991 : Certificate 15 105 := .split 1 c598 c881 c990
private def c992 : Certificate 15 105 := .bad {0,1,3}
private def c993 : Certificate 15 105 := .bad {0,1,6}
private def c994 : Certificate 15 105 := .bad {0,1,10}
private def c995 : Certificate 15 105 := .bad {0,2,4}
private def c996 : Certificate 15 105 := .bad {0,2,7}
private def c997 : Certificate 15 105 := .bad {0,2,11}
private def c998 : Certificate 15 105 := .leaf 56
private def c999 : Certificate 15 105 := .bad {6,8,14}
private def c1000 : Certificate 15 105 := .bad {6,8,14}
private def c1001 : Certificate 15 105 := .split 14 c998 c999 c1000
private def c1002 : Certificate 15 105 := .bad {6,8,14}
private def c1003 : Certificate 15 105 := .bad {6,8,14}
private def c1004 : Certificate 15 105 := .leaf 83
private def c1005 : Certificate 15 105 := .split 14 c1002 c1003 c1004
private def c1006 : Certificate 15 105 := .bad {6,8,14}
private def c1007 : Certificate 15 105 := .leaf 32
private def c1008 : Certificate 15 105 := .bad {6,8,14}
private def c1009 : Certificate 15 105 := .split 14 c1006 c1007 c1008
private def c1010 : Certificate 15 105 := .split 8 c1001 c1005 c1009
private def c1011 : Certificate 15 105 := .bad {3,5,13}
private def c1012 : Certificate 15 105 := .bad {3,5,13}
private def c1013 : Certificate 15 105 := .split 13 c1010 c1011 c1012
private def c1014 : Certificate 15 105 := .bad {0,2,11}
private def c1015 : Certificate 15 105 := .split 11 c997 c1013 c1014
private def c1016 : Certificate 15 105 := .bad {3,4,9}
private def c1017 : Certificate 15 105 := .bad {3,4,9}
private def c1018 : Certificate 15 105 := .split 9 c1015 c1016 c1017
private def c1019 : Certificate 15 105 := .bad {0,2,7}
private def c1020 : Certificate 15 105 := .split 7 c996 c1018 c1019
private def c1021 : Certificate 15 105 := .bad {1,2,5}
private def c1022 : Certificate 15 105 := .bad {1,2,5}
private def c1023 : Certificate 15 105 := .split 5 c1020 c1021 c1022
private def c1024 : Certificate 15 105 := .bad {0,2,4}
private def c1025 : Certificate 15 105 := .split 4 c995 c1023 c1024
private def c1026 : Certificate 15 105 := .bad {0,2,4}
private def c1027 : Certificate 15 105 := .bad {1,2,5}
private def c1028 : Certificate 15 105 := .bad {0,2,7}
private def c1029 : Certificate 15 105 := .bad {1,2,8}
private def c1030 : Certificate 15 105 := .bad {1,2,8}
private def c1031 : Certificate 15 105 := .bad {0,2,11}
private def c1032 : Certificate 15 105 := .bad {0,2,11}
private def c1033 : Certificate 15 105 := .bad {3,5,13}
private def c1034 : Certificate 15 105 := .bad {3,5,13}
private def c1035 : Certificate 15 105 := .bad {6,8,14}
private def c1036 : Certificate 15 105 := .leaf 94
private def c1037 : Certificate 15 105 := .bad {6,8,14}
private def c1038 : Certificate 15 105 := .split 14 c1035 c1036 c1037
private def c1039 : Certificate 15 105 := .split 13 c1033 c1034 c1038
private def c1040 : Certificate 15 105 := .split 11 c1031 c1032 c1039
private def c1041 : Certificate 15 105 := .bad {3,4,9}
private def c1042 : Certificate 15 105 := .bad {3,4,9}
private def c1043 : Certificate 15 105 := .split 9 c1040 c1041 c1042
private def c1044 : Certificate 15 105 := .split 8 c1029 c1030 c1043
private def c1045 : Certificate 15 105 := .bad {0,2,7}
private def c1046 : Certificate 15 105 := .split 7 c1028 c1044 c1045
private def c1047 : Certificate 15 105 := .bad {1,2,5}
private def c1048 : Certificate 15 105 := .split 5 c1027 c1046 c1047
private def c1049 : Certificate 15 105 := .bad {0,2,4}
private def c1050 : Certificate 15 105 := .split 4 c1026 c1048 c1049
private def c1051 : Certificate 15 105 := .bad {1,2,5}
private def c1052 : Certificate 15 105 := .bad {1,2,5}
private def c1053 : Certificate 15 105 := .bad {1,2,8}
private def c1054 : Certificate 15 105 := .bad {1,2,8}
private def c1055 : Certificate 15 105 := .bad {3,5,13}
private def c1056 : Certificate 15 105 := .bad {6,8,14}
private def c1057 : Certificate 15 105 := .bad {3,4,9}
private def c1058 : Certificate 15 105 := .leaf 60
private def c1059 : Certificate 15 105 := .bad {3,4,9}
private def c1060 : Certificate 15 105 := .split 9 c1057 c1058 c1059
private def c1061 : Certificate 15 105 := .bad {0,4,7}
private def c1062 : Certificate 15 105 := .bad {0,4,7}
private def c1063 : Certificate 15 105 := .split 7 c1060 c1061 c1062
private def c1064 : Certificate 15 105 := .bad {0,4,7}
private def c1065 : Certificate 15 105 := .leaf 21
private def c1066 : Certificate 15 105 := .bad {3,4,9}
private def c1067 : Certificate 15 105 := .bad {3,4,9}
private def c1068 : Certificate 15 105 := .split 9 c1065 c1066 c1067
private def c1069 : Certificate 15 105 := .bad {0,4,7}
private def c1070 : Certificate 15 105 := .split 7 c1064 c1068 c1069
private def c1071 : Certificate 15 105 := .bad {0,4,7}
private def c1072 : Certificate 15 105 := .bad {0,4,7}
private def c1073 : Certificate 15 105 := .bad {3,4,9}
private def c1074 : Certificate 15 105 := .bad {3,4,9}
private def c1075 : Certificate 15 105 := .leaf 9
private def c1076 : Certificate 15 105 := .split 9 c1073 c1074 c1075
private def c1077 : Certificate 15 105 := .split 7 c1071 c1072 c1076
private def c1078 : Certificate 15 105 := .split 4 c1063 c1070 c1077
private def c1079 : Certificate 15 105 := .bad {6,8,14}
private def c1080 : Certificate 15 105 := .split 14 c1056 c1078 c1079
private def c1081 : Certificate 15 105 := .bad {3,5,13}
private def c1082 : Certificate 15 105 := .split 13 c1055 c1080 c1081
private def c1083 : Certificate 15 105 := .bad {0,2,11}
private def c1084 : Certificate 15 105 := .bad {0,2,11}
private def c1085 : Certificate 15 105 := .split 11 c1082 c1083 c1084
private def c1086 : Certificate 15 105 := .split 8 c1053 c1054 c1085
private def c1087 : Certificate 15 105 := .split 5 c1051 c1052 c1086
private def c1088 : Certificate 15 105 := .split 2 c1025 c1050 c1087
private def c1089 : Certificate 15 105 := .bad {0,1,10}
private def c1090 : Certificate 15 105 := .split 10 c994 c1088 c1089
private def c1091 : Certificate 15 105 := .bad {0,1,6}
private def c1092 : Certificate 15 105 := .split 6 c993 c1090 c1091
private def c1093 : Certificate 15 105 := .bad {0,1,3}
private def c1094 : Certificate 15 105 := .split 3 c992 c1092 c1093
private def c1095 : Certificate 15 105 := .bad {0,1,3}
private def c1096 : Certificate 15 105 := .bad {0,1,6}
private def c1097 : Certificate 15 105 := .bad {0,1,10}
private def c1098 : Certificate 15 105 := .bad {0,1,10}
private def c1099 : Certificate 15 105 := .bad {0,2,4}
private def c1100 : Certificate 15 105 := .bad {1,2,5}
private def c1101 : Certificate 15 105 := .bad {1,2,5}
private def c1102 : Certificate 15 105 := .bad {0,2,7}
private def c1103 : Certificate 15 105 := .bad {1,2,8}
private def c1104 : Certificate 15 105 := .bad {0,2,11}
private def c1105 : Certificate 15 105 := .bad {3,5,13}
private def c1106 : Certificate 15 105 := .bad {6,8,14}
private def c1107 : Certificate 15 105 := .bad {6,8,14}
private def c1108 : Certificate 15 105 := .leaf 79
private def c1109 : Certificate 15 105 := .split 14 c1106 c1107 c1108
private def c1110 : Certificate 15 105 := .bad {3,5,13}
private def c1111 : Certificate 15 105 := .split 13 c1105 c1109 c1110
private def c1112 : Certificate 15 105 := .bad {0,2,11}
private def c1113 : Certificate 15 105 := .split 11 c1104 c1111 c1112
private def c1114 : Certificate 15 105 := .bad {3,4,9}
private def c1115 : Certificate 15 105 := .bad {3,4,9}
private def c1116 : Certificate 15 105 := .split 9 c1113 c1114 c1115
private def c1117 : Certificate 15 105 := .bad {1,2,8}
private def c1118 : Certificate 15 105 := .split 8 c1103 c1116 c1117
private def c1119 : Certificate 15 105 := .bad {0,2,7}
private def c1120 : Certificate 15 105 := .split 7 c1102 c1118 c1119
private def c1121 : Certificate 15 105 := .split 5 c1100 c1101 c1120
private def c1122 : Certificate 15 105 := .bad {0,2,4}
private def c1123 : Certificate 15 105 := .split 4 c1099 c1121 c1122
private def c1124 : Certificate 15 105 := .bad {0,2,4}
private def c1125 : Certificate 15 105 := .bad {0,2,7}
private def c1126 : Certificate 15 105 := .bad {0,2,11}
private def c1127 : Certificate 15 105 := .bad {0,2,11}
private def c1128 : Certificate 15 105 := .leaf 59
private def c1129 : Certificate 15 105 := .bad {3,5,13}
private def c1130 : Certificate 15 105 := .bad {3,5,13}
private def c1131 : Certificate 15 105 := .split 13 c1128 c1129 c1130
private def c1132 : Certificate 15 105 := .bad {3,5,13}
private def c1133 : Certificate 15 105 := .bad {3,5,13}
private def c1134 : Certificate 15 105 := .leaf 98
private def c1135 : Certificate 15 105 := .split 13 c1132 c1133 c1134
private def c1136 : Certificate 15 105 := .bad {3,5,13}
private def c1137 : Certificate 15 105 := .leaf 38
private def c1138 : Certificate 15 105 := .bad {3,5,13}
private def c1139 : Certificate 15 105 := .split 13 c1136 c1137 c1138
private def c1140 : Certificate 15 105 := .split 5 c1131 c1135 c1139
private def c1141 : Certificate 15 105 := .bad {6,8,14}
private def c1142 : Certificate 15 105 := .bad {6,8,14}
private def c1143 : Certificate 15 105 := .split 14 c1140 c1141 c1142
private def c1144 : Certificate 15 105 := .split 11 c1126 c1127 c1143
private def c1145 : Certificate 15 105 := .bad {3,4,9}
private def c1146 : Certificate 15 105 := .bad {3,4,9}
private def c1147 : Certificate 15 105 := .split 9 c1144 c1145 c1146
private def c1148 : Certificate 15 105 := .bad {1,2,8}
private def c1149 : Certificate 15 105 := .bad {1,2,8}
private def c1150 : Certificate 15 105 := .split 8 c1147 c1148 c1149
private def c1151 : Certificate 15 105 := .bad {0,2,7}
private def c1152 : Certificate 15 105 := .split 7 c1125 c1150 c1151
private def c1153 : Certificate 15 105 := .bad {0,2,4}
private def c1154 : Certificate 15 105 := .split 4 c1124 c1152 c1153
private def c1155 : Certificate 15 105 := .bad {1,2,5}
private def c1156 : Certificate 15 105 := .bad {1,2,5}
private def c1157 : Certificate 15 105 := .bad {1,2,8}
private def c1158 : Certificate 15 105 := .bad {1,2,8}
private def c1159 : Certificate 15 105 := .bad {3,5,13}
private def c1160 : Certificate 15 105 := .bad {6,8,14}
private def c1161 : Certificate 15 105 := .bad {3,4,9}
private def c1162 : Certificate 15 105 := .leaf 62
private def c1163 : Certificate 15 105 := .bad {3,4,9}
private def c1164 : Certificate 15 105 := .split 9 c1161 c1162 c1163
private def c1165 : Certificate 15 105 := .bad {0,4,7}
private def c1166 : Certificate 15 105 := .bad {0,4,7}
private def c1167 : Certificate 15 105 := .split 7 c1164 c1165 c1166
private def c1168 : Certificate 15 105 := .bad {0,4,7}
private def c1169 : Certificate 15 105 := .leaf 23
private def c1170 : Certificate 15 105 := .bad {3,4,9}
private def c1171 : Certificate 15 105 := .bad {3,4,9}
private def c1172 : Certificate 15 105 := .split 9 c1169 c1170 c1171
private def c1173 : Certificate 15 105 := .bad {0,4,7}
private def c1174 : Certificate 15 105 := .split 7 c1168 c1172 c1173
private def c1175 : Certificate 15 105 := .bad {0,4,7}
private def c1176 : Certificate 15 105 := .bad {0,4,7}
private def c1177 : Certificate 15 105 := .bad {3,4,9}
private def c1178 : Certificate 15 105 := .bad {3,4,9}
private def c1179 : Certificate 15 105 := .leaf 11
private def c1180 : Certificate 15 105 := .split 9 c1177 c1178 c1179
private def c1181 : Certificate 15 105 := .split 7 c1175 c1176 c1180
private def c1182 : Certificate 15 105 := .split 4 c1167 c1174 c1181
private def c1183 : Certificate 15 105 := .bad {6,8,14}
private def c1184 : Certificate 15 105 := .split 14 c1160 c1182 c1183
private def c1185 : Certificate 15 105 := .bad {3,5,13}
private def c1186 : Certificate 15 105 := .split 13 c1159 c1184 c1185
private def c1187 : Certificate 15 105 := .bad {0,2,11}
private def c1188 : Certificate 15 105 := .bad {0,2,11}
private def c1189 : Certificate 15 105 := .split 11 c1186 c1187 c1188
private def c1190 : Certificate 15 105 := .split 8 c1157 c1158 c1189
private def c1191 : Certificate 15 105 := .split 5 c1155 c1156 c1190
private def c1192 : Certificate 15 105 := .split 2 c1123 c1154 c1191
private def c1193 : Certificate 15 105 := .split 10 c1097 c1098 c1192
private def c1194 : Certificate 15 105 := .bad {0,1,6}
private def c1195 : Certificate 15 105 := .split 6 c1096 c1193 c1194
private def c1196 : Certificate 15 105 := .bad {0,1,3}
private def c1197 : Certificate 15 105 := .split 3 c1095 c1195 c1196
private def c1198 : Certificate 15 105 := .bad {0,2,4}
private def c1199 : Certificate 15 105 := .bad {1,2,5}
private def c1200 : Certificate 15 105 := .bad {0,2,7}
private def c1201 : Certificate 15 105 := .bad {1,2,8}
private def c1202 : Certificate 15 105 := .bad {0,2,11}
private def c1203 : Certificate 15 105 := .bad {4,5,13}
private def c1204 : Certificate 15 105 := .bad {4,5,13}
private def c1205 : Certificate 15 105 := .bad {7,8,14}
private def c1206 : Certificate 15 105 := .bad {7,8,14}
private def c1207 : Certificate 15 105 := .bad {3,4,9}
private def c1208 : Certificate 15 105 := .bad {3,4,9}
private def c1209 : Certificate 15 105 := .leaf 87
private def c1210 : Certificate 15 105 := .split 9 c1207 c1208 c1209
private def c1211 : Certificate 15 105 := .bad {0,3,6}
private def c1212 : Certificate 15 105 := .bad {0,3,6}
private def c1213 : Certificate 15 105 := .split 6 c1210 c1211 c1212
private def c1214 : Certificate 15 105 := .bad {0,3,6}
private def c1215 : Certificate 15 105 := .leaf 88
private def c1216 : Certificate 15 105 := .bad {3,4,9}
private def c1217 : Certificate 15 105 := .bad {3,4,9}
private def c1218 : Certificate 15 105 := .split 9 c1215 c1216 c1217
private def c1219 : Certificate 15 105 := .bad {0,3,6}
private def c1220 : Certificate 15 105 := .split 6 c1214 c1218 c1219
private def c1221 : Certificate 15 105 := .bad {0,3,6}
private def c1222 : Certificate 15 105 := .bad {0,3,6}
private def c1223 : Certificate 15 105 := .bad {3,4,9}
private def c1224 : Certificate 15 105 := .leaf 89
private def c1225 : Certificate 15 105 := .bad {3,4,9}
private def c1226 : Certificate 15 105 := .split 9 c1223 c1224 c1225
private def c1227 : Certificate 15 105 := .split 6 c1221 c1222 c1226
private def c1228 : Certificate 15 105 := .split 3 c1213 c1220 c1227
private def c1229 : Certificate 15 105 := .split 14 c1205 c1206 c1228
private def c1230 : Certificate 15 105 := .split 13 c1203 c1204 c1229
private def c1231 : Certificate 15 105 := .bad {0,2,11}
private def c1232 : Certificate 15 105 := .split 11 c1202 c1230 c1231
private def c1233 : Certificate 15 105 := .bad {1,2,8}
private def c1234 : Certificate 15 105 := .split 8 c1201 c1232 c1233
private def c1235 : Certificate 15 105 := .bad {0,2,7}
private def c1236 : Certificate 15 105 := .split 7 c1200 c1234 c1235
private def c1237 : Certificate 15 105 := .bad {1,2,5}
private def c1238 : Certificate 15 105 := .split 5 c1199 c1236 c1237
private def c1239 : Certificate 15 105 := .bad {0,2,4}
private def c1240 : Certificate 15 105 := .split 4 c1198 c1238 c1239
private def c1241 : Certificate 15 105 := .bad {0,2,4}
private def c1242 : Certificate 15 105 := .bad {1,2,5}
private def c1243 : Certificate 15 105 := .bad {0,2,7}
private def c1244 : Certificate 15 105 := .bad {1,2,8}
private def c1245 : Certificate 15 105 := .bad {0,2,11}
private def c1246 : Certificate 15 105 := .bad {0,2,11}
private def c1247 : Certificate 15 105 := .bad {4,5,13}
private def c1248 : Certificate 15 105 := .bad {4,5,13}
private def c1249 : Certificate 15 105 := .bad {7,8,14}
private def c1250 : Certificate 15 105 := .bad {7,8,14}
private def c1251 : Certificate 15 105 := .bad {3,4,9}
private def c1252 : Certificate 15 105 := .bad {3,4,9}
private def c1253 : Certificate 15 105 := .leaf 102
private def c1254 : Certificate 15 105 := .split 9 c1251 c1252 c1253
private def c1255 : Certificate 15 105 := .bad {0,3,6}
private def c1256 : Certificate 15 105 := .bad {0,3,6}
private def c1257 : Certificate 15 105 := .split 6 c1254 c1255 c1256
private def c1258 : Certificate 15 105 := .bad {0,3,6}
private def c1259 : Certificate 15 105 := .leaf 103
private def c1260 : Certificate 15 105 := .bad {3,4,9}
private def c1261 : Certificate 15 105 := .bad {3,4,9}
private def c1262 : Certificate 15 105 := .split 9 c1259 c1260 c1261
private def c1263 : Certificate 15 105 := .bad {0,3,6}
private def c1264 : Certificate 15 105 := .split 6 c1258 c1262 c1263
private def c1265 : Certificate 15 105 := .bad {0,3,6}
private def c1266 : Certificate 15 105 := .bad {0,3,6}
private def c1267 : Certificate 15 105 := .bad {3,4,9}
private def c1268 : Certificate 15 105 := .leaf 104
private def c1269 : Certificate 15 105 := .bad {3,4,9}
private def c1270 : Certificate 15 105 := .split 9 c1267 c1268 c1269
private def c1271 : Certificate 15 105 := .split 6 c1265 c1266 c1270
private def c1272 : Certificate 15 105 := .split 3 c1257 c1264 c1271
private def c1273 : Certificate 15 105 := .split 14 c1249 c1250 c1272
private def c1274 : Certificate 15 105 := .split 13 c1247 c1248 c1273
private def c1275 : Certificate 15 105 := .split 11 c1245 c1246 c1274
private def c1276 : Certificate 15 105 := .bad {1,2,8}
private def c1277 : Certificate 15 105 := .split 8 c1244 c1275 c1276
private def c1278 : Certificate 15 105 := .bad {0,2,7}
private def c1279 : Certificate 15 105 := .split 7 c1243 c1277 c1278
private def c1280 : Certificate 15 105 := .bad {1,2,5}
private def c1281 : Certificate 15 105 := .split 5 c1242 c1279 c1280
private def c1282 : Certificate 15 105 := .bad {0,2,4}
private def c1283 : Certificate 15 105 := .split 4 c1241 c1281 c1282
private def c1284 : Certificate 15 105 := .leaf 51
private def c1285 : Certificate 15 105 := .bad {6,9,14}
private def c1286 : Certificate 15 105 := .bad {6,9,14}
private def c1287 : Certificate 15 105 := .split 14 c1284 c1285 c1286
private def c1288 : Certificate 15 105 := .bad {3,9,13}
private def c1289 : Certificate 15 105 := .bad {3,9,13}
private def c1290 : Certificate 15 105 := .split 13 c1287 c1288 c1289
private def c1291 : Certificate 15 105 := .bad {3,9,13}
private def c1292 : Certificate 15 105 := .bad {6,9,14}
private def c1293 : Certificate 15 105 := .leaf 66
private def c1294 : Certificate 15 105 := .bad {6,9,14}
private def c1295 : Certificate 15 105 := .split 14 c1292 c1293 c1294
private def c1296 : Certificate 15 105 := .bad {3,9,13}
private def c1297 : Certificate 15 105 := .split 13 c1291 c1295 c1296
private def c1298 : Certificate 15 105 := .bad {3,9,13}
private def c1299 : Certificate 15 105 := .bad {3,9,13}
private def c1300 : Certificate 15 105 := .bad {6,9,14}
private def c1301 : Certificate 15 105 := .bad {6,9,14}
private def c1302 : Certificate 15 105 := .leaf 27
private def c1303 : Certificate 15 105 := .split 14 c1300 c1301 c1302
private def c1304 : Certificate 15 105 := .split 13 c1298 c1299 c1303
private def c1305 : Certificate 15 105 := .split 9 c1290 c1297 c1304
private def c1306 : Certificate 15 105 := .bad {1,5,8}
private def c1307 : Certificate 15 105 := .bad {1,5,8}
private def c1308 : Certificate 15 105 := .split 8 c1305 c1306 c1307
private def c1309 : Certificate 15 105 := .bad {0,4,7}
private def c1310 : Certificate 15 105 := .bad {0,4,7}
private def c1311 : Certificate 15 105 := .split 7 c1308 c1309 c1310
private def c1312 : Certificate 15 105 := .bad {3,4,5}
private def c1313 : Certificate 15 105 := .bad {3,4,5}
private def c1314 : Certificate 15 105 := .split 5 c1311 c1312 c1313
private def c1315 : Certificate 15 105 := .bad {3,4,5}
private def c1316 : Certificate 15 105 := .bad {0,4,7}
private def c1317 : Certificate 15 105 := .bad {1,5,8}
private def c1318 : Certificate 15 105 := .bad {3,4,9}
private def c1319 : Certificate 15 105 := .bad {3,4,9}
private def c1320 : Certificate 15 105 := .bad {3,4,13}
private def c1321 : Certificate 15 105 := .bad {3,4,13}
private def c1322 : Certificate 15 105 := .bad {6,7,14}
private def c1323 : Certificate 15 105 := .bad {6,7,14}
private def c1324 : Certificate 15 105 := .leaf 42
private def c1325 : Certificate 15 105 := .split 14 c1322 c1323 c1324
private def c1326 : Certificate 15 105 := .split 13 c1320 c1321 c1325
private def c1327 : Certificate 15 105 := .split 9 c1318 c1319 c1326
private def c1328 : Certificate 15 105 := .bad {1,5,8}
private def c1329 : Certificate 15 105 := .split 8 c1317 c1327 c1328
private def c1330 : Certificate 15 105 := .bad {0,4,7}
private def c1331 : Certificate 15 105 := .split 7 c1316 c1329 c1330
private def c1332 : Certificate 15 105 := .bad {3,4,5}
private def c1333 : Certificate 15 105 := .split 5 c1315 c1331 c1332
private def c1334 : Certificate 15 105 := .bad {3,4,5}
private def c1335 : Certificate 15 105 := .bad {3,4,5}
private def c1336 : Certificate 15 105 := .bad {0,4,7}
private def c1337 : Certificate 15 105 := .bad {0,4,7}
private def c1338 : Certificate 15 105 := .bad {1,5,8}
private def c1339 : Certificate 15 105 := .bad {1,5,8}
private def c1340 : Certificate 15 105 := .bad {3,4,9}
private def c1341 : Certificate 15 105 := .bad {3,4,9}
private def c1342 : Certificate 15 105 := .bad {3,4,13}
private def c1343 : Certificate 15 105 := .bad {3,4,13}
private def c1344 : Certificate 15 105 := .bad {6,7,14}
private def c1345 : Certificate 15 105 := .bad {6,7,14}
private def c1346 : Certificate 15 105 := .leaf 3
private def c1347 : Certificate 15 105 := .split 14 c1344 c1345 c1346
private def c1348 : Certificate 15 105 := .split 13 c1342 c1343 c1347
private def c1349 : Certificate 15 105 := .split 9 c1340 c1341 c1348
private def c1350 : Certificate 15 105 := .split 8 c1338 c1339 c1349
private def c1351 : Certificate 15 105 := .split 7 c1336 c1337 c1350
private def c1352 : Certificate 15 105 := .split 5 c1334 c1335 c1351
private def c1353 : Certificate 15 105 := .split 4 c1314 c1333 c1352
private def c1354 : Certificate 15 105 := .bad {0,3,6}
private def c1355 : Certificate 15 105 := .bad {0,3,6}
private def c1356 : Certificate 15 105 := .split 6 c1353 c1354 c1355
private def c1357 : Certificate 15 105 := .bad {0,3,6}
private def c1358 : Certificate 15 105 := .bad {3,4,5}
private def c1359 : Certificate 15 105 := .bad {3,4,5}
private def c1360 : Certificate 15 105 := .bad {1,5,8}
private def c1361 : Certificate 15 105 := .bad {1,5,8}
private def c1362 : Certificate 15 105 := .bad {3,4,9}
private def c1363 : Certificate 15 105 := .bad {3,4,13}
private def c1364 : Certificate 15 105 := .bad {6,7,14}
private def c1365 : Certificate 15 105 := .leaf 61
private def c1366 : Certificate 15 105 := .bad {6,7,14}
private def c1367 : Certificate 15 105 := .split 14 c1364 c1365 c1366
private def c1368 : Certificate 15 105 := .bad {3,4,13}
private def c1369 : Certificate 15 105 := .split 13 c1363 c1367 c1368
private def c1370 : Certificate 15 105 := .bad {3,4,9}
private def c1371 : Certificate 15 105 := .split 9 c1362 c1369 c1370
private def c1372 : Certificate 15 105 := .split 8 c1360 c1361 c1371
private def c1373 : Certificate 15 105 := .bad {0,4,7}
private def c1374 : Certificate 15 105 := .bad {0,4,7}
private def c1375 : Certificate 15 105 := .split 7 c1372 c1373 c1374
private def c1376 : Certificate 15 105 := .split 5 c1358 c1359 c1375
private def c1377 : Certificate 15 105 := .bad {0,4,7}
private def c1378 : Certificate 15 105 := .leaf 50
private def c1379 : Certificate 15 105 := .bad {6,8,14}
private def c1380 : Certificate 15 105 := .bad {6,8,14}
private def c1381 : Certificate 15 105 := .split 14 c1378 c1379 c1380
private def c1382 : Certificate 15 105 := .bad {3,5,13}
private def c1383 : Certificate 15 105 := .bad {3,5,13}
private def c1384 : Certificate 15 105 := .split 13 c1381 c1382 c1383
private def c1385 : Certificate 15 105 := .bad {1,5,8}
private def c1386 : Certificate 15 105 := .bad {1,5,8}
private def c1387 : Certificate 15 105 := .split 8 c1384 c1385 c1386
private def c1388 : Certificate 15 105 := .bad {1,5,8}
private def c1389 : Certificate 15 105 := .bad {3,5,13}
private def c1390 : Certificate 15 105 := .bad {3,5,13}
private def c1391 : Certificate 15 105 := .bad {6,8,14}
private def c1392 : Certificate 15 105 := .bad {6,8,14}
private def c1393 : Certificate 15 105 := .leaf 43
private def c1394 : Certificate 15 105 := .split 14 c1391 c1392 c1393
private def c1395 : Certificate 15 105 := .split 13 c1389 c1390 c1394
private def c1396 : Certificate 15 105 := .bad {1,5,8}
private def c1397 : Certificate 15 105 := .split 8 c1388 c1395 c1396
private def c1398 : Certificate 15 105 := .bad {1,5,8}
private def c1399 : Certificate 15 105 := .bad {1,5,8}
private def c1400 : Certificate 15 105 := .bad {3,5,13}
private def c1401 : Certificate 15 105 := .bad {6,8,14}
private def c1402 : Certificate 15 105 := .leaf 22
private def c1403 : Certificate 15 105 := .bad {6,8,14}
private def c1404 : Certificate 15 105 := .split 14 c1401 c1402 c1403
private def c1405 : Certificate 15 105 := .bad {3,5,13}
private def c1406 : Certificate 15 105 := .split 13 c1400 c1404 c1405
private def c1407 : Certificate 15 105 := .split 8 c1398 c1399 c1406
private def c1408 : Certificate 15 105 := .split 5 c1387 c1397 c1407
private def c1409 : Certificate 15 105 := .bad {3,4,9}
private def c1410 : Certificate 15 105 := .bad {3,4,9}
private def c1411 : Certificate 15 105 := .split 9 c1408 c1409 c1410
private def c1412 : Certificate 15 105 := .bad {0,4,7}
private def c1413 : Certificate 15 105 := .split 7 c1377 c1411 c1412
private def c1414 : Certificate 15 105 := .bad {3,4,5}
private def c1415 : Certificate 15 105 := .bad {3,4,5}
private def c1416 : Certificate 15 105 := .bad {0,4,7}
private def c1417 : Certificate 15 105 := .bad {0,4,7}
private def c1418 : Certificate 15 105 := .bad {1,5,8}
private def c1419 : Certificate 15 105 := .bad {1,5,8}
private def c1420 : Certificate 15 105 := .bad {3,4,9}
private def c1421 : Certificate 15 105 := .bad {3,4,9}
private def c1422 : Certificate 15 105 := .bad {3,4,13}
private def c1423 : Certificate 15 105 := .bad {6,7,14}
private def c1424 : Certificate 15 105 := .leaf 10
private def c1425 : Certificate 15 105 := .bad {6,7,14}
private def c1426 : Certificate 15 105 := .split 14 c1423 c1424 c1425
private def c1427 : Certificate 15 105 := .bad {3,4,13}
private def c1428 : Certificate 15 105 := .split 13 c1422 c1426 c1427
private def c1429 : Certificate 15 105 := .split 9 c1420 c1421 c1428
private def c1430 : Certificate 15 105 := .split 8 c1418 c1419 c1429
private def c1431 : Certificate 15 105 := .split 7 c1416 c1417 c1430
private def c1432 : Certificate 15 105 := .split 5 c1414 c1415 c1431
private def c1433 : Certificate 15 105 := .split 4 c1376 c1413 c1432
private def c1434 : Certificate 15 105 := .bad {0,3,6}
private def c1435 : Certificate 15 105 := .split 6 c1357 c1433 c1434
private def c1436 : Certificate 15 105 := .bad {0,3,6}
private def c1437 : Certificate 15 105 := .bad {0,3,6}
private def c1438 : Certificate 15 105 := .bad {3,4,5}
private def c1439 : Certificate 15 105 := .bad {1,5,8}
private def c1440 : Certificate 15 105 := .bad {3,4,9}
private def c1441 : Certificate 15 105 := .bad {3,4,13}
private def c1442 : Certificate 15 105 := .bad {6,7,14}
private def c1443 : Certificate 15 105 := .leaf 65
private def c1444 : Certificate 15 105 := .bad {6,7,14}
private def c1445 : Certificate 15 105 := .split 14 c1442 c1443 c1444
private def c1446 : Certificate 15 105 := .bad {3,4,13}
private def c1447 : Certificate 15 105 := .split 13 c1441 c1445 c1446
private def c1448 : Certificate 15 105 := .bad {3,4,9}
private def c1449 : Certificate 15 105 := .split 9 c1440 c1447 c1448
private def c1450 : Certificate 15 105 := .bad {1,5,8}
private def c1451 : Certificate 15 105 := .split 8 c1439 c1449 c1450
private def c1452 : Certificate 15 105 := .bad {0,4,7}
private def c1453 : Certificate 15 105 := .bad {0,4,7}
private def c1454 : Certificate 15 105 := .split 7 c1451 c1452 c1453
private def c1455 : Certificate 15 105 := .bad {3,4,5}
private def c1456 : Certificate 15 105 := .split 5 c1438 c1454 c1455
private def c1457 : Certificate 15 105 := .bad {3,4,5}
private def c1458 : Certificate 15 105 := .bad {0,4,7}
private def c1459 : Certificate 15 105 := .bad {1,5,8}
private def c1460 : Certificate 15 105 := .bad {3,4,9}
private def c1461 : Certificate 15 105 := .bad {3,4,13}
private def c1462 : Certificate 15 105 := .bad {3,4,13}
private def c1463 : Certificate 15 105 := .bad {6,7,14}
private def c1464 : Certificate 15 105 := .bad {6,7,14}
private def c1465 : Certificate 15 105 := .leaf 44
private def c1466 : Certificate 15 105 := .split 14 c1463 c1464 c1465
private def c1467 : Certificate 15 105 := .split 13 c1461 c1462 c1466
private def c1468 : Certificate 15 105 := .bad {3,4,9}
private def c1469 : Certificate 15 105 := .split 9 c1460 c1467 c1468
private def c1470 : Certificate 15 105 := .bad {1,5,8}
private def c1471 : Certificate 15 105 := .split 8 c1459 c1469 c1470
private def c1472 : Certificate 15 105 := .bad {0,4,7}
private def c1473 : Certificate 15 105 := .split 7 c1458 c1471 c1472
private def c1474 : Certificate 15 105 := .bad {3,4,5}
private def c1475 : Certificate 15 105 := .split 5 c1457 c1473 c1474
private def c1476 : Certificate 15 105 := .bad {0,4,7}
private def c1477 : Certificate 15 105 := .bad {0,4,7}
private def c1478 : Certificate 15 105 := .leaf 46
private def c1479 : Certificate 15 105 := .bad {3,5,9}
private def c1480 : Certificate 15 105 := .bad {3,5,9}
private def c1481 : Certificate 15 105 := .split 9 c1478 c1479 c1480
private def c1482 : Certificate 15 105 := .bad {1,5,8}
private def c1483 : Certificate 15 105 := .bad {1,5,8}
private def c1484 : Certificate 15 105 := .split 8 c1481 c1482 c1483
private def c1485 : Certificate 15 105 := .bad {1,5,8}
private def c1486 : Certificate 15 105 := .bad {3,5,9}
private def c1487 : Certificate 15 105 := .leaf 25
private def c1488 : Certificate 15 105 := .bad {3,5,9}
private def c1489 : Certificate 15 105 := .split 9 c1486 c1487 c1488
private def c1490 : Certificate 15 105 := .bad {1,5,8}
private def c1491 : Certificate 15 105 := .split 8 c1485 c1489 c1490
private def c1492 : Certificate 15 105 := .bad {1,5,8}
private def c1493 : Certificate 15 105 := .bad {1,5,8}
private def c1494 : Certificate 15 105 := .bad {3,5,9}
private def c1495 : Certificate 15 105 := .bad {3,5,9}
private def c1496 : Certificate 15 105 := .leaf 7
private def c1497 : Certificate 15 105 := .split 9 c1494 c1495 c1496
private def c1498 : Certificate 15 105 := .split 8 c1492 c1493 c1497
private def c1499 : Certificate 15 105 := .split 5 c1484 c1491 c1498
private def c1500 : Certificate 15 105 := .bad {6,7,14}
private def c1501 : Certificate 15 105 := .bad {6,7,14}
private def c1502 : Certificate 15 105 := .split 14 c1499 c1500 c1501
private def c1503 : Certificate 15 105 := .bad {3,4,13}
private def c1504 : Certificate 15 105 := .bad {3,4,13}
private def c1505 : Certificate 15 105 := .split 13 c1502 c1503 c1504
private def c1506 : Certificate 15 105 := .split 7 c1476 c1477 c1505
private def c1507 : Certificate 15 105 := .split 4 c1456 c1475 c1506
private def c1508 : Certificate 15 105 := .split 6 c1436 c1437 c1507
private def c1509 : Certificate 15 105 := .split 3 c1356 c1435 c1508
private def c1510 : Certificate 15 105 := .bad {0,2,11}
private def c1511 : Certificate 15 105 := .bad {0,2,11}
private def c1512 : Certificate 15 105 := .split 11 c1509 c1510 c1511
private def c1513 : Certificate 15 105 := .split 2 c1240 c1283 c1512
private def c1514 : Certificate 15 105 := .bad {0,1,10}
private def c1515 : Certificate 15 105 := .bad {0,1,10}
private def c1516 : Certificate 15 105 := .split 10 c1513 c1514 c1515
private def c1517 : Certificate 15 105 := .split 1 c1094 c1197 c1516
private def c1518 : Certificate 15 105 := .split 0 c495 c991 c1517

def SixHole12Certificate : Certificate 15 105 := c1518

private def p1518 : Fin 15 → Option (Fin 3) := fun _ => none
private def p495 : Fin 15 → Option (Fin 3) := Function.update p1518 0 (some 0)
private def p282 : Fin 15 → Option (Fin 3) := Function.update p495 1 (some 0)
private def p279 : Fin 15 → Option (Fin 3) := Function.update p282 3 (some 0)
private def p192 : Fin 15 → Option (Fin 3) := Function.update p279 2 (some 0)
private def p189 : Fin 15 → Option (Fin 3) := Function.update p192 4 (some 0)
private def p186 : Fin 15 → Option (Fin 3) := Function.update p189 5 (some 0)
private def p63 : Fin 15 → Option (Fin 3) := Function.update p186 6 (some 0)
private def p60 : Fin 15 → Option (Fin 3) := Function.update p63 10 (some 0)
private def p27 : Fin 15 → Option (Fin 3) := Function.update p60 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkCertificateUsing sixRows domain allow p27 c27 = true := by
  decide +kernel

private def p43 : Fin 15 → Option (Fin 3) := Function.update p60 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkCertificateUsing sixRows domain allow p43 c43 = true := by
  decide +kernel

private def p59 : Fin 15 → Option (Fin 3) := Function.update p60 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked59 : checkCertificateUsing sixRows domain allow p59 c59 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked60 : checkCertificateUsing sixRows domain allow p60 c60 = true := by
  change (checkCertificateUsing sixRows domain allow p27 c27 && checkCertificateUsing sixRows domain allow p43 c43 && checkCertificateUsing sixRows domain allow p59 c59) = true
  simp only [checked27, checked43, checked59] <;> rfl

private def p61 : Fin 15 → Option (Fin 3) := Function.update p63 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked61 : checkCertificateUsing sixRows domain allow p61 c61 = true := by
  decide +kernel

private def p62 : Fin 15 → Option (Fin 3) := Function.update p63 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked62 : checkCertificateUsing sixRows domain allow p62 c62 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked63 : checkCertificateUsing sixRows domain allow p63 c63 = true := by
  change (checkCertificateUsing sixRows domain allow p60 c60 && checkCertificateUsing sixRows domain allow p61 c61 && checkCertificateUsing sixRows domain allow p62 c62) = true
  simp only [checked60, checked61, checked62] <;> rfl

private def p121 : Fin 15 → Option (Fin 3) := Function.update p186 6 (some 1)
private def p64 : Fin 15 → Option (Fin 3) := Function.update p121 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked64 : checkCertificateUsing sixRows domain allow p64 c64 = true := by
  decide +kernel

private def p119 : Fin 15 → Option (Fin 3) := Function.update p121 10 (some 1)
private def p80 : Fin 15 → Option (Fin 3) := Function.update p119 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked80 : checkCertificateUsing sixRows domain allow p80 c80 = true := by
  decide +kernel

private def p102 : Fin 15 → Option (Fin 3) := Function.update p119 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked102 : checkCertificateUsing sixRows domain allow p102 c102 = true := by
  decide +kernel

private def p118 : Fin 15 → Option (Fin 3) := Function.update p119 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked118 : checkCertificateUsing sixRows domain allow p118 c118 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked119 : checkCertificateUsing sixRows domain allow p119 c119 = true := by
  change (checkCertificateUsing sixRows domain allow p80 c80 && checkCertificateUsing sixRows domain allow p102 c102 && checkCertificateUsing sixRows domain allow p118 c118) = true
  simp only [checked80, checked102, checked118] <;> rfl

private def p120 : Fin 15 → Option (Fin 3) := Function.update p121 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked120 : checkCertificateUsing sixRows domain allow p120 c120 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked121 : checkCertificateUsing sixRows domain allow p121 c121 = true := by
  change (checkCertificateUsing sixRows domain allow p64 c64 && checkCertificateUsing sixRows domain allow p119 c119 && checkCertificateUsing sixRows domain allow p120 c120) = true
  simp only [checked64, checked119, checked120] <;> rfl

private def p185 : Fin 15 → Option (Fin 3) := Function.update p186 6 (some 2)
private def p122 : Fin 15 → Option (Fin 3) := Function.update p185 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked122 : checkCertificateUsing sixRows domain allow p122 c122 = true := by
  decide +kernel

private def p123 : Fin 15 → Option (Fin 3) := Function.update p185 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked123 : checkCertificateUsing sixRows domain allow p123 c123 = true := by
  decide +kernel

private def p184 : Fin 15 → Option (Fin 3) := Function.update p185 10 (some 2)
private def p139 : Fin 15 → Option (Fin 3) := Function.update p184 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked139 : checkCertificateUsing sixRows domain allow p139 c139 = true := by
  decide +kernel

private def p155 : Fin 15 → Option (Fin 3) := Function.update p184 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked155 : checkCertificateUsing sixRows domain allow p155 c155 = true := by
  decide +kernel

private def p183 : Fin 15 → Option (Fin 3) := Function.update p184 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked183 : checkCertificateUsing sixRows domain allow p183 c183 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked184 : checkCertificateUsing sixRows domain allow p184 c184 = true := by
  change (checkCertificateUsing sixRows domain allow p139 c139 && checkCertificateUsing sixRows domain allow p155 c155 && checkCertificateUsing sixRows domain allow p183 c183) = true
  simp only [checked139, checked155, checked183] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked185 : checkCertificateUsing sixRows domain allow p185 c185 = true := by
  change (checkCertificateUsing sixRows domain allow p122 c122 && checkCertificateUsing sixRows domain allow p123 c123 && checkCertificateUsing sixRows domain allow p184 c184) = true
  simp only [checked122, checked123, checked184] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked186 : checkCertificateUsing sixRows domain allow p186 c186 = true := by
  change (checkCertificateUsing sixRows domain allow p63 c63 && checkCertificateUsing sixRows domain allow p121 c121 && checkCertificateUsing sixRows domain allow p185 c185) = true
  simp only [checked63, checked121, checked185] <;> rfl

private def p187 : Fin 15 → Option (Fin 3) := Function.update p189 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked187 : checkCertificateUsing sixRows domain allow p187 c187 = true := by
  decide +kernel

private def p188 : Fin 15 → Option (Fin 3) := Function.update p189 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked188 : checkCertificateUsing sixRows domain allow p188 c188 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked189 : checkCertificateUsing sixRows domain allow p189 c189 = true := by
  change (checkCertificateUsing sixRows domain allow p186 c186 && checkCertificateUsing sixRows domain allow p187 c187 && checkCertificateUsing sixRows domain allow p188 c188) = true
  simp only [checked186, checked187, checked188] <;> rfl

private def p190 : Fin 15 → Option (Fin 3) := Function.update p192 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked190 : checkCertificateUsing sixRows domain allow p190 c190 = true := by
  decide +kernel

private def p191 : Fin 15 → Option (Fin 3) := Function.update p192 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked191 : checkCertificateUsing sixRows domain allow p191 c191 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked192 : checkCertificateUsing sixRows domain allow p192 c192 = true := by
  change (checkCertificateUsing sixRows domain allow p189 c189 && checkCertificateUsing sixRows domain allow p190 c190 && checkCertificateUsing sixRows domain allow p191 c191) = true
  simp only [checked189, checked190, checked191] <;> rfl

private def p235 : Fin 15 → Option (Fin 3) := Function.update p279 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked235 : checkCertificateUsing sixRows domain allow p235 c235 = true := by
  decide +kernel

private def p278 : Fin 15 → Option (Fin 3) := Function.update p279 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked278 : checkCertificateUsing sixRows domain allow p278 c278 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked279 : checkCertificateUsing sixRows domain allow p279 c279 = true := by
  change (checkCertificateUsing sixRows domain allow p192 c192 && checkCertificateUsing sixRows domain allow p235 c235 && checkCertificateUsing sixRows domain allow p278 c278) = true
  simp only [checked192, checked235, checked278] <;> rfl

private def p280 : Fin 15 → Option (Fin 3) := Function.update p282 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked280 : checkCertificateUsing sixRows domain allow p280 c280 = true := by
  decide +kernel

private def p281 : Fin 15 → Option (Fin 3) := Function.update p282 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked281 : checkCertificateUsing sixRows domain allow p281 c281 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked282 : checkCertificateUsing sixRows domain allow p282 c282 = true := by
  change (checkCertificateUsing sixRows domain allow p279 c279 && checkCertificateUsing sixRows domain allow p280 c280 && checkCertificateUsing sixRows domain allow p281 c281) = true
  simp only [checked279, checked280, checked281] <;> rfl

private def p385 : Fin 15 → Option (Fin 3) := Function.update p495 1 (some 1)
private def p283 : Fin 15 → Option (Fin 3) := Function.update p385 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked283 : checkCertificateUsing sixRows domain allow p283 c283 = true := by
  decide +kernel

private def p383 : Fin 15 → Option (Fin 3) := Function.update p385 3 (some 1)
private def p284 : Fin 15 → Option (Fin 3) := Function.update p383 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked284 : checkCertificateUsing sixRows domain allow p284 c284 = true := by
  decide +kernel

private def p285 : Fin 15 → Option (Fin 3) := Function.update p383 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked285 : checkCertificateUsing sixRows domain allow p285 c285 = true := by
  decide +kernel

private def p382 : Fin 15 → Option (Fin 3) := Function.update p383 6 (some 2)
private def p286 : Fin 15 → Option (Fin 3) := Function.update p382 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked286 : checkCertificateUsing sixRows domain allow p286 c286 = true := by
  decide +kernel

private def p287 : Fin 15 → Option (Fin 3) := Function.update p382 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked287 : checkCertificateUsing sixRows domain allow p287 c287 = true := by
  decide +kernel

private def p381 : Fin 15 → Option (Fin 3) := Function.update p382 10 (some 2)
private def p324 : Fin 15 → Option (Fin 3) := Function.update p381 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked324 : checkCertificateUsing sixRows domain allow p324 c324 = true := by
  decide +kernel

private def p355 : Fin 15 → Option (Fin 3) := Function.update p381 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked355 : checkCertificateUsing sixRows domain allow p355 c355 = true := by
  decide +kernel

private def p380 : Fin 15 → Option (Fin 3) := Function.update p381 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked380 : checkCertificateUsing sixRows domain allow p380 c380 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked381 : checkCertificateUsing sixRows domain allow p381 c381 = true := by
  change (checkCertificateUsing sixRows domain allow p324 c324 && checkCertificateUsing sixRows domain allow p355 c355 && checkCertificateUsing sixRows domain allow p380 c380) = true
  simp only [checked324, checked355, checked380] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked382 : checkCertificateUsing sixRows domain allow p382 c382 = true := by
  change (checkCertificateUsing sixRows domain allow p286 c286 && checkCertificateUsing sixRows domain allow p287 c287 && checkCertificateUsing sixRows domain allow p381 c381) = true
  simp only [checked286, checked287, checked381] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked383 : checkCertificateUsing sixRows domain allow p383 c383 = true := by
  change (checkCertificateUsing sixRows domain allow p284 c284 && checkCertificateUsing sixRows domain allow p285 c285 && checkCertificateUsing sixRows domain allow p382 c382) = true
  simp only [checked284, checked285, checked382] <;> rfl

private def p384 : Fin 15 → Option (Fin 3) := Function.update p385 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked384 : checkCertificateUsing sixRows domain allow p384 c384 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked385 : checkCertificateUsing sixRows domain allow p385 c385 = true := by
  change (checkCertificateUsing sixRows domain allow p283 c283 && checkCertificateUsing sixRows domain allow p383 c383 && checkCertificateUsing sixRows domain allow p384 c384) = true
  simp only [checked283, checked383, checked384] <;> rfl

private def p494 : Fin 15 → Option (Fin 3) := Function.update p495 1 (some 2)
private def p386 : Fin 15 → Option (Fin 3) := Function.update p494 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked386 : checkCertificateUsing sixRows domain allow p386 c386 = true := by
  decide +kernel

private def p387 : Fin 15 → Option (Fin 3) := Function.update p494 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked387 : checkCertificateUsing sixRows domain allow p387 c387 = true := by
  decide +kernel

private def p493 : Fin 15 → Option (Fin 3) := Function.update p494 3 (some 2)
private def p388 : Fin 15 → Option (Fin 3) := Function.update p493 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked388 : checkCertificateUsing sixRows domain allow p388 c388 = true := by
  decide +kernel

private def p389 : Fin 15 → Option (Fin 3) := Function.update p493 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked389 : checkCertificateUsing sixRows domain allow p389 c389 = true := by
  decide +kernel

private def p492 : Fin 15 → Option (Fin 3) := Function.update p493 6 (some 2)
private def p390 : Fin 15 → Option (Fin 3) := Function.update p492 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked390 : checkCertificateUsing sixRows domain allow p390 c390 = true := by
  decide +kernel

private def p391 : Fin 15 → Option (Fin 3) := Function.update p492 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked391 : checkCertificateUsing sixRows domain allow p391 c391 = true := by
  decide +kernel

private def p491 : Fin 15 → Option (Fin 3) := Function.update p492 10 (some 2)
private def p428 : Fin 15 → Option (Fin 3) := Function.update p491 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked428 : checkCertificateUsing sixRows domain allow p428 c428 = true := by
  decide +kernel

private def p453 : Fin 15 → Option (Fin 3) := Function.update p491 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked453 : checkCertificateUsing sixRows domain allow p453 c453 = true := by
  decide +kernel

private def p490 : Fin 15 → Option (Fin 3) := Function.update p491 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked490 : checkCertificateUsing sixRows domain allow p490 c490 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked491 : checkCertificateUsing sixRows domain allow p491 c491 = true := by
  change (checkCertificateUsing sixRows domain allow p428 c428 && checkCertificateUsing sixRows domain allow p453 c453 && checkCertificateUsing sixRows domain allow p490 c490) = true
  simp only [checked428, checked453, checked490] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked492 : checkCertificateUsing sixRows domain allow p492 c492 = true := by
  change (checkCertificateUsing sixRows domain allow p390 c390 && checkCertificateUsing sixRows domain allow p391 c391 && checkCertificateUsing sixRows domain allow p491 c491) = true
  simp only [checked390, checked391, checked491] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked493 : checkCertificateUsing sixRows domain allow p493 c493 = true := by
  change (checkCertificateUsing sixRows domain allow p388 c388 && checkCertificateUsing sixRows domain allow p389 c389 && checkCertificateUsing sixRows domain allow p492 c492) = true
  simp only [checked388, checked389, checked492] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked494 : checkCertificateUsing sixRows domain allow p494 c494 = true := by
  change (checkCertificateUsing sixRows domain allow p386 c386 && checkCertificateUsing sixRows domain allow p387 c387 && checkCertificateUsing sixRows domain allow p493 c493) = true
  simp only [checked386, checked387, checked493] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked495 : checkCertificateUsing sixRows domain allow p495 c495 = true := by
  change (checkCertificateUsing sixRows domain allow p282 c282 && checkCertificateUsing sixRows domain allow p385 c385 && checkCertificateUsing sixRows domain allow p494 c494) = true
  simp only [checked282, checked385, checked494] <;> rfl

private def p991 : Fin 15 → Option (Fin 3) := Function.update p1518 0 (some 1)
private def p598 : Fin 15 → Option (Fin 3) := Function.update p991 1 (some 0)
private def p496 : Fin 15 → Option (Fin 3) := Function.update p598 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked496 : checkCertificateUsing sixRows domain allow p496 c496 = true := by
  decide +kernel

private def p497 : Fin 15 → Option (Fin 3) := Function.update p598 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked497 : checkCertificateUsing sixRows domain allow p497 c497 = true := by
  decide +kernel

private def p597 : Fin 15 → Option (Fin 3) := Function.update p598 3 (some 2)
private def p498 : Fin 15 → Option (Fin 3) := Function.update p597 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked498 : checkCertificateUsing sixRows domain allow p498 c498 = true := by
  decide +kernel

private def p595 : Fin 15 → Option (Fin 3) := Function.update p597 6 (some 1)
private def p499 : Fin 15 → Option (Fin 3) := Function.update p595 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked499 : checkCertificateUsing sixRows domain allow p499 c499 = true := by
  decide +kernel

private def p593 : Fin 15 → Option (Fin 3) := Function.update p595 10 (some 1)
private def p530 : Fin 15 → Option (Fin 3) := Function.update p593 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked530 : checkCertificateUsing sixRows domain allow p530 c530 = true := by
  decide +kernel

private def p567 : Fin 15 → Option (Fin 3) := Function.update p593 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked567 : checkCertificateUsing sixRows domain allow p567 c567 = true := by
  decide +kernel

private def p592 : Fin 15 → Option (Fin 3) := Function.update p593 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked592 : checkCertificateUsing sixRows domain allow p592 c592 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked593 : checkCertificateUsing sixRows domain allow p593 c593 = true := by
  change (checkCertificateUsing sixRows domain allow p530 c530 && checkCertificateUsing sixRows domain allow p567 c567 && checkCertificateUsing sixRows domain allow p592 c592) = true
  simp only [checked530, checked567, checked592] <;> rfl

private def p594 : Fin 15 → Option (Fin 3) := Function.update p595 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked594 : checkCertificateUsing sixRows domain allow p594 c594 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked595 : checkCertificateUsing sixRows domain allow p595 c595 = true := by
  change (checkCertificateUsing sixRows domain allow p499 c499 && checkCertificateUsing sixRows domain allow p593 c593 && checkCertificateUsing sixRows domain allow p594 c594) = true
  simp only [checked499, checked593, checked594] <;> rfl

private def p596 : Fin 15 → Option (Fin 3) := Function.update p597 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked596 : checkCertificateUsing sixRows domain allow p596 c596 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked597 : checkCertificateUsing sixRows domain allow p597 c597 = true := by
  change (checkCertificateUsing sixRows domain allow p498 c498 && checkCertificateUsing sixRows domain allow p595 c595 && checkCertificateUsing sixRows domain allow p596 c596) = true
  simp only [checked498, checked595, checked596] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked598 : checkCertificateUsing sixRows domain allow p598 c598 = true := by
  change (checkCertificateUsing sixRows domain allow p496 c496 && checkCertificateUsing sixRows domain allow p497 c497 && checkCertificateUsing sixRows domain allow p597 c597) = true
  simp only [checked496, checked497, checked597] <;> rfl

private def p881 : Fin 15 → Option (Fin 3) := Function.update p991 1 (some 1)
private def p878 : Fin 15 → Option (Fin 3) := Function.update p881 6 (some 0)
private def p641 : Fin 15 → Option (Fin 3) := Function.update p878 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked641 : checkCertificateUsing sixRows domain allow p641 c641 = true := by
  decide +kernel

private def p834 : Fin 15 → Option (Fin 3) := Function.update p878 2 (some 1)
private def p831 : Fin 15 → Option (Fin 3) := Function.update p834 7 (some 0)
private def p828 : Fin 15 → Option (Fin 3) := Function.update p831 8 (some 0)
private def p705 : Fin 15 → Option (Fin 3) := Function.update p828 3 (some 0)
private def p702 : Fin 15 → Option (Fin 3) := Function.update p705 10 (some 0)
private def p669 : Fin 15 → Option (Fin 3) := Function.update p702 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked669 : checkCertificateUsing sixRows domain allow p669 c669 = true := by
  decide +kernel

private def p685 : Fin 15 → Option (Fin 3) := Function.update p702 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked685 : checkCertificateUsing sixRows domain allow p685 c685 = true := by
  decide +kernel

private def p701 : Fin 15 → Option (Fin 3) := Function.update p702 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked701 : checkCertificateUsing sixRows domain allow p701 c701 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked702 : checkCertificateUsing sixRows domain allow p702 c702 = true := by
  change (checkCertificateUsing sixRows domain allow p669 c669 && checkCertificateUsing sixRows domain allow p685 c685 && checkCertificateUsing sixRows domain allow p701 c701) = true
  simp only [checked669, checked685, checked701] <;> rfl

private def p703 : Fin 15 → Option (Fin 3) := Function.update p705 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked703 : checkCertificateUsing sixRows domain allow p703 c703 = true := by
  decide +kernel

private def p704 : Fin 15 → Option (Fin 3) := Function.update p705 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked704 : checkCertificateUsing sixRows domain allow p704 c704 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked705 : checkCertificateUsing sixRows domain allow p705 c705 = true := by
  change (checkCertificateUsing sixRows domain allow p702 c702 && checkCertificateUsing sixRows domain allow p703 c703 && checkCertificateUsing sixRows domain allow p704 c704) = true
  simp only [checked702, checked703, checked704] <;> rfl

private def p763 : Fin 15 → Option (Fin 3) := Function.update p828 3 (some 1)
private def p706 : Fin 15 → Option (Fin 3) := Function.update p763 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked706 : checkCertificateUsing sixRows domain allow p706 c706 = true := by
  decide +kernel

private def p707 : Fin 15 → Option (Fin 3) := Function.update p763 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked707 : checkCertificateUsing sixRows domain allow p707 c707 = true := by
  decide +kernel

private def p762 : Fin 15 → Option (Fin 3) := Function.update p763 10 (some 2)
private def p723 : Fin 15 → Option (Fin 3) := Function.update p762 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked723 : checkCertificateUsing sixRows domain allow p723 c723 = true := by
  decide +kernel

private def p745 : Fin 15 → Option (Fin 3) := Function.update p762 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked745 : checkCertificateUsing sixRows domain allow p745 c745 = true := by
  decide +kernel

private def p761 : Fin 15 → Option (Fin 3) := Function.update p762 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked761 : checkCertificateUsing sixRows domain allow p761 c761 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked762 : checkCertificateUsing sixRows domain allow p762 c762 = true := by
  change (checkCertificateUsing sixRows domain allow p723 c723 && checkCertificateUsing sixRows domain allow p745 c745 && checkCertificateUsing sixRows domain allow p761 c761) = true
  simp only [checked723, checked745, checked761] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked763 : checkCertificateUsing sixRows domain allow p763 c763 = true := by
  change (checkCertificateUsing sixRows domain allow p706 c706 && checkCertificateUsing sixRows domain allow p707 c707 && checkCertificateUsing sixRows domain allow p762 c762) = true
  simp only [checked706, checked707, checked762] <;> rfl

private def p827 : Fin 15 → Option (Fin 3) := Function.update p828 3 (some 2)
private def p764 : Fin 15 → Option (Fin 3) := Function.update p827 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked764 : checkCertificateUsing sixRows domain allow p764 c764 = true := by
  decide +kernel

private def p825 : Fin 15 → Option (Fin 3) := Function.update p827 10 (some 1)
private def p780 : Fin 15 → Option (Fin 3) := Function.update p825 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked780 : checkCertificateUsing sixRows domain allow p780 c780 = true := by
  decide +kernel

private def p796 : Fin 15 → Option (Fin 3) := Function.update p825 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked796 : checkCertificateUsing sixRows domain allow p796 c796 = true := by
  decide +kernel

private def p824 : Fin 15 → Option (Fin 3) := Function.update p825 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked824 : checkCertificateUsing sixRows domain allow p824 c824 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked825 : checkCertificateUsing sixRows domain allow p825 c825 = true := by
  change (checkCertificateUsing sixRows domain allow p780 c780 && checkCertificateUsing sixRows domain allow p796 c796 && checkCertificateUsing sixRows domain allow p824 c824) = true
  simp only [checked780, checked796, checked824] <;> rfl

private def p826 : Fin 15 → Option (Fin 3) := Function.update p827 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked826 : checkCertificateUsing sixRows domain allow p826 c826 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked827 : checkCertificateUsing sixRows domain allow p827 c827 = true := by
  change (checkCertificateUsing sixRows domain allow p764 c764 && checkCertificateUsing sixRows domain allow p825 c825 && checkCertificateUsing sixRows domain allow p826 c826) = true
  simp only [checked764, checked825, checked826] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked828 : checkCertificateUsing sixRows domain allow p828 c828 = true := by
  change (checkCertificateUsing sixRows domain allow p705 c705 && checkCertificateUsing sixRows domain allow p763 c763 && checkCertificateUsing sixRows domain allow p827 c827) = true
  simp only [checked705, checked763, checked827] <;> rfl

private def p829 : Fin 15 → Option (Fin 3) := Function.update p831 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked829 : checkCertificateUsing sixRows domain allow p829 c829 = true := by
  decide +kernel

private def p830 : Fin 15 → Option (Fin 3) := Function.update p831 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked830 : checkCertificateUsing sixRows domain allow p830 c830 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked831 : checkCertificateUsing sixRows domain allow p831 c831 = true := by
  change (checkCertificateUsing sixRows domain allow p828 c828 && checkCertificateUsing sixRows domain allow p829 c829 && checkCertificateUsing sixRows domain allow p830 c830) = true
  simp only [checked828, checked829, checked830] <;> rfl

private def p832 : Fin 15 → Option (Fin 3) := Function.update p834 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked832 : checkCertificateUsing sixRows domain allow p832 c832 = true := by
  decide +kernel

private def p833 : Fin 15 → Option (Fin 3) := Function.update p834 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked833 : checkCertificateUsing sixRows domain allow p833 c833 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked834 : checkCertificateUsing sixRows domain allow p834 c834 = true := by
  change (checkCertificateUsing sixRows domain allow p831 c831 && checkCertificateUsing sixRows domain allow p832 c832 && checkCertificateUsing sixRows domain allow p833 c833) = true
  simp only [checked831, checked832, checked833] <;> rfl

private def p877 : Fin 15 → Option (Fin 3) := Function.update p878 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked877 : checkCertificateUsing sixRows domain allow p877 c877 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked878 : checkCertificateUsing sixRows domain allow p878 c878 = true := by
  change (checkCertificateUsing sixRows domain allow p641 c641 && checkCertificateUsing sixRows domain allow p834 c834 && checkCertificateUsing sixRows domain allow p877 c877) = true
  simp only [checked641, checked834, checked877] <;> rfl

private def p879 : Fin 15 → Option (Fin 3) := Function.update p881 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked879 : checkCertificateUsing sixRows domain allow p879 c879 = true := by
  decide +kernel

private def p880 : Fin 15 → Option (Fin 3) := Function.update p881 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked880 : checkCertificateUsing sixRows domain allow p880 c880 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked881 : checkCertificateUsing sixRows domain allow p881 c881 = true := by
  change (checkCertificateUsing sixRows domain allow p878 c878 && checkCertificateUsing sixRows domain allow p879 c879 && checkCertificateUsing sixRows domain allow p880 c880) = true
  simp only [checked878, checked879, checked880] <;> rfl

private def p990 : Fin 15 → Option (Fin 3) := Function.update p991 1 (some 2)
private def p882 : Fin 15 → Option (Fin 3) := Function.update p990 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked882 : checkCertificateUsing sixRows domain allow p882 c882 = true := by
  decide +kernel

private def p883 : Fin 15 → Option (Fin 3) := Function.update p990 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked883 : checkCertificateUsing sixRows domain allow p883 c883 = true := by
  decide +kernel

private def p989 : Fin 15 → Option (Fin 3) := Function.update p990 3 (some 2)
private def p884 : Fin 15 → Option (Fin 3) := Function.update p989 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked884 : checkCertificateUsing sixRows domain allow p884 c884 = true := by
  decide +kernel

private def p885 : Fin 15 → Option (Fin 3) := Function.update p989 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked885 : checkCertificateUsing sixRows domain allow p885 c885 = true := by
  decide +kernel

private def p988 : Fin 15 → Option (Fin 3) := Function.update p989 6 (some 2)
private def p886 : Fin 15 → Option (Fin 3) := Function.update p988 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked886 : checkCertificateUsing sixRows domain allow p886 c886 = true := by
  decide +kernel

private def p986 : Fin 15 → Option (Fin 3) := Function.update p988 10 (some 1)
private def p911 : Fin 15 → Option (Fin 3) := Function.update p986 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked911 : checkCertificateUsing sixRows domain allow p911 c911 = true := by
  decide +kernel

private def p948 : Fin 15 → Option (Fin 3) := Function.update p986 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked948 : checkCertificateUsing sixRows domain allow p948 c948 = true := by
  decide +kernel

private def p985 : Fin 15 → Option (Fin 3) := Function.update p986 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked985 : checkCertificateUsing sixRows domain allow p985 c985 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked986 : checkCertificateUsing sixRows domain allow p986 c986 = true := by
  change (checkCertificateUsing sixRows domain allow p911 c911 && checkCertificateUsing sixRows domain allow p948 c948 && checkCertificateUsing sixRows domain allow p985 c985) = true
  simp only [checked911, checked948, checked985] <;> rfl

private def p987 : Fin 15 → Option (Fin 3) := Function.update p988 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked987 : checkCertificateUsing sixRows domain allow p987 c987 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked988 : checkCertificateUsing sixRows domain allow p988 c988 = true := by
  change (checkCertificateUsing sixRows domain allow p886 c886 && checkCertificateUsing sixRows domain allow p986 c986 && checkCertificateUsing sixRows domain allow p987 c987) = true
  simp only [checked886, checked986, checked987] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked989 : checkCertificateUsing sixRows domain allow p989 c989 = true := by
  change (checkCertificateUsing sixRows domain allow p884 c884 && checkCertificateUsing sixRows domain allow p885 c885 && checkCertificateUsing sixRows domain allow p988 c988) = true
  simp only [checked884, checked885, checked988] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked990 : checkCertificateUsing sixRows domain allow p990 c990 = true := by
  change (checkCertificateUsing sixRows domain allow p882 c882 && checkCertificateUsing sixRows domain allow p883 c883 && checkCertificateUsing sixRows domain allow p989 c989) = true
  simp only [checked882, checked883, checked989] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked991 : checkCertificateUsing sixRows domain allow p991 c991 = true := by
  change (checkCertificateUsing sixRows domain allow p598 c598 && checkCertificateUsing sixRows domain allow p881 c881 && checkCertificateUsing sixRows domain allow p990 c990) = true
  simp only [checked598, checked881, checked990] <;> rfl

private def p1517 : Fin 15 → Option (Fin 3) := Function.update p1518 0 (some 2)
private def p1094 : Fin 15 → Option (Fin 3) := Function.update p1517 1 (some 0)
private def p992 : Fin 15 → Option (Fin 3) := Function.update p1094 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked992 : checkCertificateUsing sixRows domain allow p992 c992 = true := by
  decide +kernel

private def p1092 : Fin 15 → Option (Fin 3) := Function.update p1094 3 (some 1)
private def p993 : Fin 15 → Option (Fin 3) := Function.update p1092 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked993 : checkCertificateUsing sixRows domain allow p993 c993 = true := by
  decide +kernel

private def p1090 : Fin 15 → Option (Fin 3) := Function.update p1092 6 (some 1)
private def p994 : Fin 15 → Option (Fin 3) := Function.update p1090 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked994 : checkCertificateUsing sixRows domain allow p994 c994 = true := by
  decide +kernel

private def p1088 : Fin 15 → Option (Fin 3) := Function.update p1090 10 (some 1)
private def p1025 : Fin 15 → Option (Fin 3) := Function.update p1088 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1025 : checkCertificateUsing sixRows domain allow p1025 c1025 = true := by
  decide +kernel

private def p1050 : Fin 15 → Option (Fin 3) := Function.update p1088 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1050 : checkCertificateUsing sixRows domain allow p1050 c1050 = true := by
  decide +kernel

private def p1087 : Fin 15 → Option (Fin 3) := Function.update p1088 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1087 : checkCertificateUsing sixRows domain allow p1087 c1087 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1088 : checkCertificateUsing sixRows domain allow p1088 c1088 = true := by
  change (checkCertificateUsing sixRows domain allow p1025 c1025 && checkCertificateUsing sixRows domain allow p1050 c1050 && checkCertificateUsing sixRows domain allow p1087 c1087) = true
  simp only [checked1025, checked1050, checked1087] <;> rfl

private def p1089 : Fin 15 → Option (Fin 3) := Function.update p1090 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1089 : checkCertificateUsing sixRows domain allow p1089 c1089 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1090 : checkCertificateUsing sixRows domain allow p1090 c1090 = true := by
  change (checkCertificateUsing sixRows domain allow p994 c994 && checkCertificateUsing sixRows domain allow p1088 c1088 && checkCertificateUsing sixRows domain allow p1089 c1089) = true
  simp only [checked994, checked1088, checked1089] <;> rfl

private def p1091 : Fin 15 → Option (Fin 3) := Function.update p1092 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1091 : checkCertificateUsing sixRows domain allow p1091 c1091 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1092 : checkCertificateUsing sixRows domain allow p1092 c1092 = true := by
  change (checkCertificateUsing sixRows domain allow p993 c993 && checkCertificateUsing sixRows domain allow p1090 c1090 && checkCertificateUsing sixRows domain allow p1091 c1091) = true
  simp only [checked993, checked1090, checked1091] <;> rfl

private def p1093 : Fin 15 → Option (Fin 3) := Function.update p1094 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1093 : checkCertificateUsing sixRows domain allow p1093 c1093 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1094 : checkCertificateUsing sixRows domain allow p1094 c1094 = true := by
  change (checkCertificateUsing sixRows domain allow p992 c992 && checkCertificateUsing sixRows domain allow p1092 c1092 && checkCertificateUsing sixRows domain allow p1093 c1093) = true
  simp only [checked992, checked1092, checked1093] <;> rfl

private def p1197 : Fin 15 → Option (Fin 3) := Function.update p1517 1 (some 1)
private def p1095 : Fin 15 → Option (Fin 3) := Function.update p1197 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1095 : checkCertificateUsing sixRows domain allow p1095 c1095 = true := by
  decide +kernel

private def p1195 : Fin 15 → Option (Fin 3) := Function.update p1197 3 (some 1)
private def p1096 : Fin 15 → Option (Fin 3) := Function.update p1195 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1096 : checkCertificateUsing sixRows domain allow p1096 c1096 = true := by
  decide +kernel

private def p1193 : Fin 15 → Option (Fin 3) := Function.update p1195 6 (some 1)
private def p1097 : Fin 15 → Option (Fin 3) := Function.update p1193 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1097 : checkCertificateUsing sixRows domain allow p1097 c1097 = true := by
  decide +kernel

private def p1098 : Fin 15 → Option (Fin 3) := Function.update p1193 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1098 : checkCertificateUsing sixRows domain allow p1098 c1098 = true := by
  decide +kernel

private def p1192 : Fin 15 → Option (Fin 3) := Function.update p1193 10 (some 2)
private def p1123 : Fin 15 → Option (Fin 3) := Function.update p1192 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1123 : checkCertificateUsing sixRows domain allow p1123 c1123 = true := by
  decide +kernel

private def p1154 : Fin 15 → Option (Fin 3) := Function.update p1192 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1154 : checkCertificateUsing sixRows domain allow p1154 c1154 = true := by
  decide +kernel

private def p1191 : Fin 15 → Option (Fin 3) := Function.update p1192 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1191 : checkCertificateUsing sixRows domain allow p1191 c1191 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1192 : checkCertificateUsing sixRows domain allow p1192 c1192 = true := by
  change (checkCertificateUsing sixRows domain allow p1123 c1123 && checkCertificateUsing sixRows domain allow p1154 c1154 && checkCertificateUsing sixRows domain allow p1191 c1191) = true
  simp only [checked1123, checked1154, checked1191] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1193 : checkCertificateUsing sixRows domain allow p1193 c1193 = true := by
  change (checkCertificateUsing sixRows domain allow p1097 c1097 && checkCertificateUsing sixRows domain allow p1098 c1098 && checkCertificateUsing sixRows domain allow p1192 c1192) = true
  simp only [checked1097, checked1098, checked1192] <;> rfl

private def p1194 : Fin 15 → Option (Fin 3) := Function.update p1195 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1194 : checkCertificateUsing sixRows domain allow p1194 c1194 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1195 : checkCertificateUsing sixRows domain allow p1195 c1195 = true := by
  change (checkCertificateUsing sixRows domain allow p1096 c1096 && checkCertificateUsing sixRows domain allow p1193 c1193 && checkCertificateUsing sixRows domain allow p1194 c1194) = true
  simp only [checked1096, checked1193, checked1194] <;> rfl

private def p1196 : Fin 15 → Option (Fin 3) := Function.update p1197 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1196 : checkCertificateUsing sixRows domain allow p1196 c1196 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1197 : checkCertificateUsing sixRows domain allow p1197 c1197 = true := by
  change (checkCertificateUsing sixRows domain allow p1095 c1095 && checkCertificateUsing sixRows domain allow p1195 c1195 && checkCertificateUsing sixRows domain allow p1196 c1196) = true
  simp only [checked1095, checked1195, checked1196] <;> rfl

private def p1516 : Fin 15 → Option (Fin 3) := Function.update p1517 1 (some 2)
private def p1513 : Fin 15 → Option (Fin 3) := Function.update p1516 10 (some 0)
private def p1240 : Fin 15 → Option (Fin 3) := Function.update p1513 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1240 : checkCertificateUsing sixRows domain allow p1240 c1240 = true := by
  decide +kernel

private def p1283 : Fin 15 → Option (Fin 3) := Function.update p1513 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1283 : checkCertificateUsing sixRows domain allow p1283 c1283 = true := by
  decide +kernel

private def p1512 : Fin 15 → Option (Fin 3) := Function.update p1513 2 (some 2)
private def p1509 : Fin 15 → Option (Fin 3) := Function.update p1512 11 (some 0)
private def p1356 : Fin 15 → Option (Fin 3) := Function.update p1509 3 (some 0)
private def p1353 : Fin 15 → Option (Fin 3) := Function.update p1356 6 (some 0)
private def p1314 : Fin 15 → Option (Fin 3) := Function.update p1353 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1314 : checkCertificateUsing sixRows domain allow p1314 c1314 = true := by
  decide +kernel

private def p1333 : Fin 15 → Option (Fin 3) := Function.update p1353 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1333 : checkCertificateUsing sixRows domain allow p1333 c1333 = true := by
  decide +kernel

private def p1352 : Fin 15 → Option (Fin 3) := Function.update p1353 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1352 : checkCertificateUsing sixRows domain allow p1352 c1352 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1353 : checkCertificateUsing sixRows domain allow p1353 c1353 = true := by
  change (checkCertificateUsing sixRows domain allow p1314 c1314 && checkCertificateUsing sixRows domain allow p1333 c1333 && checkCertificateUsing sixRows domain allow p1352 c1352) = true
  simp only [checked1314, checked1333, checked1352] <;> rfl

private def p1354 : Fin 15 → Option (Fin 3) := Function.update p1356 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1354 : checkCertificateUsing sixRows domain allow p1354 c1354 = true := by
  decide +kernel

private def p1355 : Fin 15 → Option (Fin 3) := Function.update p1356 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1355 : checkCertificateUsing sixRows domain allow p1355 c1355 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1356 : checkCertificateUsing sixRows domain allow p1356 c1356 = true := by
  change (checkCertificateUsing sixRows domain allow p1353 c1353 && checkCertificateUsing sixRows domain allow p1354 c1354 && checkCertificateUsing sixRows domain allow p1355 c1355) = true
  simp only [checked1353, checked1354, checked1355] <;> rfl

private def p1435 : Fin 15 → Option (Fin 3) := Function.update p1509 3 (some 1)
private def p1357 : Fin 15 → Option (Fin 3) := Function.update p1435 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1357 : checkCertificateUsing sixRows domain allow p1357 c1357 = true := by
  decide +kernel

private def p1433 : Fin 15 → Option (Fin 3) := Function.update p1435 6 (some 1)
private def p1376 : Fin 15 → Option (Fin 3) := Function.update p1433 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1376 : checkCertificateUsing sixRows domain allow p1376 c1376 = true := by
  decide +kernel

private def p1413 : Fin 15 → Option (Fin 3) := Function.update p1433 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1413 : checkCertificateUsing sixRows domain allow p1413 c1413 = true := by
  decide +kernel

private def p1432 : Fin 15 → Option (Fin 3) := Function.update p1433 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1432 : checkCertificateUsing sixRows domain allow p1432 c1432 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1433 : checkCertificateUsing sixRows domain allow p1433 c1433 = true := by
  change (checkCertificateUsing sixRows domain allow p1376 c1376 && checkCertificateUsing sixRows domain allow p1413 c1413 && checkCertificateUsing sixRows domain allow p1432 c1432) = true
  simp only [checked1376, checked1413, checked1432] <;> rfl

private def p1434 : Fin 15 → Option (Fin 3) := Function.update p1435 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1434 : checkCertificateUsing sixRows domain allow p1434 c1434 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1435 : checkCertificateUsing sixRows domain allow p1435 c1435 = true := by
  change (checkCertificateUsing sixRows domain allow p1357 c1357 && checkCertificateUsing sixRows domain allow p1433 c1433 && checkCertificateUsing sixRows domain allow p1434 c1434) = true
  simp only [checked1357, checked1433, checked1434] <;> rfl

private def p1508 : Fin 15 → Option (Fin 3) := Function.update p1509 3 (some 2)
private def p1436 : Fin 15 → Option (Fin 3) := Function.update p1508 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1436 : checkCertificateUsing sixRows domain allow p1436 c1436 = true := by
  decide +kernel

private def p1437 : Fin 15 → Option (Fin 3) := Function.update p1508 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1437 : checkCertificateUsing sixRows domain allow p1437 c1437 = true := by
  decide +kernel

private def p1507 : Fin 15 → Option (Fin 3) := Function.update p1508 6 (some 2)
private def p1456 : Fin 15 → Option (Fin 3) := Function.update p1507 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1456 : checkCertificateUsing sixRows domain allow p1456 c1456 = true := by
  decide +kernel

private def p1475 : Fin 15 → Option (Fin 3) := Function.update p1507 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1475 : checkCertificateUsing sixRows domain allow p1475 c1475 = true := by
  decide +kernel

private def p1506 : Fin 15 → Option (Fin 3) := Function.update p1507 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1506 : checkCertificateUsing sixRows domain allow p1506 c1506 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1507 : checkCertificateUsing sixRows domain allow p1507 c1507 = true := by
  change (checkCertificateUsing sixRows domain allow p1456 c1456 && checkCertificateUsing sixRows domain allow p1475 c1475 && checkCertificateUsing sixRows domain allow p1506 c1506) = true
  simp only [checked1456, checked1475, checked1506] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1508 : checkCertificateUsing sixRows domain allow p1508 c1508 = true := by
  change (checkCertificateUsing sixRows domain allow p1436 c1436 && checkCertificateUsing sixRows domain allow p1437 c1437 && checkCertificateUsing sixRows domain allow p1507 c1507) = true
  simp only [checked1436, checked1437, checked1507] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1509 : checkCertificateUsing sixRows domain allow p1509 c1509 = true := by
  change (checkCertificateUsing sixRows domain allow p1356 c1356 && checkCertificateUsing sixRows domain allow p1435 c1435 && checkCertificateUsing sixRows domain allow p1508 c1508) = true
  simp only [checked1356, checked1435, checked1508] <;> rfl

private def p1510 : Fin 15 → Option (Fin 3) := Function.update p1512 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1510 : checkCertificateUsing sixRows domain allow p1510 c1510 = true := by
  decide +kernel

private def p1511 : Fin 15 → Option (Fin 3) := Function.update p1512 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1511 : checkCertificateUsing sixRows domain allow p1511 c1511 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1512 : checkCertificateUsing sixRows domain allow p1512 c1512 = true := by
  change (checkCertificateUsing sixRows domain allow p1509 c1509 && checkCertificateUsing sixRows domain allow p1510 c1510 && checkCertificateUsing sixRows domain allow p1511 c1511) = true
  simp only [checked1509, checked1510, checked1511] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1513 : checkCertificateUsing sixRows domain allow p1513 c1513 = true := by
  change (checkCertificateUsing sixRows domain allow p1240 c1240 && checkCertificateUsing sixRows domain allow p1283 c1283 && checkCertificateUsing sixRows domain allow p1512 c1512) = true
  simp only [checked1240, checked1283, checked1512] <;> rfl

private def p1514 : Fin 15 → Option (Fin 3) := Function.update p1516 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1514 : checkCertificateUsing sixRows domain allow p1514 c1514 = true := by
  decide +kernel

private def p1515 : Fin 15 → Option (Fin 3) := Function.update p1516 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1515 : checkCertificateUsing sixRows domain allow p1515 c1515 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1516 : checkCertificateUsing sixRows domain allow p1516 c1516 = true := by
  change (checkCertificateUsing sixRows domain allow p1513 c1513 && checkCertificateUsing sixRows domain allow p1514 c1514 && checkCertificateUsing sixRows domain allow p1515 c1515) = true
  simp only [checked1513, checked1514, checked1515] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1517 : checkCertificateUsing sixRows domain allow p1517 c1517 = true := by
  change (checkCertificateUsing sixRows domain allow p1094 c1094 && checkCertificateUsing sixRows domain allow p1197 c1197 && checkCertificateUsing sixRows domain allow p1516 c1516) = true
  simp only [checked1094, checked1197, checked1516] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1518 : checkCertificateUsing sixRows domain allow p1518 c1518 = true := by
  change (checkCertificateUsing sixRows domain allow p495 c495 && checkCertificateUsing sixRows domain allow p991 c991 && checkCertificateUsing sixRows domain allow p1517 c1517) = true
  simp only [checked495, checked991, checked1517] <;> rfl

theorem SixHole12_checked :
    checkCertificate sixRows {0,1,2,3,4,5,6,7,8,9,10,11,13,14} SixHole12Constraints
      (fun _ => none) SixHole12Certificate = true := by
  rw [SixHole12Constraints, checkCertificate_triples]
  exact checked1518

end LinearQuartets
