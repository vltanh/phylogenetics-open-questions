module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,2,3,4,5,6,7,8,10,11,12,13,14}
@[expose] def SixHole9Constraints : Finset (Finset (Fin 15)) := triples ({0,1,2,3,4,5,6,7,8,10,11,12,13,14} : Finset (Fin 15))
private def allow (S : Finset (Fin 15)) : Bool := decide (S ⊆ domain ∧ S.card = 3)

private def c0 : Certificate 15 105 := .leaf 52
private def c1 : Certificate 15 105 := .bad {10,13,14}
private def c2 : Certificate 15 105 := .bad {10,13,14}
private def c3 : Certificate 15 105 := .split 14 c0 c1 c2
private def c4 : Certificate 15 105 := .bad {10,13,14}
private def c5 : Certificate 15 105 := .leaf 67
private def c6 : Certificate 15 105 := .bad {10,13,14}
private def c7 : Certificate 15 105 := .split 14 c4 c5 c6
private def c8 : Certificate 15 105 := .bad {10,13,14}
private def c9 : Certificate 15 105 := .bad {10,13,14}
private def c10 : Certificate 15 105 := .leaf 28
private def c11 : Certificate 15 105 := .split 14 c8 c9 c10
private def c12 : Certificate 15 105 := .split 13 c3 c7 c11
private def c13 : Certificate 15 105 := .bad {1,8,12}
private def c14 : Certificate 15 105 := .bad {1,8,12}
private def c15 : Certificate 15 105 := .split 12 c12 c13 c14
private def c16 : Certificate 15 105 := .bad {0,7,11}
private def c17 : Certificate 15 105 := .bad {0,7,11}
private def c18 : Certificate 15 105 := .split 11 c15 c16 c17
private def c19 : Certificate 15 105 := .bad {6,7,8}
private def c20 : Certificate 15 105 := .bad {6,7,8}
private def c21 : Certificate 15 105 := .split 8 c18 c19 c20
private def c22 : Certificate 15 105 := .bad {6,7,8}
private def c23 : Certificate 15 105 := .bad {0,7,11}
private def c24 : Certificate 15 105 := .bad {1,8,12}
private def c25 : Certificate 15 105 := .bad {10,11,13}
private def c26 : Certificate 15 105 := .bad {10,11,13}
private def c27 : Certificate 15 105 := .bad {6,7,14}
private def c28 : Certificate 15 105 := .bad {6,7,14}
private def c29 : Certificate 15 105 := .leaf 78
private def c30 : Certificate 15 105 := .split 14 c27 c28 c29
private def c31 : Certificate 15 105 := .split 13 c25 c26 c30
private def c32 : Certificate 15 105 := .bad {1,8,12}
private def c33 : Certificate 15 105 := .split 12 c24 c31 c32
private def c34 : Certificate 15 105 := .bad {0,7,11}
private def c35 : Certificate 15 105 := .split 11 c23 c33 c34
private def c36 : Certificate 15 105 := .bad {6,7,8}
private def c37 : Certificate 15 105 := .split 8 c22 c35 c36
private def c38 : Certificate 15 105 := .bad {6,7,8}
private def c39 : Certificate 15 105 := .bad {6,7,8}
private def c40 : Certificate 15 105 := .bad {0,7,11}
private def c41 : Certificate 15 105 := .bad {0,7,11}
private def c42 : Certificate 15 105 := .bad {1,8,12}
private def c43 : Certificate 15 105 := .bad {1,8,12}
private def c44 : Certificate 15 105 := .bad {10,11,13}
private def c45 : Certificate 15 105 := .bad {10,11,13}
private def c46 : Certificate 15 105 := .bad {6,7,14}
private def c47 : Certificate 15 105 := .bad {6,7,14}
private def c48 : Certificate 15 105 := .leaf 15
private def c49 : Certificate 15 105 := .split 14 c46 c47 c48
private def c50 : Certificate 15 105 := .split 13 c44 c45 c49
private def c51 : Certificate 15 105 := .split 12 c42 c43 c50
private def c52 : Certificate 15 105 := .split 11 c40 c41 c51
private def c53 : Certificate 15 105 := .split 8 c38 c39 c52
private def c54 : Certificate 15 105 := .split 7 c21 c37 c53
private def c55 : Certificate 15 105 := .bad {0,6,10}
private def c56 : Certificate 15 105 := .bad {0,6,10}
private def c57 : Certificate 15 105 := .split 10 c54 c55 c56
private def c58 : Certificate 15 105 := .bad {0,6,10}
private def c59 : Certificate 15 105 := .bad {6,7,8}
private def c60 : Certificate 15 105 := .bad {6,7,8}
private def c61 : Certificate 15 105 := .bad {1,8,12}
private def c62 : Certificate 15 105 := .bad {1,8,12}
private def c63 : Certificate 15 105 := .bad {10,11,13}
private def c64 : Certificate 15 105 := .bad {6,7,14}
private def c65 : Certificate 15 105 := .leaf 63
private def c66 : Certificate 15 105 := .bad {6,7,14}
private def c67 : Certificate 15 105 := .split 14 c64 c65 c66
private def c68 : Certificate 15 105 := .bad {10,11,13}
private def c69 : Certificate 15 105 := .split 13 c63 c67 c68
private def c70 : Certificate 15 105 := .split 12 c61 c62 c69
private def c71 : Certificate 15 105 := .bad {0,7,11}
private def c72 : Certificate 15 105 := .bad {0,7,11}
private def c73 : Certificate 15 105 := .split 11 c70 c71 c72
private def c74 : Certificate 15 105 := .split 8 c59 c60 c73
private def c75 : Certificate 15 105 := .bad {0,7,11}
private def c76 : Certificate 15 105 := .leaf 55
private def c77 : Certificate 15 105 := .bad {6,8,14}
private def c78 : Certificate 15 105 := .bad {6,8,14}
private def c79 : Certificate 15 105 := .split 14 c76 c77 c78
private def c80 : Certificate 15 105 := .bad {1,8,12}
private def c81 : Certificate 15 105 := .bad {1,8,12}
private def c82 : Certificate 15 105 := .split 12 c79 c80 c81
private def c83 : Certificate 15 105 := .bad {1,8,12}
private def c84 : Certificate 15 105 := .bad {6,8,14}
private def c85 : Certificate 15 105 := .bad {6,8,14}
private def c86 : Certificate 15 105 := .leaf 82
private def c87 : Certificate 15 105 := .split 14 c84 c85 c86
private def c88 : Certificate 15 105 := .bad {1,8,12}
private def c89 : Certificate 15 105 := .split 12 c83 c87 c88
private def c90 : Certificate 15 105 := .bad {1,8,12}
private def c91 : Certificate 15 105 := .bad {1,8,12}
private def c92 : Certificate 15 105 := .bad {6,8,14}
private def c93 : Certificate 15 105 := .leaf 31
private def c94 : Certificate 15 105 := .bad {6,8,14}
private def c95 : Certificate 15 105 := .split 14 c92 c93 c94
private def c96 : Certificate 15 105 := .split 12 c90 c91 c95
private def c97 : Certificate 15 105 := .split 8 c82 c89 c96
private def c98 : Certificate 15 105 := .bad {10,11,13}
private def c99 : Certificate 15 105 := .bad {10,11,13}
private def c100 : Certificate 15 105 := .split 13 c97 c98 c99
private def c101 : Certificate 15 105 := .bad {0,7,11}
private def c102 : Certificate 15 105 := .split 11 c75 c100 c101
private def c103 : Certificate 15 105 := .bad {6,7,8}
private def c104 : Certificate 15 105 := .bad {6,7,8}
private def c105 : Certificate 15 105 := .bad {0,7,11}
private def c106 : Certificate 15 105 := .bad {0,7,11}
private def c107 : Certificate 15 105 := .bad {1,8,12}
private def c108 : Certificate 15 105 := .bad {1,8,12}
private def c109 : Certificate 15 105 := .bad {10,11,13}
private def c110 : Certificate 15 105 := .bad {10,11,13}
private def c111 : Certificate 15 105 := .bad {6,7,14}
private def c112 : Certificate 15 105 := .leaf 17
private def c113 : Certificate 15 105 := .bad {6,7,14}
private def c114 : Certificate 15 105 := .split 14 c111 c112 c113
private def c115 : Certificate 15 105 := .split 13 c109 c110 c114
private def c116 : Certificate 15 105 := .split 12 c107 c108 c115
private def c117 : Certificate 15 105 := .split 11 c105 c106 c116
private def c118 : Certificate 15 105 := .split 8 c103 c104 c117
private def c119 : Certificate 15 105 := .split 7 c74 c102 c118
private def c120 : Certificate 15 105 := .bad {0,6,10}
private def c121 : Certificate 15 105 := .split 10 c58 c119 c120
private def c122 : Certificate 15 105 := .bad {0,6,10}
private def c123 : Certificate 15 105 := .bad {0,6,10}
private def c124 : Certificate 15 105 := .bad {6,7,8}
private def c125 : Certificate 15 105 := .bad {1,8,12}
private def c126 : Certificate 15 105 := .bad {10,11,13}
private def c127 : Certificate 15 105 := .bad {6,7,14}
private def c128 : Certificate 15 105 := .leaf 70
private def c129 : Certificate 15 105 := .bad {6,7,14}
private def c130 : Certificate 15 105 := .split 14 c127 c128 c129
private def c131 : Certificate 15 105 := .bad {10,11,13}
private def c132 : Certificate 15 105 := .split 13 c126 c130 c131
private def c133 : Certificate 15 105 := .bad {1,8,12}
private def c134 : Certificate 15 105 := .split 12 c125 c132 c133
private def c135 : Certificate 15 105 := .bad {0,7,11}
private def c136 : Certificate 15 105 := .bad {0,7,11}
private def c137 : Certificate 15 105 := .split 11 c134 c135 c136
private def c138 : Certificate 15 105 := .bad {6,7,8}
private def c139 : Certificate 15 105 := .split 8 c124 c137 c138
private def c140 : Certificate 15 105 := .bad {6,7,8}
private def c141 : Certificate 15 105 := .bad {0,7,11}
private def c142 : Certificate 15 105 := .bad {1,8,12}
private def c143 : Certificate 15 105 := .bad {10,11,13}
private def c144 : Certificate 15 105 := .bad {6,7,14}
private def c145 : Certificate 15 105 := .bad {6,7,14}
private def c146 : Certificate 15 105 := .leaf 85
private def c147 : Certificate 15 105 := .split 14 c144 c145 c146
private def c148 : Certificate 15 105 := .bad {10,11,13}
private def c149 : Certificate 15 105 := .split 13 c143 c147 c148
private def c150 : Certificate 15 105 := .bad {1,8,12}
private def c151 : Certificate 15 105 := .split 12 c142 c149 c150
private def c152 : Certificate 15 105 := .bad {0,7,11}
private def c153 : Certificate 15 105 := .split 11 c141 c151 c152
private def c154 : Certificate 15 105 := .bad {6,7,8}
private def c155 : Certificate 15 105 := .split 8 c140 c153 c154
private def c156 : Certificate 15 105 := .bad {0,7,11}
private def c157 : Certificate 15 105 := .bad {0,7,11}
private def c158 : Certificate 15 105 := .leaf 48
private def c159 : Certificate 15 105 := .bad {10,12,13}
private def c160 : Certificate 15 105 := .bad {10,12,13}
private def c161 : Certificate 15 105 := .split 13 c158 c159 c160
private def c162 : Certificate 15 105 := .bad {1,8,12}
private def c163 : Certificate 15 105 := .bad {1,8,12}
private def c164 : Certificate 15 105 := .split 12 c161 c162 c163
private def c165 : Certificate 15 105 := .bad {1,8,12}
private def c166 : Certificate 15 105 := .bad {10,12,13}
private def c167 : Certificate 15 105 := .leaf 34
private def c168 : Certificate 15 105 := .bad {10,12,13}
private def c169 : Certificate 15 105 := .split 13 c166 c167 c168
private def c170 : Certificate 15 105 := .bad {1,8,12}
private def c171 : Certificate 15 105 := .split 12 c165 c169 c170
private def c172 : Certificate 15 105 := .bad {1,8,12}
private def c173 : Certificate 15 105 := .bad {1,8,12}
private def c174 : Certificate 15 105 := .bad {10,12,13}
private def c175 : Certificate 15 105 := .bad {10,12,13}
private def c176 : Certificate 15 105 := .leaf 16
private def c177 : Certificate 15 105 := .split 13 c174 c175 c176
private def c178 : Certificate 15 105 := .split 12 c172 c173 c177
private def c179 : Certificate 15 105 := .split 8 c164 c171 c178
private def c180 : Certificate 15 105 := .bad {6,7,14}
private def c181 : Certificate 15 105 := .bad {6,7,14}
private def c182 : Certificate 15 105 := .split 14 c179 c180 c181
private def c183 : Certificate 15 105 := .split 11 c156 c157 c182
private def c184 : Certificate 15 105 := .split 7 c139 c155 c183
private def c185 : Certificate 15 105 := .split 10 c122 c123 c184
private def c186 : Certificate 15 105 := .split 6 c57 c121 c185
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
private def c199 : Certificate 15 105 := .bad {0,2,11}
private def c200 : Certificate 15 105 := .bad {0,2,11}
private def c201 : Certificate 15 105 := .bad {1,2,12}
private def c202 : Certificate 15 105 := .bad {1,2,12}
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
private def c228 : Certificate 15 105 := .split 12 c201 c202 c227
private def c229 : Certificate 15 105 := .split 11 c199 c200 c228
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
private def c244 : Certificate 15 105 := .bad {0,2,11}
private def c245 : Certificate 15 105 := .bad {0,2,11}
private def c246 : Certificate 15 105 := .bad {1,2,12}
private def c247 : Certificate 15 105 := .bad {1,2,12}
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
private def c273 : Certificate 15 105 := .split 12 c246 c247 c272
private def c274 : Certificate 15 105 := .split 11 c244 c245 c273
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
private def c291 : Certificate 15 105 := .bad {1,2,12}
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
private def c317 : Certificate 15 105 := .bad {1,2,12}
private def c318 : Certificate 15 105 := .split 12 c291 c316 c317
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
private def c334 : Certificate 15 105 := .bad {1,5,12}
private def c335 : Certificate 15 105 := .bad {1,5,12}
private def c336 : Certificate 15 105 := .split 12 c333 c334 c335
private def c337 : Certificate 15 105 := .bad {1,5,12}
private def c338 : Certificate 15 105 := .bad {1,5,12}
private def c339 : Certificate 15 105 := .bad {3,5,13}
private def c340 : Certificate 15 105 := .bad {3,5,13}
private def c341 : Certificate 15 105 := .leaf 96
private def c342 : Certificate 15 105 := .split 13 c339 c340 c341
private def c343 : Certificate 15 105 := .split 12 c337 c338 c342
private def c344 : Certificate 15 105 := .bad {1,5,12}
private def c345 : Certificate 15 105 := .bad {3,5,13}
private def c346 : Certificate 15 105 := .leaf 36
private def c347 : Certificate 15 105 := .bad {3,5,13}
private def c348 : Certificate 15 105 := .split 13 c345 c346 c347
private def c349 : Certificate 15 105 := .bad {1,5,12}
private def c350 : Certificate 15 105 := .split 12 c344 c348 c349
private def c351 : Certificate 15 105 := .split 5 c336 c343 c350
private def c352 : Certificate 15 105 := .bad {6,7,14}
private def c353 : Certificate 15 105 := .bad {6,7,14}
private def c354 : Certificate 15 105 := .split 14 c351 c352 c353
private def c355 : Certificate 15 105 := .split 11 c328 c329 c354
private def c356 : Certificate 15 105 := .bad {1,2,8}
private def c357 : Certificate 15 105 := .bad {1,2,8}
private def c358 : Certificate 15 105 := .split 8 c355 c356 c357
private def c359 : Certificate 15 105 := .split 7 c326 c327 c358
private def c360 : Certificate 15 105 := .bad {0,2,4}
private def c361 : Certificate 15 105 := .split 4 c325 c359 c360
private def c362 : Certificate 15 105 := .bad {0,2,4}
private def c363 : Certificate 15 105 := .bad {0,2,4}
private def c364 : Certificate 15 105 := .bad {1,2,5}
private def c365 : Certificate 15 105 := .bad {1,2,5}
private def c366 : Certificate 15 105 := .bad {0,2,7}
private def c367 : Certificate 15 105 := .bad {0,2,7}
private def c368 : Certificate 15 105 := .bad {1,2,8}
private def c369 : Certificate 15 105 := .bad {1,2,8}
private def c370 : Certificate 15 105 := .bad {0,2,11}
private def c371 : Certificate 15 105 := .bad {0,2,11}
private def c372 : Certificate 15 105 := .bad {1,2,12}
private def c373 : Certificate 15 105 := .bad {3,4,13}
private def c374 : Certificate 15 105 := .leaf 5
private def c375 : Certificate 15 105 := .bad {6,7,14}
private def c376 : Certificate 15 105 := .bad {6,7,14}
private def c377 : Certificate 15 105 := .split 14 c374 c375 c376
private def c378 : Certificate 15 105 := .bad {3,4,13}
private def c379 : Certificate 15 105 := .split 13 c373 c377 c378
private def c380 : Certificate 15 105 := .bad {1,2,12}
private def c381 : Certificate 15 105 := .split 12 c372 c379 c380
private def c382 : Certificate 15 105 := .split 11 c370 c371 c381
private def c383 : Certificate 15 105 := .split 8 c368 c369 c382
private def c384 : Certificate 15 105 := .split 7 c366 c367 c383
private def c385 : Certificate 15 105 := .split 5 c364 c365 c384
private def c386 : Certificate 15 105 := .split 4 c362 c363 c385
private def c387 : Certificate 15 105 := .split 2 c324 c361 c386
private def c388 : Certificate 15 105 := .split 10 c286 c287 c387
private def c389 : Certificate 15 105 := .split 6 c284 c285 c388
private def c390 : Certificate 15 105 := .bad {0,1,3}
private def c391 : Certificate 15 105 := .split 3 c283 c389 c390
private def c392 : Certificate 15 105 := .bad {0,1,3}
private def c393 : Certificate 15 105 := .bad {0,1,3}
private def c394 : Certificate 15 105 := .bad {0,1,6}
private def c395 : Certificate 15 105 := .bad {0,1,6}
private def c396 : Certificate 15 105 := .bad {0,1,10}
private def c397 : Certificate 15 105 := .bad {0,1,10}
private def c398 : Certificate 15 105 := .bad {1,2,5}
private def c399 : Certificate 15 105 := .bad {1,2,8}
private def c400 : Certificate 15 105 := .bad {1,2,12}
private def c401 : Certificate 15 105 := .bad {3,4,13}
private def c402 : Certificate 15 105 := .bad {6,7,14}
private def c403 : Certificate 15 105 := .leaf 71
private def c404 : Certificate 15 105 := .bad {6,7,14}
private def c405 : Certificate 15 105 := .split 14 c402 c403 c404
private def c406 : Certificate 15 105 := .bad {0,7,11}
private def c407 : Certificate 15 105 := .bad {0,7,11}
private def c408 : Certificate 15 105 := .split 11 c405 c406 c407
private def c409 : Certificate 15 105 := .bad {0,7,11}
private def c410 : Certificate 15 105 := .bad {6,7,14}
private def c411 : Certificate 15 105 := .bad {6,7,14}
private def c412 : Certificate 15 105 := .leaf 86
private def c413 : Certificate 15 105 := .split 14 c410 c411 c412
private def c414 : Certificate 15 105 := .bad {0,7,11}
private def c415 : Certificate 15 105 := .split 11 c409 c413 c414
private def c416 : Certificate 15 105 := .bad {0,7,11}
private def c417 : Certificate 15 105 := .bad {0,7,11}
private def c418 : Certificate 15 105 := .leaf 35
private def c419 : Certificate 15 105 := .bad {6,7,14}
private def c420 : Certificate 15 105 := .bad {6,7,14}
private def c421 : Certificate 15 105 := .split 14 c418 c419 c420
private def c422 : Certificate 15 105 := .split 11 c416 c417 c421
private def c423 : Certificate 15 105 := .split 7 c408 c415 c422
private def c424 : Certificate 15 105 := .bad {3,4,13}
private def c425 : Certificate 15 105 := .split 13 c401 c423 c424
private def c426 : Certificate 15 105 := .bad {1,2,12}
private def c427 : Certificate 15 105 := .split 12 c400 c425 c426
private def c428 : Certificate 15 105 := .bad {1,2,8}
private def c429 : Certificate 15 105 := .split 8 c399 c427 c428
private def c430 : Certificate 15 105 := .bad {1,2,5}
private def c431 : Certificate 15 105 := .split 5 c398 c429 c430
private def c432 : Certificate 15 105 := .bad {0,2,4}
private def c433 : Certificate 15 105 := .bad {0,2,4}
private def c434 : Certificate 15 105 := .split 4 c431 c432 c433
private def c435 : Certificate 15 105 := .bad {0,2,4}
private def c436 : Certificate 15 105 := .bad {1,2,5}
private def c437 : Certificate 15 105 := .bad {0,2,7}
private def c438 : Certificate 15 105 := .bad {0,2,7}
private def c439 : Certificate 15 105 := .bad {1,2,8}
private def c440 : Certificate 15 105 := .bad {0,2,11}
private def c441 : Certificate 15 105 := .bad {0,2,11}
private def c442 : Certificate 15 105 := .bad {1,2,12}
private def c443 : Certificate 15 105 := .bad {1,2,12}
private def c444 : Certificate 15 105 := .bad {3,4,13}
private def c445 : Certificate 15 105 := .bad {3,4,13}
private def c446 : Certificate 15 105 := .leaf 95
private def c447 : Certificate 15 105 := .bad {6,7,14}
private def c448 : Certificate 15 105 := .bad {6,7,14}
private def c449 : Certificate 15 105 := .split 14 c446 c447 c448
private def c450 : Certificate 15 105 := .split 13 c444 c445 c449
private def c451 : Certificate 15 105 := .split 12 c442 c443 c450
private def c452 : Certificate 15 105 := .split 11 c440 c441 c451
private def c453 : Certificate 15 105 := .bad {1,2,8}
private def c454 : Certificate 15 105 := .split 8 c439 c452 c453
private def c455 : Certificate 15 105 := .split 7 c437 c438 c454
private def c456 : Certificate 15 105 := .bad {1,2,5}
private def c457 : Certificate 15 105 := .split 5 c436 c455 c456
private def c458 : Certificate 15 105 := .bad {0,2,4}
private def c459 : Certificate 15 105 := .split 4 c435 c457 c458
private def c460 : Certificate 15 105 := .bad {0,2,4}
private def c461 : Certificate 15 105 := .bad {0,2,4}
private def c462 : Certificate 15 105 := .bad {0,2,7}
private def c463 : Certificate 15 105 := .bad {0,2,7}
private def c464 : Certificate 15 105 := .bad {0,2,11}
private def c465 : Certificate 15 105 := .bad {0,2,11}
private def c466 : Certificate 15 105 := .leaf 45
private def c467 : Certificate 15 105 := .bad {1,5,8}
private def c468 : Certificate 15 105 := .bad {1,5,8}
private def c469 : Certificate 15 105 := .split 8 c466 c467 c468
private def c470 : Certificate 15 105 := .bad {1,5,8}
private def c471 : Certificate 15 105 := .leaf 24
private def c472 : Certificate 15 105 := .bad {1,5,8}
private def c473 : Certificate 15 105 := .split 8 c470 c471 c472
private def c474 : Certificate 15 105 := .bad {1,5,8}
private def c475 : Certificate 15 105 := .bad {1,5,8}
private def c476 : Certificate 15 105 := .leaf 6
private def c477 : Certificate 15 105 := .split 8 c474 c475 c476
private def c478 : Certificate 15 105 := .split 5 c469 c473 c477
private def c479 : Certificate 15 105 := .bad {6,7,14}
private def c480 : Certificate 15 105 := .bad {6,7,14}
private def c481 : Certificate 15 105 := .split 14 c478 c479 c480
private def c482 : Certificate 15 105 := .bad {3,4,13}
private def c483 : Certificate 15 105 := .bad {3,4,13}
private def c484 : Certificate 15 105 := .split 13 c481 c482 c483
private def c485 : Certificate 15 105 := .bad {1,2,12}
private def c486 : Certificate 15 105 := .bad {1,2,12}
private def c487 : Certificate 15 105 := .split 12 c484 c485 c486
private def c488 : Certificate 15 105 := .split 11 c464 c465 c487
private def c489 : Certificate 15 105 := .split 7 c462 c463 c488
private def c490 : Certificate 15 105 := .split 4 c460 c461 c489
private def c491 : Certificate 15 105 := .split 2 c434 c459 c490
private def c492 : Certificate 15 105 := .split 10 c396 c397 c491
private def c493 : Certificate 15 105 := .split 6 c394 c395 c492
private def c494 : Certificate 15 105 := .split 3 c392 c393 c493
private def c495 : Certificate 15 105 := .split 1 c282 c391 c494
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
private def c508 : Certificate 15 105 := .bad {1,8,12}
private def c509 : Certificate 15 105 := .bad {1,8,12}
private def c510 : Certificate 15 105 := .split 12 c507 c508 c509
private def c511 : Certificate 15 105 := .bad {1,8,12}
private def c512 : Certificate 15 105 := .bad {6,8,14}
private def c513 : Certificate 15 105 := .bad {6,8,14}
private def c514 : Certificate 15 105 := .leaf 81
private def c515 : Certificate 15 105 := .split 14 c512 c513 c514
private def c516 : Certificate 15 105 := .bad {1,8,12}
private def c517 : Certificate 15 105 := .split 12 c511 c515 c516
private def c518 : Certificate 15 105 := .bad {1,8,12}
private def c519 : Certificate 15 105 := .bad {1,8,12}
private def c520 : Certificate 15 105 := .bad {6,8,14}
private def c521 : Certificate 15 105 := .leaf 30
private def c522 : Certificate 15 105 := .bad {6,8,14}
private def c523 : Certificate 15 105 := .split 14 c520 c521 c522
private def c524 : Certificate 15 105 := .split 12 c518 c519 c523
private def c525 : Certificate 15 105 := .split 8 c510 c517 c524
private def c526 : Certificate 15 105 := .bad {3,4,13}
private def c527 : Certificate 15 105 := .bad {3,4,13}
private def c528 : Certificate 15 105 := .split 13 c525 c526 c527
private def c529 : Certificate 15 105 := .bad {0,2,11}
private def c530 : Certificate 15 105 := .split 11 c503 c528 c529
private def c531 : Certificate 15 105 := .bad {0,2,7}
private def c532 : Certificate 15 105 := .split 7 c502 c530 c531
private def c533 : Certificate 15 105 := .bad {1,2,5}
private def c534 : Certificate 15 105 := .bad {1,2,5}
private def c535 : Certificate 15 105 := .split 5 c532 c533 c534
private def c536 : Certificate 15 105 := .split 4 c500 c501 c535
private def c537 : Certificate 15 105 := .bad {1,2,5}
private def c538 : Certificate 15 105 := .bad {1,2,8}
private def c539 : Certificate 15 105 := .bad {1,2,8}
private def c540 : Certificate 15 105 := .bad {1,2,12}
private def c541 : Certificate 15 105 := .bad {1,2,12}
private def c542 : Certificate 15 105 := .bad {6,7,14}
private def c543 : Certificate 15 105 := .bad {3,4,13}
private def c544 : Certificate 15 105 := .leaf 72
private def c545 : Certificate 15 105 := .bad {3,4,13}
private def c546 : Certificate 15 105 := .split 13 c543 c544 c545
private def c547 : Certificate 15 105 := .bad {0,4,11}
private def c548 : Certificate 15 105 := .bad {0,4,11}
private def c549 : Certificate 15 105 := .split 11 c546 c547 c548
private def c550 : Certificate 15 105 := .bad {0,4,11}
private def c551 : Certificate 15 105 := .bad {0,4,11}
private def c552 : Certificate 15 105 := .bad {3,4,13}
private def c553 : Certificate 15 105 := .bad {3,4,13}
private def c554 : Certificate 15 105 := .leaf 99
private def c555 : Certificate 15 105 := .split 13 c552 c553 c554
private def c556 : Certificate 15 105 := .split 11 c550 c551 c555
private def c557 : Certificate 15 105 := .bad {0,4,11}
private def c558 : Certificate 15 105 := .leaf 39
private def c559 : Certificate 15 105 := .bad {3,4,13}
private def c560 : Certificate 15 105 := .bad {3,4,13}
private def c561 : Certificate 15 105 := .split 13 c558 c559 c560
private def c562 : Certificate 15 105 := .bad {0,4,11}
private def c563 : Certificate 15 105 := .split 11 c557 c561 c562
private def c564 : Certificate 15 105 := .split 4 c549 c556 c563
private def c565 : Certificate 15 105 := .bad {6,7,14}
private def c566 : Certificate 15 105 := .split 14 c542 c564 c565
private def c567 : Certificate 15 105 := .split 12 c540 c541 c566
private def c568 : Certificate 15 105 := .split 8 c538 c539 c567
private def c569 : Certificate 15 105 := .bad {0,2,7}
private def c570 : Certificate 15 105 := .bad {0,2,7}
private def c571 : Certificate 15 105 := .split 7 c568 c569 c570
private def c572 : Certificate 15 105 := .bad {1,2,5}
private def c573 : Certificate 15 105 := .split 5 c537 c571 c572
private def c574 : Certificate 15 105 := .bad {0,2,4}
private def c575 : Certificate 15 105 := .bad {0,2,4}
private def c576 : Certificate 15 105 := .bad {1,2,5}
private def c577 : Certificate 15 105 := .bad {1,2,5}
private def c578 : Certificate 15 105 := .bad {0,2,7}
private def c579 : Certificate 15 105 := .bad {0,2,7}
private def c580 : Certificate 15 105 := .bad {1,2,8}
private def c581 : Certificate 15 105 := .bad {1,2,8}
private def c582 : Certificate 15 105 := .bad {0,2,11}
private def c583 : Certificate 15 105 := .bad {1,2,12}
private def c584 : Certificate 15 105 := .bad {1,2,12}
private def c585 : Certificate 15 105 := .bad {6,7,14}
private def c586 : Certificate 15 105 := .leaf 4
private def c587 : Certificate 15 105 := .bad {6,7,14}
private def c588 : Certificate 15 105 := .split 14 c585 c586 c587
private def c589 : Certificate 15 105 := .bad {3,4,13}
private def c590 : Certificate 15 105 := .bad {3,4,13}
private def c591 : Certificate 15 105 := .split 13 c588 c589 c590
private def c592 : Certificate 15 105 := .split 12 c583 c584 c591
private def c593 : Certificate 15 105 := .bad {0,2,11}
private def c594 : Certificate 15 105 := .split 11 c582 c592 c593
private def c595 : Certificate 15 105 := .split 8 c580 c581 c594
private def c596 : Certificate 15 105 := .split 7 c578 c579 c595
private def c597 : Certificate 15 105 := .split 5 c576 c577 c596
private def c598 : Certificate 15 105 := .split 4 c574 c575 c597
private def c599 : Certificate 15 105 := .split 2 c536 c573 c598
private def c600 : Certificate 15 105 := .bad {0,1,10}
private def c601 : Certificate 15 105 := .split 10 c499 c599 c600
private def c602 : Certificate 15 105 := .bad {0,1,6}
private def c603 : Certificate 15 105 := .split 6 c498 c601 c602
private def c604 : Certificate 15 105 := .split 3 c496 c497 c603
private def c605 : Certificate 15 105 := .bad {0,2,4}
private def c606 : Certificate 15 105 := .bad {0,2,4}
private def c607 : Certificate 15 105 := .bad {1,2,5}
private def c608 : Certificate 15 105 := .bad {1,2,5}
private def c609 : Certificate 15 105 := .bad {0,2,7}
private def c610 : Certificate 15 105 := .bad {1,2,8}
private def c611 : Certificate 15 105 := .bad {0,2,11}
private def c612 : Certificate 15 105 := .bad {1,2,12}
private def c613 : Certificate 15 105 := .bad {6,7,14}
private def c614 : Certificate 15 105 := .bad {6,7,14}
private def c615 : Certificate 15 105 := .bad {3,4,13}
private def c616 : Certificate 15 105 := .bad {3,4,13}
private def c617 : Certificate 15 105 := .leaf 75
private def c618 : Certificate 15 105 := .split 13 c615 c616 c617
private def c619 : Certificate 15 105 := .bad {0,3,10}
private def c620 : Certificate 15 105 := .bad {0,3,10}
private def c621 : Certificate 15 105 := .split 10 c618 c619 c620
private def c622 : Certificate 15 105 := .bad {0,3,10}
private def c623 : Certificate 15 105 := .bad {0,3,10}
private def c624 : Certificate 15 105 := .bad {3,4,13}
private def c625 : Certificate 15 105 := .leaf 77
private def c626 : Certificate 15 105 := .bad {3,4,13}
private def c627 : Certificate 15 105 := .split 13 c624 c625 c626
private def c628 : Certificate 15 105 := .split 10 c622 c623 c627
private def c629 : Certificate 15 105 := .bad {0,3,10}
private def c630 : Certificate 15 105 := .leaf 76
private def c631 : Certificate 15 105 := .bad {3,4,13}
private def c632 : Certificate 15 105 := .bad {3,4,13}
private def c633 : Certificate 15 105 := .split 13 c630 c631 c632
private def c634 : Certificate 15 105 := .bad {0,3,10}
private def c635 : Certificate 15 105 := .split 10 c629 c633 c634
private def c636 : Certificate 15 105 := .split 3 c621 c628 c635
private def c637 : Certificate 15 105 := .split 14 c613 c614 c636
private def c638 : Certificate 15 105 := .bad {1,2,12}
private def c639 : Certificate 15 105 := .split 12 c612 c637 c638
private def c640 : Certificate 15 105 := .bad {0,2,11}
private def c641 : Certificate 15 105 := .split 11 c611 c639 c640
private def c642 : Certificate 15 105 := .bad {1,2,8}
private def c643 : Certificate 15 105 := .split 8 c610 c641 c642
private def c644 : Certificate 15 105 := .bad {0,2,7}
private def c645 : Certificate 15 105 := .split 7 c609 c643 c644
private def c646 : Certificate 15 105 := .split 5 c607 c608 c645
private def c647 : Certificate 15 105 := .split 4 c605 c606 c646
private def c648 : Certificate 15 105 := .leaf 53
private def c649 : Certificate 15 105 := .bad {10,13,14}
private def c650 : Certificate 15 105 := .bad {10,13,14}
private def c651 : Certificate 15 105 := .split 14 c648 c649 c650
private def c652 : Certificate 15 105 := .bad {10,13,14}
private def c653 : Certificate 15 105 := .leaf 68
private def c654 : Certificate 15 105 := .bad {10,13,14}
private def c655 : Certificate 15 105 := .split 14 c652 c653 c654
private def c656 : Certificate 15 105 := .bad {10,13,14}
private def c657 : Certificate 15 105 := .bad {10,13,14}
private def c658 : Certificate 15 105 := .leaf 29
private def c659 : Certificate 15 105 := .split 14 c656 c657 c658
private def c660 : Certificate 15 105 := .split 13 c651 c655 c659
private def c661 : Certificate 15 105 := .bad {1,5,12}
private def c662 : Certificate 15 105 := .bad {1,5,12}
private def c663 : Certificate 15 105 := .split 12 c660 c661 c662
private def c664 : Certificate 15 105 := .bad {0,4,11}
private def c665 : Certificate 15 105 := .bad {0,4,11}
private def c666 : Certificate 15 105 := .split 11 c663 c664 c665
private def c667 : Certificate 15 105 := .bad {3,4,5}
private def c668 : Certificate 15 105 := .bad {3,4,5}
private def c669 : Certificate 15 105 := .split 5 c666 c667 c668
private def c670 : Certificate 15 105 := .bad {3,4,5}
private def c671 : Certificate 15 105 := .bad {0,4,11}
private def c672 : Certificate 15 105 := .bad {0,4,11}
private def c673 : Certificate 15 105 := .bad {1,5,12}
private def c674 : Certificate 15 105 := .bad {1,5,12}
private def c675 : Certificate 15 105 := .bad {3,4,13}
private def c676 : Certificate 15 105 := .bad {3,4,13}
private def c677 : Certificate 15 105 := .bad {10,11,14}
private def c678 : Certificate 15 105 := .bad {10,11,14}
private def c679 : Certificate 15 105 := .leaf 93
private def c680 : Certificate 15 105 := .split 14 c677 c678 c679
private def c681 : Certificate 15 105 := .split 13 c675 c676 c680
private def c682 : Certificate 15 105 := .split 12 c673 c674 c681
private def c683 : Certificate 15 105 := .split 11 c671 c672 c682
private def c684 : Certificate 15 105 := .bad {3,4,5}
private def c685 : Certificate 15 105 := .split 5 c670 c683 c684
private def c686 : Certificate 15 105 := .bad {3,4,5}
private def c687 : Certificate 15 105 := .bad {3,4,5}
private def c688 : Certificate 15 105 := .bad {0,4,11}
private def c689 : Certificate 15 105 := .bad {1,5,12}
private def c690 : Certificate 15 105 := .bad {3,4,13}
private def c691 : Certificate 15 105 := .bad {3,4,13}
private def c692 : Certificate 15 105 := .bad {10,11,14}
private def c693 : Certificate 15 105 := .bad {10,11,14}
private def c694 : Certificate 15 105 := .leaf 18
private def c695 : Certificate 15 105 := .split 14 c692 c693 c694
private def c696 : Certificate 15 105 := .split 13 c690 c691 c695
private def c697 : Certificate 15 105 := .bad {1,5,12}
private def c698 : Certificate 15 105 := .split 12 c689 c696 c697
private def c699 : Certificate 15 105 := .bad {0,4,11}
private def c700 : Certificate 15 105 := .split 11 c688 c698 c699
private def c701 : Certificate 15 105 := .split 5 c686 c687 c700
private def c702 : Certificate 15 105 := .split 4 c669 c685 c701
private def c703 : Certificate 15 105 := .bad {0,3,10}
private def c704 : Certificate 15 105 := .bad {0,3,10}
private def c705 : Certificate 15 105 := .split 10 c702 c703 c704
private def c706 : Certificate 15 105 := .bad {0,3,10}
private def c707 : Certificate 15 105 := .bad {0,3,10}
private def c708 : Certificate 15 105 := .bad {3,4,5}
private def c709 : Certificate 15 105 := .bad {3,4,5}
private def c710 : Certificate 15 105 := .bad {1,5,12}
private def c711 : Certificate 15 105 := .bad {3,4,13}
private def c712 : Certificate 15 105 := .bad {10,11,14}
private def c713 : Certificate 15 105 := .leaf 64
private def c714 : Certificate 15 105 := .bad {10,11,14}
private def c715 : Certificate 15 105 := .split 14 c712 c713 c714
private def c716 : Certificate 15 105 := .bad {3,4,13}
private def c717 : Certificate 15 105 := .split 13 c711 c715 c716
private def c718 : Certificate 15 105 := .bad {1,5,12}
private def c719 : Certificate 15 105 := .split 12 c710 c717 c718
private def c720 : Certificate 15 105 := .bad {0,4,11}
private def c721 : Certificate 15 105 := .bad {0,4,11}
private def c722 : Certificate 15 105 := .split 11 c719 c720 c721
private def c723 : Certificate 15 105 := .split 5 c708 c709 c722
private def c724 : Certificate 15 105 := .bad {0,4,11}
private def c725 : Certificate 15 105 := .bad {0,4,11}
private def c726 : Certificate 15 105 := .leaf 58
private def c727 : Certificate 15 105 := .bad {3,5,13}
private def c728 : Certificate 15 105 := .bad {3,5,13}
private def c729 : Certificate 15 105 := .split 13 c726 c727 c728
private def c730 : Certificate 15 105 := .bad {1,5,12}
private def c731 : Certificate 15 105 := .bad {1,5,12}
private def c732 : Certificate 15 105 := .split 12 c729 c730 c731
private def c733 : Certificate 15 105 := .bad {1,5,12}
private def c734 : Certificate 15 105 := .bad {1,5,12}
private def c735 : Certificate 15 105 := .bad {3,5,13}
private def c736 : Certificate 15 105 := .bad {3,5,13}
private def c737 : Certificate 15 105 := .leaf 97
private def c738 : Certificate 15 105 := .split 13 c735 c736 c737
private def c739 : Certificate 15 105 := .split 12 c733 c734 c738
private def c740 : Certificate 15 105 := .bad {1,5,12}
private def c741 : Certificate 15 105 := .bad {3,5,13}
private def c742 : Certificate 15 105 := .leaf 37
private def c743 : Certificate 15 105 := .bad {3,5,13}
private def c744 : Certificate 15 105 := .split 13 c741 c742 c743
private def c745 : Certificate 15 105 := .bad {1,5,12}
private def c746 : Certificate 15 105 := .split 12 c740 c744 c745
private def c747 : Certificate 15 105 := .split 5 c732 c739 c746
private def c748 : Certificate 15 105 := .bad {10,11,14}
private def c749 : Certificate 15 105 := .bad {10,11,14}
private def c750 : Certificate 15 105 := .split 14 c747 c748 c749
private def c751 : Certificate 15 105 := .split 11 c724 c725 c750
private def c752 : Certificate 15 105 := .bad {3,4,5}
private def c753 : Certificate 15 105 := .bad {3,4,5}
private def c754 : Certificate 15 105 := .bad {0,4,11}
private def c755 : Certificate 15 105 := .bad {1,5,12}
private def c756 : Certificate 15 105 := .bad {3,4,13}
private def c757 : Certificate 15 105 := .bad {10,11,14}
private def c758 : Certificate 15 105 := .bad {10,11,14}
private def c759 : Certificate 15 105 := .leaf 20
private def c760 : Certificate 15 105 := .split 14 c757 c758 c759
private def c761 : Certificate 15 105 := .bad {3,4,13}
private def c762 : Certificate 15 105 := .split 13 c756 c760 c761
private def c763 : Certificate 15 105 := .bad {1,5,12}
private def c764 : Certificate 15 105 := .split 12 c755 c762 c763
private def c765 : Certificate 15 105 := .bad {0,4,11}
private def c766 : Certificate 15 105 := .split 11 c754 c764 c765
private def c767 : Certificate 15 105 := .split 5 c752 c753 c766
private def c768 : Certificate 15 105 := .split 4 c723 c751 c767
private def c769 : Certificate 15 105 := .split 10 c706 c707 c768
private def c770 : Certificate 15 105 := .bad {0,3,10}
private def c771 : Certificate 15 105 := .bad {3,4,5}
private def c772 : Certificate 15 105 := .bad {1,5,12}
private def c773 : Certificate 15 105 := .bad {1,5,12}
private def c774 : Certificate 15 105 := .bad {3,4,13}
private def c775 : Certificate 15 105 := .bad {10,11,14}
private def c776 : Certificate 15 105 := .leaf 73
private def c777 : Certificate 15 105 := .bad {10,11,14}
private def c778 : Certificate 15 105 := .split 14 c775 c776 c777
private def c779 : Certificate 15 105 := .bad {3,4,13}
private def c780 : Certificate 15 105 := .split 13 c774 c778 c779
private def c781 : Certificate 15 105 := .split 12 c772 c773 c780
private def c782 : Certificate 15 105 := .bad {0,4,11}
private def c783 : Certificate 15 105 := .bad {0,4,11}
private def c784 : Certificate 15 105 := .split 11 c781 c782 c783
private def c785 : Certificate 15 105 := .bad {3,4,5}
private def c786 : Certificate 15 105 := .split 5 c771 c784 c785
private def c787 : Certificate 15 105 := .bad {3,4,5}
private def c788 : Certificate 15 105 := .bad {0,4,11}
private def c789 : Certificate 15 105 := .bad {0,4,11}
private def c790 : Certificate 15 105 := .bad {1,5,12}
private def c791 : Certificate 15 105 := .bad {1,5,12}
private def c792 : Certificate 15 105 := .bad {3,4,13}
private def c793 : Certificate 15 105 := .bad {3,4,13}
private def c794 : Certificate 15 105 := .bad {10,11,14}
private def c795 : Certificate 15 105 := .leaf 100
private def c796 : Certificate 15 105 := .bad {10,11,14}
private def c797 : Certificate 15 105 := .split 14 c794 c795 c796
private def c798 : Certificate 15 105 := .split 13 c792 c793 c797
private def c799 : Certificate 15 105 := .split 12 c790 c791 c798
private def c800 : Certificate 15 105 := .split 11 c788 c789 c799
private def c801 : Certificate 15 105 := .bad {3,4,5}
private def c802 : Certificate 15 105 := .split 5 c787 c800 c801
private def c803 : Certificate 15 105 := .bad {0,4,11}
private def c804 : Certificate 15 105 := .leaf 49
private def c805 : Certificate 15 105 := .bad {10,12,14}
private def c806 : Certificate 15 105 := .bad {10,12,14}
private def c807 : Certificate 15 105 := .split 14 c804 c805 c806
private def c808 : Certificate 15 105 := .bad {1,5,12}
private def c809 : Certificate 15 105 := .bad {1,5,12}
private def c810 : Certificate 15 105 := .split 12 c807 c808 c809
private def c811 : Certificate 15 105 := .bad {1,5,12}
private def c812 : Certificate 15 105 := .bad {1,5,12}
private def c813 : Certificate 15 105 := .bad {10,12,14}
private def c814 : Certificate 15 105 := .leaf 40
private def c815 : Certificate 15 105 := .bad {10,12,14}
private def c816 : Certificate 15 105 := .split 14 c813 c814 c815
private def c817 : Certificate 15 105 := .split 12 c811 c812 c816
private def c818 : Certificate 15 105 := .bad {1,5,12}
private def c819 : Certificate 15 105 := .bad {10,12,14}
private def c820 : Certificate 15 105 := .bad {10,12,14}
private def c821 : Certificate 15 105 := .leaf 19
private def c822 : Certificate 15 105 := .split 14 c819 c820 c821
private def c823 : Certificate 15 105 := .bad {1,5,12}
private def c824 : Certificate 15 105 := .split 12 c818 c822 c823
private def c825 : Certificate 15 105 := .split 5 c810 c817 c824
private def c826 : Certificate 15 105 := .bad {3,4,13}
private def c827 : Certificate 15 105 := .bad {3,4,13}
private def c828 : Certificate 15 105 := .split 13 c825 c826 c827
private def c829 : Certificate 15 105 := .bad {0,4,11}
private def c830 : Certificate 15 105 := .split 11 c803 c828 c829
private def c831 : Certificate 15 105 := .split 4 c786 c802 c830
private def c832 : Certificate 15 105 := .bad {0,3,10}
private def c833 : Certificate 15 105 := .split 10 c770 c831 c832
private def c834 : Certificate 15 105 := .split 3 c705 c769 c833
private def c835 : Certificate 15 105 := .bad {1,2,8}
private def c836 : Certificate 15 105 := .bad {1,2,8}
private def c837 : Certificate 15 105 := .split 8 c834 c835 c836
private def c838 : Certificate 15 105 := .bad {0,2,7}
private def c839 : Certificate 15 105 := .bad {0,2,7}
private def c840 : Certificate 15 105 := .split 7 c837 c838 c839
private def c841 : Certificate 15 105 := .bad {0,2,4}
private def c842 : Certificate 15 105 := .bad {0,2,4}
private def c843 : Certificate 15 105 := .bad {1,2,5}
private def c844 : Certificate 15 105 := .bad {1,2,5}
private def c845 : Certificate 15 105 := .bad {0,2,7}
private def c846 : Certificate 15 105 := .bad {0,2,7}
private def c847 : Certificate 15 105 := .bad {1,2,8}
private def c848 : Certificate 15 105 := .bad {1,2,8}
private def c849 : Certificate 15 105 := .bad {0,2,11}
private def c850 : Certificate 15 105 := .bad {1,2,12}
private def c851 : Certificate 15 105 := .bad {6,7,14}
private def c852 : Certificate 15 105 := .bad {6,7,14}
private def c853 : Certificate 15 105 := .bad {3,4,13}
private def c854 : Certificate 15 105 := .bad {3,4,13}
private def c855 : Certificate 15 105 := .leaf 12
private def c856 : Certificate 15 105 := .split 13 c853 c854 c855
private def c857 : Certificate 15 105 := .bad {0,3,10}
private def c858 : Certificate 15 105 := .bad {0,3,10}
private def c859 : Certificate 15 105 := .split 10 c856 c857 c858
private def c860 : Certificate 15 105 := .bad {0,3,10}
private def c861 : Certificate 15 105 := .bad {0,3,10}
private def c862 : Certificate 15 105 := .bad {3,4,13}
private def c863 : Certificate 15 105 := .leaf 14
private def c864 : Certificate 15 105 := .bad {3,4,13}
private def c865 : Certificate 15 105 := .split 13 c862 c863 c864
private def c866 : Certificate 15 105 := .split 10 c860 c861 c865
private def c867 : Certificate 15 105 := .bad {0,3,10}
private def c868 : Certificate 15 105 := .leaf 13
private def c869 : Certificate 15 105 := .bad {3,4,13}
private def c870 : Certificate 15 105 := .bad {3,4,13}
private def c871 : Certificate 15 105 := .split 13 c868 c869 c870
private def c872 : Certificate 15 105 := .bad {0,3,10}
private def c873 : Certificate 15 105 := .split 10 c867 c871 c872
private def c874 : Certificate 15 105 := .split 3 c859 c866 c873
private def c875 : Certificate 15 105 := .split 14 c851 c852 c874
private def c876 : Certificate 15 105 := .bad {1,2,12}
private def c877 : Certificate 15 105 := .split 12 c850 c875 c876
private def c878 : Certificate 15 105 := .bad {0,2,11}
private def c879 : Certificate 15 105 := .split 11 c849 c877 c878
private def c880 : Certificate 15 105 := .split 8 c847 c848 c879
private def c881 : Certificate 15 105 := .split 7 c845 c846 c880
private def c882 : Certificate 15 105 := .split 5 c843 c844 c881
private def c883 : Certificate 15 105 := .split 4 c841 c842 c882
private def c884 : Certificate 15 105 := .split 2 c647 c840 c883
private def c885 : Certificate 15 105 := .bad {0,1,6}
private def c886 : Certificate 15 105 := .bad {0,1,6}
private def c887 : Certificate 15 105 := .split 6 c884 c885 c886
private def c888 : Certificate 15 105 := .bad {0,1,3}
private def c889 : Certificate 15 105 := .bad {0,1,3}
private def c890 : Certificate 15 105 := .bad {0,1,6}
private def c891 : Certificate 15 105 := .bad {0,1,6}
private def c892 : Certificate 15 105 := .bad {0,1,10}
private def c893 : Certificate 15 105 := .bad {0,2,4}
private def c894 : Certificate 15 105 := .bad {0,2,4}
private def c895 : Certificate 15 105 := .bad {1,2,5}
private def c896 : Certificate 15 105 := .bad {0,2,7}
private def c897 : Certificate 15 105 := .bad {1,2,8}
private def c898 : Certificate 15 105 := .bad {0,2,11}
private def c899 : Certificate 15 105 := .bad {1,2,12}
private def c900 : Certificate 15 105 := .bad {6,7,14}
private def c901 : Certificate 15 105 := .bad {6,7,14}
private def c902 : Certificate 15 105 := .leaf 80
private def c903 : Certificate 15 105 := .split 14 c900 c901 c902
private def c904 : Certificate 15 105 := .bad {3,4,13}
private def c905 : Certificate 15 105 := .bad {3,4,13}
private def c906 : Certificate 15 105 := .split 13 c903 c904 c905
private def c907 : Certificate 15 105 := .bad {1,2,12}
private def c908 : Certificate 15 105 := .split 12 c899 c906 c907
private def c909 : Certificate 15 105 := .bad {0,2,11}
private def c910 : Certificate 15 105 := .split 11 c898 c908 c909
private def c911 : Certificate 15 105 := .bad {1,2,8}
private def c912 : Certificate 15 105 := .split 8 c897 c910 c911
private def c913 : Certificate 15 105 := .bad {0,2,7}
private def c914 : Certificate 15 105 := .split 7 c896 c912 c913
private def c915 : Certificate 15 105 := .bad {1,2,5}
private def c916 : Certificate 15 105 := .split 5 c895 c914 c915
private def c917 : Certificate 15 105 := .split 4 c893 c894 c916
private def c918 : Certificate 15 105 := .bad {1,2,5}
private def c919 : Certificate 15 105 := .bad {1,2,8}
private def c920 : Certificate 15 105 := .bad {1,2,12}
private def c921 : Certificate 15 105 := .bad {1,2,12}
private def c922 : Certificate 15 105 := .bad {6,7,14}
private def c923 : Certificate 15 105 := .bad {3,4,13}
private def c924 : Certificate 15 105 := .leaf 74
private def c925 : Certificate 15 105 := .bad {3,4,13}
private def c926 : Certificate 15 105 := .split 13 c923 c924 c925
private def c927 : Certificate 15 105 := .bad {0,4,11}
private def c928 : Certificate 15 105 := .bad {0,4,11}
private def c929 : Certificate 15 105 := .split 11 c926 c927 c928
private def c930 : Certificate 15 105 := .bad {0,4,11}
private def c931 : Certificate 15 105 := .bad {0,4,11}
private def c932 : Certificate 15 105 := .bad {3,4,13}
private def c933 : Certificate 15 105 := .bad {3,4,13}
private def c934 : Certificate 15 105 := .leaf 101
private def c935 : Certificate 15 105 := .split 13 c932 c933 c934
private def c936 : Certificate 15 105 := .split 11 c930 c931 c935
private def c937 : Certificate 15 105 := .bad {0,4,11}
private def c938 : Certificate 15 105 := .leaf 41
private def c939 : Certificate 15 105 := .bad {3,4,13}
private def c940 : Certificate 15 105 := .bad {3,4,13}
private def c941 : Certificate 15 105 := .split 13 c938 c939 c940
private def c942 : Certificate 15 105 := .bad {0,4,11}
private def c943 : Certificate 15 105 := .split 11 c937 c941 c942
private def c944 : Certificate 15 105 := .split 4 c929 c936 c943
private def c945 : Certificate 15 105 := .bad {6,7,14}
private def c946 : Certificate 15 105 := .split 14 c922 c944 c945
private def c947 : Certificate 15 105 := .split 12 c920 c921 c946
private def c948 : Certificate 15 105 := .bad {1,2,8}
private def c949 : Certificate 15 105 := .split 8 c919 c947 c948
private def c950 : Certificate 15 105 := .bad {0,2,7}
private def c951 : Certificate 15 105 := .bad {0,2,7}
private def c952 : Certificate 15 105 := .split 7 c949 c950 c951
private def c953 : Certificate 15 105 := .bad {1,2,5}
private def c954 : Certificate 15 105 := .split 5 c918 c952 c953
private def c955 : Certificate 15 105 := .bad {0,2,4}
private def c956 : Certificate 15 105 := .bad {0,2,4}
private def c957 : Certificate 15 105 := .bad {0,2,7}
private def c958 : Certificate 15 105 := .bad {0,2,7}
private def c959 : Certificate 15 105 := .bad {0,2,11}
private def c960 : Certificate 15 105 := .leaf 47
private def c961 : Certificate 15 105 := .bad {1,5,8}
private def c962 : Certificate 15 105 := .bad {1,5,8}
private def c963 : Certificate 15 105 := .split 8 c960 c961 c962
private def c964 : Certificate 15 105 := .bad {1,5,8}
private def c965 : Certificate 15 105 := .leaf 26
private def c966 : Certificate 15 105 := .bad {1,5,8}
private def c967 : Certificate 15 105 := .split 8 c964 c965 c966
private def c968 : Certificate 15 105 := .bad {1,5,8}
private def c969 : Certificate 15 105 := .bad {1,5,8}
private def c970 : Certificate 15 105 := .leaf 8
private def c971 : Certificate 15 105 := .split 8 c968 c969 c970
private def c972 : Certificate 15 105 := .split 5 c963 c967 c971
private def c973 : Certificate 15 105 := .bad {6,7,14}
private def c974 : Certificate 15 105 := .bad {6,7,14}
private def c975 : Certificate 15 105 := .split 14 c972 c973 c974
private def c976 : Certificate 15 105 := .bad {3,4,13}
private def c977 : Certificate 15 105 := .bad {3,4,13}
private def c978 : Certificate 15 105 := .split 13 c975 c976 c977
private def c979 : Certificate 15 105 := .bad {1,2,12}
private def c980 : Certificate 15 105 := .bad {1,2,12}
private def c981 : Certificate 15 105 := .split 12 c978 c979 c980
private def c982 : Certificate 15 105 := .bad {0,2,11}
private def c983 : Certificate 15 105 := .split 11 c959 c981 c982
private def c984 : Certificate 15 105 := .split 7 c957 c958 c983
private def c985 : Certificate 15 105 := .split 4 c955 c956 c984
private def c986 : Certificate 15 105 := .split 2 c917 c954 c985
private def c987 : Certificate 15 105 := .bad {0,1,10}
private def c988 : Certificate 15 105 := .split 10 c892 c986 c987
private def c989 : Certificate 15 105 := .split 6 c890 c891 c988
private def c990 : Certificate 15 105 := .split 3 c888 c889 c989
private def c991 : Certificate 15 105 := .split 1 c604 c887 c990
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
private def c1002 : Certificate 15 105 := .bad {1,8,12}
private def c1003 : Certificate 15 105 := .bad {1,8,12}
private def c1004 : Certificate 15 105 := .split 12 c1001 c1002 c1003
private def c1005 : Certificate 15 105 := .bad {1,8,12}
private def c1006 : Certificate 15 105 := .bad {6,8,14}
private def c1007 : Certificate 15 105 := .bad {6,8,14}
private def c1008 : Certificate 15 105 := .leaf 83
private def c1009 : Certificate 15 105 := .split 14 c1006 c1007 c1008
private def c1010 : Certificate 15 105 := .bad {1,8,12}
private def c1011 : Certificate 15 105 := .split 12 c1005 c1009 c1010
private def c1012 : Certificate 15 105 := .bad {1,8,12}
private def c1013 : Certificate 15 105 := .bad {1,8,12}
private def c1014 : Certificate 15 105 := .bad {6,8,14}
private def c1015 : Certificate 15 105 := .leaf 32
private def c1016 : Certificate 15 105 := .bad {6,8,14}
private def c1017 : Certificate 15 105 := .split 14 c1014 c1015 c1016
private def c1018 : Certificate 15 105 := .split 12 c1012 c1013 c1017
private def c1019 : Certificate 15 105 := .split 8 c1004 c1011 c1018
private def c1020 : Certificate 15 105 := .bad {3,5,13}
private def c1021 : Certificate 15 105 := .bad {3,5,13}
private def c1022 : Certificate 15 105 := .split 13 c1019 c1020 c1021
private def c1023 : Certificate 15 105 := .bad {0,2,11}
private def c1024 : Certificate 15 105 := .split 11 c997 c1022 c1023
private def c1025 : Certificate 15 105 := .bad {0,2,7}
private def c1026 : Certificate 15 105 := .split 7 c996 c1024 c1025
private def c1027 : Certificate 15 105 := .bad {1,2,5}
private def c1028 : Certificate 15 105 := .bad {1,2,5}
private def c1029 : Certificate 15 105 := .split 5 c1026 c1027 c1028
private def c1030 : Certificate 15 105 := .bad {0,2,4}
private def c1031 : Certificate 15 105 := .split 4 c995 c1029 c1030
private def c1032 : Certificate 15 105 := .bad {0,2,4}
private def c1033 : Certificate 15 105 := .bad {1,2,5}
private def c1034 : Certificate 15 105 := .bad {0,2,7}
private def c1035 : Certificate 15 105 := .bad {1,2,8}
private def c1036 : Certificate 15 105 := .bad {1,2,8}
private def c1037 : Certificate 15 105 := .bad {0,2,11}
private def c1038 : Certificate 15 105 := .bad {0,2,11}
private def c1039 : Certificate 15 105 := .bad {1,2,12}
private def c1040 : Certificate 15 105 := .bad {1,2,12}
private def c1041 : Certificate 15 105 := .bad {3,5,13}
private def c1042 : Certificate 15 105 := .bad {3,5,13}
private def c1043 : Certificate 15 105 := .bad {6,8,14}
private def c1044 : Certificate 15 105 := .leaf 94
private def c1045 : Certificate 15 105 := .bad {6,8,14}
private def c1046 : Certificate 15 105 := .split 14 c1043 c1044 c1045
private def c1047 : Certificate 15 105 := .split 13 c1041 c1042 c1046
private def c1048 : Certificate 15 105 := .split 12 c1039 c1040 c1047
private def c1049 : Certificate 15 105 := .split 11 c1037 c1038 c1048
private def c1050 : Certificate 15 105 := .split 8 c1035 c1036 c1049
private def c1051 : Certificate 15 105 := .bad {0,2,7}
private def c1052 : Certificate 15 105 := .split 7 c1034 c1050 c1051
private def c1053 : Certificate 15 105 := .bad {1,2,5}
private def c1054 : Certificate 15 105 := .split 5 c1033 c1052 c1053
private def c1055 : Certificate 15 105 := .bad {0,2,4}
private def c1056 : Certificate 15 105 := .split 4 c1032 c1054 c1055
private def c1057 : Certificate 15 105 := .bad {1,2,5}
private def c1058 : Certificate 15 105 := .bad {1,2,5}
private def c1059 : Certificate 15 105 := .bad {1,2,8}
private def c1060 : Certificate 15 105 := .bad {1,2,8}
private def c1061 : Certificate 15 105 := .bad {1,2,12}
private def c1062 : Certificate 15 105 := .bad {1,2,12}
private def c1063 : Certificate 15 105 := .bad {3,5,13}
private def c1064 : Certificate 15 105 := .bad {6,8,14}
private def c1065 : Certificate 15 105 := .leaf 60
private def c1066 : Certificate 15 105 := .bad {0,4,7}
private def c1067 : Certificate 15 105 := .bad {0,4,7}
private def c1068 : Certificate 15 105 := .split 7 c1065 c1066 c1067
private def c1069 : Certificate 15 105 := .bad {0,4,7}
private def c1070 : Certificate 15 105 := .leaf 21
private def c1071 : Certificate 15 105 := .bad {0,4,7}
private def c1072 : Certificate 15 105 := .split 7 c1069 c1070 c1071
private def c1073 : Certificate 15 105 := .bad {0,4,7}
private def c1074 : Certificate 15 105 := .bad {0,4,7}
private def c1075 : Certificate 15 105 := .leaf 9
private def c1076 : Certificate 15 105 := .split 7 c1073 c1074 c1075
private def c1077 : Certificate 15 105 := .split 4 c1068 c1072 c1076
private def c1078 : Certificate 15 105 := .bad {6,8,14}
private def c1079 : Certificate 15 105 := .split 14 c1064 c1077 c1078
private def c1080 : Certificate 15 105 := .bad {3,5,13}
private def c1081 : Certificate 15 105 := .split 13 c1063 c1079 c1080
private def c1082 : Certificate 15 105 := .split 12 c1061 c1062 c1081
private def c1083 : Certificate 15 105 := .bad {0,2,11}
private def c1084 : Certificate 15 105 := .bad {0,2,11}
private def c1085 : Certificate 15 105 := .split 11 c1082 c1083 c1084
private def c1086 : Certificate 15 105 := .split 8 c1059 c1060 c1085
private def c1087 : Certificate 15 105 := .split 5 c1057 c1058 c1086
private def c1088 : Certificate 15 105 := .split 2 c1031 c1056 c1087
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
private def c1105 : Certificate 15 105 := .bad {1,2,12}
private def c1106 : Certificate 15 105 := .bad {3,5,13}
private def c1107 : Certificate 15 105 := .bad {6,8,14}
private def c1108 : Certificate 15 105 := .bad {6,8,14}
private def c1109 : Certificate 15 105 := .leaf 79
private def c1110 : Certificate 15 105 := .split 14 c1107 c1108 c1109
private def c1111 : Certificate 15 105 := .bad {3,5,13}
private def c1112 : Certificate 15 105 := .split 13 c1106 c1110 c1111
private def c1113 : Certificate 15 105 := .bad {1,2,12}
private def c1114 : Certificate 15 105 := .split 12 c1105 c1112 c1113
private def c1115 : Certificate 15 105 := .bad {0,2,11}
private def c1116 : Certificate 15 105 := .split 11 c1104 c1114 c1115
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
private def c1132 : Certificate 15 105 := .bad {1,5,12}
private def c1133 : Certificate 15 105 := .bad {1,5,12}
private def c1134 : Certificate 15 105 := .split 12 c1131 c1132 c1133
private def c1135 : Certificate 15 105 := .bad {1,5,12}
private def c1136 : Certificate 15 105 := .bad {1,5,12}
private def c1137 : Certificate 15 105 := .bad {3,5,13}
private def c1138 : Certificate 15 105 := .bad {3,5,13}
private def c1139 : Certificate 15 105 := .leaf 98
private def c1140 : Certificate 15 105 := .split 13 c1137 c1138 c1139
private def c1141 : Certificate 15 105 := .split 12 c1135 c1136 c1140
private def c1142 : Certificate 15 105 := .bad {1,5,12}
private def c1143 : Certificate 15 105 := .bad {3,5,13}
private def c1144 : Certificate 15 105 := .leaf 38
private def c1145 : Certificate 15 105 := .bad {3,5,13}
private def c1146 : Certificate 15 105 := .split 13 c1143 c1144 c1145
private def c1147 : Certificate 15 105 := .bad {1,5,12}
private def c1148 : Certificate 15 105 := .split 12 c1142 c1146 c1147
private def c1149 : Certificate 15 105 := .split 5 c1134 c1141 c1148
private def c1150 : Certificate 15 105 := .bad {6,8,14}
private def c1151 : Certificate 15 105 := .bad {6,8,14}
private def c1152 : Certificate 15 105 := .split 14 c1149 c1150 c1151
private def c1153 : Certificate 15 105 := .split 11 c1126 c1127 c1152
private def c1154 : Certificate 15 105 := .bad {1,2,8}
private def c1155 : Certificate 15 105 := .bad {1,2,8}
private def c1156 : Certificate 15 105 := .split 8 c1153 c1154 c1155
private def c1157 : Certificate 15 105 := .bad {0,2,7}
private def c1158 : Certificate 15 105 := .split 7 c1125 c1156 c1157
private def c1159 : Certificate 15 105 := .bad {0,2,4}
private def c1160 : Certificate 15 105 := .split 4 c1124 c1158 c1159
private def c1161 : Certificate 15 105 := .bad {1,2,5}
private def c1162 : Certificate 15 105 := .bad {1,2,5}
private def c1163 : Certificate 15 105 := .bad {1,2,8}
private def c1164 : Certificate 15 105 := .bad {1,2,8}
private def c1165 : Certificate 15 105 := .bad {1,2,12}
private def c1166 : Certificate 15 105 := .bad {3,5,13}
private def c1167 : Certificate 15 105 := .bad {6,8,14}
private def c1168 : Certificate 15 105 := .leaf 62
private def c1169 : Certificate 15 105 := .bad {0,4,7}
private def c1170 : Certificate 15 105 := .bad {0,4,7}
private def c1171 : Certificate 15 105 := .split 7 c1168 c1169 c1170
private def c1172 : Certificate 15 105 := .bad {0,4,7}
private def c1173 : Certificate 15 105 := .leaf 23
private def c1174 : Certificate 15 105 := .bad {0,4,7}
private def c1175 : Certificate 15 105 := .split 7 c1172 c1173 c1174
private def c1176 : Certificate 15 105 := .bad {0,4,7}
private def c1177 : Certificate 15 105 := .bad {0,4,7}
private def c1178 : Certificate 15 105 := .leaf 11
private def c1179 : Certificate 15 105 := .split 7 c1176 c1177 c1178
private def c1180 : Certificate 15 105 := .split 4 c1171 c1175 c1179
private def c1181 : Certificate 15 105 := .bad {6,8,14}
private def c1182 : Certificate 15 105 := .split 14 c1167 c1180 c1181
private def c1183 : Certificate 15 105 := .bad {3,5,13}
private def c1184 : Certificate 15 105 := .split 13 c1166 c1182 c1183
private def c1185 : Certificate 15 105 := .bad {1,2,12}
private def c1186 : Certificate 15 105 := .split 12 c1165 c1184 c1185
private def c1187 : Certificate 15 105 := .bad {0,2,11}
private def c1188 : Certificate 15 105 := .bad {0,2,11}
private def c1189 : Certificate 15 105 := .split 11 c1186 c1187 c1188
private def c1190 : Certificate 15 105 := .split 8 c1163 c1164 c1189
private def c1191 : Certificate 15 105 := .split 5 c1161 c1162 c1190
private def c1192 : Certificate 15 105 := .split 2 c1123 c1160 c1191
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
private def c1203 : Certificate 15 105 := .bad {1,2,12}
private def c1204 : Certificate 15 105 := .bad {4,5,13}
private def c1205 : Certificate 15 105 := .bad {4,5,13}
private def c1206 : Certificate 15 105 := .bad {7,8,14}
private def c1207 : Certificate 15 105 := .bad {7,8,14}
private def c1208 : Certificate 15 105 := .leaf 87
private def c1209 : Certificate 15 105 := .bad {0,3,6}
private def c1210 : Certificate 15 105 := .bad {0,3,6}
private def c1211 : Certificate 15 105 := .split 6 c1208 c1209 c1210
private def c1212 : Certificate 15 105 := .bad {0,3,6}
private def c1213 : Certificate 15 105 := .leaf 88
private def c1214 : Certificate 15 105 := .bad {0,3,6}
private def c1215 : Certificate 15 105 := .split 6 c1212 c1213 c1214
private def c1216 : Certificate 15 105 := .bad {0,3,6}
private def c1217 : Certificate 15 105 := .bad {0,3,6}
private def c1218 : Certificate 15 105 := .leaf 89
private def c1219 : Certificate 15 105 := .split 6 c1216 c1217 c1218
private def c1220 : Certificate 15 105 := .split 3 c1211 c1215 c1219
private def c1221 : Certificate 15 105 := .split 14 c1206 c1207 c1220
private def c1222 : Certificate 15 105 := .split 13 c1204 c1205 c1221
private def c1223 : Certificate 15 105 := .bad {1,2,12}
private def c1224 : Certificate 15 105 := .split 12 c1203 c1222 c1223
private def c1225 : Certificate 15 105 := .bad {0,2,11}
private def c1226 : Certificate 15 105 := .split 11 c1202 c1224 c1225
private def c1227 : Certificate 15 105 := .bad {1,2,8}
private def c1228 : Certificate 15 105 := .split 8 c1201 c1226 c1227
private def c1229 : Certificate 15 105 := .bad {0,2,7}
private def c1230 : Certificate 15 105 := .split 7 c1200 c1228 c1229
private def c1231 : Certificate 15 105 := .bad {1,2,5}
private def c1232 : Certificate 15 105 := .split 5 c1199 c1230 c1231
private def c1233 : Certificate 15 105 := .bad {0,2,4}
private def c1234 : Certificate 15 105 := .split 4 c1198 c1232 c1233
private def c1235 : Certificate 15 105 := .bad {0,2,4}
private def c1236 : Certificate 15 105 := .bad {1,2,5}
private def c1237 : Certificate 15 105 := .bad {0,2,7}
private def c1238 : Certificate 15 105 := .bad {1,2,8}
private def c1239 : Certificate 15 105 := .bad {0,2,11}
private def c1240 : Certificate 15 105 := .bad {0,2,11}
private def c1241 : Certificate 15 105 := .bad {1,2,12}
private def c1242 : Certificate 15 105 := .bad {1,2,12}
private def c1243 : Certificate 15 105 := .bad {4,5,13}
private def c1244 : Certificate 15 105 := .bad {4,5,13}
private def c1245 : Certificate 15 105 := .bad {7,8,14}
private def c1246 : Certificate 15 105 := .bad {7,8,14}
private def c1247 : Certificate 15 105 := .leaf 102
private def c1248 : Certificate 15 105 := .bad {0,3,6}
private def c1249 : Certificate 15 105 := .bad {0,3,6}
private def c1250 : Certificate 15 105 := .split 6 c1247 c1248 c1249
private def c1251 : Certificate 15 105 := .bad {0,3,6}
private def c1252 : Certificate 15 105 := .leaf 103
private def c1253 : Certificate 15 105 := .bad {0,3,6}
private def c1254 : Certificate 15 105 := .split 6 c1251 c1252 c1253
private def c1255 : Certificate 15 105 := .bad {0,3,6}
private def c1256 : Certificate 15 105 := .bad {0,3,6}
private def c1257 : Certificate 15 105 := .leaf 104
private def c1258 : Certificate 15 105 := .split 6 c1255 c1256 c1257
private def c1259 : Certificate 15 105 := .split 3 c1250 c1254 c1258
private def c1260 : Certificate 15 105 := .split 14 c1245 c1246 c1259
private def c1261 : Certificate 15 105 := .split 13 c1243 c1244 c1260
private def c1262 : Certificate 15 105 := .split 12 c1241 c1242 c1261
private def c1263 : Certificate 15 105 := .split 11 c1239 c1240 c1262
private def c1264 : Certificate 15 105 := .bad {1,2,8}
private def c1265 : Certificate 15 105 := .split 8 c1238 c1263 c1264
private def c1266 : Certificate 15 105 := .bad {0,2,7}
private def c1267 : Certificate 15 105 := .split 7 c1237 c1265 c1266
private def c1268 : Certificate 15 105 := .bad {1,2,5}
private def c1269 : Certificate 15 105 := .split 5 c1236 c1267 c1268
private def c1270 : Certificate 15 105 := .bad {0,2,4}
private def c1271 : Certificate 15 105 := .split 4 c1235 c1269 c1270
private def c1272 : Certificate 15 105 := .leaf 51
private def c1273 : Certificate 15 105 := .bad {10,13,14}
private def c1274 : Certificate 15 105 := .bad {10,13,14}
private def c1275 : Certificate 15 105 := .split 14 c1272 c1273 c1274
private def c1276 : Certificate 15 105 := .bad {10,13,14}
private def c1277 : Certificate 15 105 := .leaf 66
private def c1278 : Certificate 15 105 := .bad {10,13,14}
private def c1279 : Certificate 15 105 := .split 14 c1276 c1277 c1278
private def c1280 : Certificate 15 105 := .bad {10,13,14}
private def c1281 : Certificate 15 105 := .bad {10,13,14}
private def c1282 : Certificate 15 105 := .leaf 27
private def c1283 : Certificate 15 105 := .split 14 c1280 c1281 c1282
private def c1284 : Certificate 15 105 := .split 13 c1275 c1279 c1283
private def c1285 : Certificate 15 105 := .bad {1,5,8}
private def c1286 : Certificate 15 105 := .bad {1,5,8}
private def c1287 : Certificate 15 105 := .split 8 c1284 c1285 c1286
private def c1288 : Certificate 15 105 := .bad {0,4,7}
private def c1289 : Certificate 15 105 := .bad {0,4,7}
private def c1290 : Certificate 15 105 := .split 7 c1287 c1288 c1289
private def c1291 : Certificate 15 105 := .bad {3,4,5}
private def c1292 : Certificate 15 105 := .bad {3,4,5}
private def c1293 : Certificate 15 105 := .split 5 c1290 c1291 c1292
private def c1294 : Certificate 15 105 := .bad {3,4,5}
private def c1295 : Certificate 15 105 := .bad {0,4,7}
private def c1296 : Certificate 15 105 := .bad {1,5,8}
private def c1297 : Certificate 15 105 := .bad {3,4,13}
private def c1298 : Certificate 15 105 := .bad {3,4,13}
private def c1299 : Certificate 15 105 := .bad {6,7,14}
private def c1300 : Certificate 15 105 := .bad {6,7,14}
private def c1301 : Certificate 15 105 := .leaf 42
private def c1302 : Certificate 15 105 := .split 14 c1299 c1300 c1301
private def c1303 : Certificate 15 105 := .split 13 c1297 c1298 c1302
private def c1304 : Certificate 15 105 := .bad {1,5,8}
private def c1305 : Certificate 15 105 := .split 8 c1296 c1303 c1304
private def c1306 : Certificate 15 105 := .bad {0,4,7}
private def c1307 : Certificate 15 105 := .split 7 c1295 c1305 c1306
private def c1308 : Certificate 15 105 := .bad {3,4,5}
private def c1309 : Certificate 15 105 := .split 5 c1294 c1307 c1308
private def c1310 : Certificate 15 105 := .bad {3,4,5}
private def c1311 : Certificate 15 105 := .bad {3,4,5}
private def c1312 : Certificate 15 105 := .bad {0,4,7}
private def c1313 : Certificate 15 105 := .bad {0,4,7}
private def c1314 : Certificate 15 105 := .bad {1,5,8}
private def c1315 : Certificate 15 105 := .bad {1,5,8}
private def c1316 : Certificate 15 105 := .bad {3,4,13}
private def c1317 : Certificate 15 105 := .bad {3,4,13}
private def c1318 : Certificate 15 105 := .bad {6,7,14}
private def c1319 : Certificate 15 105 := .bad {6,7,14}
private def c1320 : Certificate 15 105 := .leaf 3
private def c1321 : Certificate 15 105 := .split 14 c1318 c1319 c1320
private def c1322 : Certificate 15 105 := .split 13 c1316 c1317 c1321
private def c1323 : Certificate 15 105 := .split 8 c1314 c1315 c1322
private def c1324 : Certificate 15 105 := .split 7 c1312 c1313 c1323
private def c1325 : Certificate 15 105 := .split 5 c1310 c1311 c1324
private def c1326 : Certificate 15 105 := .split 4 c1293 c1309 c1325
private def c1327 : Certificate 15 105 := .bad {0,3,6}
private def c1328 : Certificate 15 105 := .bad {0,3,6}
private def c1329 : Certificate 15 105 := .split 6 c1326 c1327 c1328
private def c1330 : Certificate 15 105 := .bad {0,3,6}
private def c1331 : Certificate 15 105 := .bad {3,4,5}
private def c1332 : Certificate 15 105 := .bad {3,4,5}
private def c1333 : Certificate 15 105 := .bad {1,5,8}
private def c1334 : Certificate 15 105 := .bad {1,5,8}
private def c1335 : Certificate 15 105 := .bad {3,4,13}
private def c1336 : Certificate 15 105 := .bad {6,7,14}
private def c1337 : Certificate 15 105 := .leaf 61
private def c1338 : Certificate 15 105 := .bad {6,7,14}
private def c1339 : Certificate 15 105 := .split 14 c1336 c1337 c1338
private def c1340 : Certificate 15 105 := .bad {3,4,13}
private def c1341 : Certificate 15 105 := .split 13 c1335 c1339 c1340
private def c1342 : Certificate 15 105 := .split 8 c1333 c1334 c1341
private def c1343 : Certificate 15 105 := .bad {0,4,7}
private def c1344 : Certificate 15 105 := .bad {0,4,7}
private def c1345 : Certificate 15 105 := .split 7 c1342 c1343 c1344
private def c1346 : Certificate 15 105 := .split 5 c1331 c1332 c1345
private def c1347 : Certificate 15 105 := .bad {0,4,7}
private def c1348 : Certificate 15 105 := .leaf 50
private def c1349 : Certificate 15 105 := .bad {6,8,14}
private def c1350 : Certificate 15 105 := .bad {6,8,14}
private def c1351 : Certificate 15 105 := .split 14 c1348 c1349 c1350
private def c1352 : Certificate 15 105 := .bad {3,5,13}
private def c1353 : Certificate 15 105 := .bad {3,5,13}
private def c1354 : Certificate 15 105 := .split 13 c1351 c1352 c1353
private def c1355 : Certificate 15 105 := .bad {1,5,8}
private def c1356 : Certificate 15 105 := .bad {1,5,8}
private def c1357 : Certificate 15 105 := .split 8 c1354 c1355 c1356
private def c1358 : Certificate 15 105 := .bad {1,5,8}
private def c1359 : Certificate 15 105 := .bad {3,5,13}
private def c1360 : Certificate 15 105 := .bad {3,5,13}
private def c1361 : Certificate 15 105 := .bad {6,8,14}
private def c1362 : Certificate 15 105 := .bad {6,8,14}
private def c1363 : Certificate 15 105 := .leaf 43
private def c1364 : Certificate 15 105 := .split 14 c1361 c1362 c1363
private def c1365 : Certificate 15 105 := .split 13 c1359 c1360 c1364
private def c1366 : Certificate 15 105 := .bad {1,5,8}
private def c1367 : Certificate 15 105 := .split 8 c1358 c1365 c1366
private def c1368 : Certificate 15 105 := .bad {1,5,8}
private def c1369 : Certificate 15 105 := .bad {1,5,8}
private def c1370 : Certificate 15 105 := .bad {3,5,13}
private def c1371 : Certificate 15 105 := .bad {6,8,14}
private def c1372 : Certificate 15 105 := .leaf 22
private def c1373 : Certificate 15 105 := .bad {6,8,14}
private def c1374 : Certificate 15 105 := .split 14 c1371 c1372 c1373
private def c1375 : Certificate 15 105 := .bad {3,5,13}
private def c1376 : Certificate 15 105 := .split 13 c1370 c1374 c1375
private def c1377 : Certificate 15 105 := .split 8 c1368 c1369 c1376
private def c1378 : Certificate 15 105 := .split 5 c1357 c1367 c1377
private def c1379 : Certificate 15 105 := .bad {0,4,7}
private def c1380 : Certificate 15 105 := .split 7 c1347 c1378 c1379
private def c1381 : Certificate 15 105 := .bad {3,4,5}
private def c1382 : Certificate 15 105 := .bad {3,4,5}
private def c1383 : Certificate 15 105 := .bad {0,4,7}
private def c1384 : Certificate 15 105 := .bad {0,4,7}
private def c1385 : Certificate 15 105 := .bad {1,5,8}
private def c1386 : Certificate 15 105 := .bad {1,5,8}
private def c1387 : Certificate 15 105 := .bad {3,4,13}
private def c1388 : Certificate 15 105 := .bad {6,7,14}
private def c1389 : Certificate 15 105 := .leaf 10
private def c1390 : Certificate 15 105 := .bad {6,7,14}
private def c1391 : Certificate 15 105 := .split 14 c1388 c1389 c1390
private def c1392 : Certificate 15 105 := .bad {3,4,13}
private def c1393 : Certificate 15 105 := .split 13 c1387 c1391 c1392
private def c1394 : Certificate 15 105 := .split 8 c1385 c1386 c1393
private def c1395 : Certificate 15 105 := .split 7 c1383 c1384 c1394
private def c1396 : Certificate 15 105 := .split 5 c1381 c1382 c1395
private def c1397 : Certificate 15 105 := .split 4 c1346 c1380 c1396
private def c1398 : Certificate 15 105 := .bad {0,3,6}
private def c1399 : Certificate 15 105 := .split 6 c1330 c1397 c1398
private def c1400 : Certificate 15 105 := .bad {0,3,6}
private def c1401 : Certificate 15 105 := .bad {0,3,6}
private def c1402 : Certificate 15 105 := .bad {3,4,5}
private def c1403 : Certificate 15 105 := .bad {1,5,8}
private def c1404 : Certificate 15 105 := .bad {3,4,13}
private def c1405 : Certificate 15 105 := .bad {6,7,14}
private def c1406 : Certificate 15 105 := .leaf 65
private def c1407 : Certificate 15 105 := .bad {6,7,14}
private def c1408 : Certificate 15 105 := .split 14 c1405 c1406 c1407
private def c1409 : Certificate 15 105 := .bad {3,4,13}
private def c1410 : Certificate 15 105 := .split 13 c1404 c1408 c1409
private def c1411 : Certificate 15 105 := .bad {1,5,8}
private def c1412 : Certificate 15 105 := .split 8 c1403 c1410 c1411
private def c1413 : Certificate 15 105 := .bad {0,4,7}
private def c1414 : Certificate 15 105 := .bad {0,4,7}
private def c1415 : Certificate 15 105 := .split 7 c1412 c1413 c1414
private def c1416 : Certificate 15 105 := .bad {3,4,5}
private def c1417 : Certificate 15 105 := .split 5 c1402 c1415 c1416
private def c1418 : Certificate 15 105 := .bad {3,4,5}
private def c1419 : Certificate 15 105 := .bad {0,4,7}
private def c1420 : Certificate 15 105 := .bad {1,5,8}
private def c1421 : Certificate 15 105 := .bad {3,4,13}
private def c1422 : Certificate 15 105 := .bad {3,4,13}
private def c1423 : Certificate 15 105 := .bad {6,7,14}
private def c1424 : Certificate 15 105 := .bad {6,7,14}
private def c1425 : Certificate 15 105 := .leaf 44
private def c1426 : Certificate 15 105 := .split 14 c1423 c1424 c1425
private def c1427 : Certificate 15 105 := .split 13 c1421 c1422 c1426
private def c1428 : Certificate 15 105 := .bad {1,5,8}
private def c1429 : Certificate 15 105 := .split 8 c1420 c1427 c1428
private def c1430 : Certificate 15 105 := .bad {0,4,7}
private def c1431 : Certificate 15 105 := .split 7 c1419 c1429 c1430
private def c1432 : Certificate 15 105 := .bad {3,4,5}
private def c1433 : Certificate 15 105 := .split 5 c1418 c1431 c1432
private def c1434 : Certificate 15 105 := .bad {0,4,7}
private def c1435 : Certificate 15 105 := .bad {0,4,7}
private def c1436 : Certificate 15 105 := .leaf 46
private def c1437 : Certificate 15 105 := .bad {1,5,8}
private def c1438 : Certificate 15 105 := .bad {1,5,8}
private def c1439 : Certificate 15 105 := .split 8 c1436 c1437 c1438
private def c1440 : Certificate 15 105 := .bad {1,5,8}
private def c1441 : Certificate 15 105 := .leaf 25
private def c1442 : Certificate 15 105 := .bad {1,5,8}
private def c1443 : Certificate 15 105 := .split 8 c1440 c1441 c1442
private def c1444 : Certificate 15 105 := .bad {1,5,8}
private def c1445 : Certificate 15 105 := .bad {1,5,8}
private def c1446 : Certificate 15 105 := .leaf 7
private def c1447 : Certificate 15 105 := .split 8 c1444 c1445 c1446
private def c1448 : Certificate 15 105 := .split 5 c1439 c1443 c1447
private def c1449 : Certificate 15 105 := .bad {6,7,14}
private def c1450 : Certificate 15 105 := .bad {6,7,14}
private def c1451 : Certificate 15 105 := .split 14 c1448 c1449 c1450
private def c1452 : Certificate 15 105 := .bad {3,4,13}
private def c1453 : Certificate 15 105 := .bad {3,4,13}
private def c1454 : Certificate 15 105 := .split 13 c1451 c1452 c1453
private def c1455 : Certificate 15 105 := .split 7 c1434 c1435 c1454
private def c1456 : Certificate 15 105 := .split 4 c1417 c1433 c1455
private def c1457 : Certificate 15 105 := .split 6 c1400 c1401 c1456
private def c1458 : Certificate 15 105 := .split 3 c1329 c1399 c1457
private def c1459 : Certificate 15 105 := .bad {1,2,12}
private def c1460 : Certificate 15 105 := .bad {1,2,12}
private def c1461 : Certificate 15 105 := .split 12 c1458 c1459 c1460
private def c1462 : Certificate 15 105 := .bad {0,2,11}
private def c1463 : Certificate 15 105 := .bad {0,2,11}
private def c1464 : Certificate 15 105 := .split 11 c1461 c1462 c1463
private def c1465 : Certificate 15 105 := .split 2 c1234 c1271 c1464
private def c1466 : Certificate 15 105 := .bad {0,1,10}
private def c1467 : Certificate 15 105 := .bad {0,1,10}
private def c1468 : Certificate 15 105 := .split 10 c1465 c1466 c1467
private def c1469 : Certificate 15 105 := .split 1 c1094 c1197 c1468
private def c1470 : Certificate 15 105 := .split 0 c495 c991 c1469

def SixHole9Certificate : Certificate 15 105 := c1470

private def p1470 : Fin 15 → Option (Fin 3) := fun _ => none
private def p495 : Fin 15 → Option (Fin 3) := Function.update p1470 0 (some 0)
private def p282 : Fin 15 → Option (Fin 3) := Function.update p495 1 (some 0)
private def p279 : Fin 15 → Option (Fin 3) := Function.update p282 3 (some 0)
private def p192 : Fin 15 → Option (Fin 3) := Function.update p279 2 (some 0)
private def p189 : Fin 15 → Option (Fin 3) := Function.update p192 4 (some 0)
private def p186 : Fin 15 → Option (Fin 3) := Function.update p189 5 (some 0)
private def p57 : Fin 15 → Option (Fin 3) := Function.update p186 6 (some 0)
private def p54 : Fin 15 → Option (Fin 3) := Function.update p57 10 (some 0)
private def p21 : Fin 15 → Option (Fin 3) := Function.update p54 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkCertificateUsing sixRows domain allow p21 c21 = true := by
  decide +kernel

private def p37 : Fin 15 → Option (Fin 3) := Function.update p54 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkCertificateUsing sixRows domain allow p37 c37 = true := by
  decide +kernel

private def p53 : Fin 15 → Option (Fin 3) := Function.update p54 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkCertificateUsing sixRows domain allow p53 c53 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkCertificateUsing sixRows domain allow p54 c54 = true := by
  change (checkCertificateUsing sixRows domain allow p21 c21 && checkCertificateUsing sixRows domain allow p37 c37 && checkCertificateUsing sixRows domain allow p53 c53) = true
  simp only [checked21, checked37, checked53] <;> rfl

private def p55 : Fin 15 → Option (Fin 3) := Function.update p57 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkCertificateUsing sixRows domain allow p55 c55 = true := by
  decide +kernel

private def p56 : Fin 15 → Option (Fin 3) := Function.update p57 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkCertificateUsing sixRows domain allow p56 c56 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked57 : checkCertificateUsing sixRows domain allow p57 c57 = true := by
  change (checkCertificateUsing sixRows domain allow p54 c54 && checkCertificateUsing sixRows domain allow p55 c55 && checkCertificateUsing sixRows domain allow p56 c56) = true
  simp only [checked54, checked55, checked56] <;> rfl

private def p121 : Fin 15 → Option (Fin 3) := Function.update p186 6 (some 1)
private def p58 : Fin 15 → Option (Fin 3) := Function.update p121 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked58 : checkCertificateUsing sixRows domain allow p58 c58 = true := by
  decide +kernel

private def p119 : Fin 15 → Option (Fin 3) := Function.update p121 10 (some 1)
private def p74 : Fin 15 → Option (Fin 3) := Function.update p119 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked74 : checkCertificateUsing sixRows domain allow p74 c74 = true := by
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
  change (checkCertificateUsing sixRows domain allow p74 c74 && checkCertificateUsing sixRows domain allow p102 c102 && checkCertificateUsing sixRows domain allow p118 c118) = true
  simp only [checked74, checked102, checked118] <;> rfl

private def p120 : Fin 15 → Option (Fin 3) := Function.update p121 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked120 : checkCertificateUsing sixRows domain allow p120 c120 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked121 : checkCertificateUsing sixRows domain allow p121 c121 = true := by
  change (checkCertificateUsing sixRows domain allow p58 c58 && checkCertificateUsing sixRows domain allow p119 c119 && checkCertificateUsing sixRows domain allow p120 c120) = true
  simp only [checked58, checked119, checked120] <;> rfl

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
  change (checkCertificateUsing sixRows domain allow p57 c57 && checkCertificateUsing sixRows domain allow p121 c121 && checkCertificateUsing sixRows domain allow p185 c185) = true
  simp only [checked57, checked121, checked185] <;> rfl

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

private def p391 : Fin 15 → Option (Fin 3) := Function.update p495 1 (some 1)
private def p283 : Fin 15 → Option (Fin 3) := Function.update p391 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked283 : checkCertificateUsing sixRows domain allow p283 c283 = true := by
  decide +kernel

private def p389 : Fin 15 → Option (Fin 3) := Function.update p391 3 (some 1)
private def p284 : Fin 15 → Option (Fin 3) := Function.update p389 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked284 : checkCertificateUsing sixRows domain allow p284 c284 = true := by
  decide +kernel

private def p285 : Fin 15 → Option (Fin 3) := Function.update p389 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked285 : checkCertificateUsing sixRows domain allow p285 c285 = true := by
  decide +kernel

private def p388 : Fin 15 → Option (Fin 3) := Function.update p389 6 (some 2)
private def p286 : Fin 15 → Option (Fin 3) := Function.update p388 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked286 : checkCertificateUsing sixRows domain allow p286 c286 = true := by
  decide +kernel

private def p287 : Fin 15 → Option (Fin 3) := Function.update p388 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked287 : checkCertificateUsing sixRows domain allow p287 c287 = true := by
  decide +kernel

private def p387 : Fin 15 → Option (Fin 3) := Function.update p388 10 (some 2)
private def p324 : Fin 15 → Option (Fin 3) := Function.update p387 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked324 : checkCertificateUsing sixRows domain allow p324 c324 = true := by
  decide +kernel

private def p361 : Fin 15 → Option (Fin 3) := Function.update p387 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked361 : checkCertificateUsing sixRows domain allow p361 c361 = true := by
  decide +kernel

private def p386 : Fin 15 → Option (Fin 3) := Function.update p387 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked386 : checkCertificateUsing sixRows domain allow p386 c386 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked387 : checkCertificateUsing sixRows domain allow p387 c387 = true := by
  change (checkCertificateUsing sixRows domain allow p324 c324 && checkCertificateUsing sixRows domain allow p361 c361 && checkCertificateUsing sixRows domain allow p386 c386) = true
  simp only [checked324, checked361, checked386] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked388 : checkCertificateUsing sixRows domain allow p388 c388 = true := by
  change (checkCertificateUsing sixRows domain allow p286 c286 && checkCertificateUsing sixRows domain allow p287 c287 && checkCertificateUsing sixRows domain allow p387 c387) = true
  simp only [checked286, checked287, checked387] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked389 : checkCertificateUsing sixRows domain allow p389 c389 = true := by
  change (checkCertificateUsing sixRows domain allow p284 c284 && checkCertificateUsing sixRows domain allow p285 c285 && checkCertificateUsing sixRows domain allow p388 c388) = true
  simp only [checked284, checked285, checked388] <;> rfl

private def p390 : Fin 15 → Option (Fin 3) := Function.update p391 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked390 : checkCertificateUsing sixRows domain allow p390 c390 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked391 : checkCertificateUsing sixRows domain allow p391 c391 = true := by
  change (checkCertificateUsing sixRows domain allow p283 c283 && checkCertificateUsing sixRows domain allow p389 c389 && checkCertificateUsing sixRows domain allow p390 c390) = true
  simp only [checked283, checked389, checked390] <;> rfl

private def p494 : Fin 15 → Option (Fin 3) := Function.update p495 1 (some 2)
private def p392 : Fin 15 → Option (Fin 3) := Function.update p494 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked392 : checkCertificateUsing sixRows domain allow p392 c392 = true := by
  decide +kernel

private def p393 : Fin 15 → Option (Fin 3) := Function.update p494 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked393 : checkCertificateUsing sixRows domain allow p393 c393 = true := by
  decide +kernel

private def p493 : Fin 15 → Option (Fin 3) := Function.update p494 3 (some 2)
private def p394 : Fin 15 → Option (Fin 3) := Function.update p493 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked394 : checkCertificateUsing sixRows domain allow p394 c394 = true := by
  decide +kernel

private def p395 : Fin 15 → Option (Fin 3) := Function.update p493 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked395 : checkCertificateUsing sixRows domain allow p395 c395 = true := by
  decide +kernel

private def p492 : Fin 15 → Option (Fin 3) := Function.update p493 6 (some 2)
private def p396 : Fin 15 → Option (Fin 3) := Function.update p492 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked396 : checkCertificateUsing sixRows domain allow p396 c396 = true := by
  decide +kernel

private def p397 : Fin 15 → Option (Fin 3) := Function.update p492 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked397 : checkCertificateUsing sixRows domain allow p397 c397 = true := by
  decide +kernel

private def p491 : Fin 15 → Option (Fin 3) := Function.update p492 10 (some 2)
private def p434 : Fin 15 → Option (Fin 3) := Function.update p491 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked434 : checkCertificateUsing sixRows domain allow p434 c434 = true := by
  decide +kernel

private def p459 : Fin 15 → Option (Fin 3) := Function.update p491 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked459 : checkCertificateUsing sixRows domain allow p459 c459 = true := by
  decide +kernel

private def p490 : Fin 15 → Option (Fin 3) := Function.update p491 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked490 : checkCertificateUsing sixRows domain allow p490 c490 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked491 : checkCertificateUsing sixRows domain allow p491 c491 = true := by
  change (checkCertificateUsing sixRows domain allow p434 c434 && checkCertificateUsing sixRows domain allow p459 c459 && checkCertificateUsing sixRows domain allow p490 c490) = true
  simp only [checked434, checked459, checked490] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked492 : checkCertificateUsing sixRows domain allow p492 c492 = true := by
  change (checkCertificateUsing sixRows domain allow p396 c396 && checkCertificateUsing sixRows domain allow p397 c397 && checkCertificateUsing sixRows domain allow p491 c491) = true
  simp only [checked396, checked397, checked491] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked493 : checkCertificateUsing sixRows domain allow p493 c493 = true := by
  change (checkCertificateUsing sixRows domain allow p394 c394 && checkCertificateUsing sixRows domain allow p395 c395 && checkCertificateUsing sixRows domain allow p492 c492) = true
  simp only [checked394, checked395, checked492] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked494 : checkCertificateUsing sixRows domain allow p494 c494 = true := by
  change (checkCertificateUsing sixRows domain allow p392 c392 && checkCertificateUsing sixRows domain allow p393 c393 && checkCertificateUsing sixRows domain allow p493 c493) = true
  simp only [checked392, checked393, checked493] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked495 : checkCertificateUsing sixRows domain allow p495 c495 = true := by
  change (checkCertificateUsing sixRows domain allow p282 c282 && checkCertificateUsing sixRows domain allow p391 c391 && checkCertificateUsing sixRows domain allow p494 c494) = true
  simp only [checked282, checked391, checked494] <;> rfl

private def p991 : Fin 15 → Option (Fin 3) := Function.update p1470 0 (some 1)
private def p604 : Fin 15 → Option (Fin 3) := Function.update p991 1 (some 0)
private def p496 : Fin 15 → Option (Fin 3) := Function.update p604 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked496 : checkCertificateUsing sixRows domain allow p496 c496 = true := by
  decide +kernel

private def p497 : Fin 15 → Option (Fin 3) := Function.update p604 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked497 : checkCertificateUsing sixRows domain allow p497 c497 = true := by
  decide +kernel

private def p603 : Fin 15 → Option (Fin 3) := Function.update p604 3 (some 2)
private def p498 : Fin 15 → Option (Fin 3) := Function.update p603 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked498 : checkCertificateUsing sixRows domain allow p498 c498 = true := by
  decide +kernel

private def p601 : Fin 15 → Option (Fin 3) := Function.update p603 6 (some 1)
private def p499 : Fin 15 → Option (Fin 3) := Function.update p601 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked499 : checkCertificateUsing sixRows domain allow p499 c499 = true := by
  decide +kernel

private def p599 : Fin 15 → Option (Fin 3) := Function.update p601 10 (some 1)
private def p536 : Fin 15 → Option (Fin 3) := Function.update p599 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked536 : checkCertificateUsing sixRows domain allow p536 c536 = true := by
  decide +kernel

private def p573 : Fin 15 → Option (Fin 3) := Function.update p599 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked573 : checkCertificateUsing sixRows domain allow p573 c573 = true := by
  decide +kernel

private def p598 : Fin 15 → Option (Fin 3) := Function.update p599 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked598 : checkCertificateUsing sixRows domain allow p598 c598 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked599 : checkCertificateUsing sixRows domain allow p599 c599 = true := by
  change (checkCertificateUsing sixRows domain allow p536 c536 && checkCertificateUsing sixRows domain allow p573 c573 && checkCertificateUsing sixRows domain allow p598 c598) = true
  simp only [checked536, checked573, checked598] <;> rfl

private def p600 : Fin 15 → Option (Fin 3) := Function.update p601 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked600 : checkCertificateUsing sixRows domain allow p600 c600 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked601 : checkCertificateUsing sixRows domain allow p601 c601 = true := by
  change (checkCertificateUsing sixRows domain allow p499 c499 && checkCertificateUsing sixRows domain allow p599 c599 && checkCertificateUsing sixRows domain allow p600 c600) = true
  simp only [checked499, checked599, checked600] <;> rfl

private def p602 : Fin 15 → Option (Fin 3) := Function.update p603 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked602 : checkCertificateUsing sixRows domain allow p602 c602 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked603 : checkCertificateUsing sixRows domain allow p603 c603 = true := by
  change (checkCertificateUsing sixRows domain allow p498 c498 && checkCertificateUsing sixRows domain allow p601 c601 && checkCertificateUsing sixRows domain allow p602 c602) = true
  simp only [checked498, checked601, checked602] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked604 : checkCertificateUsing sixRows domain allow p604 c604 = true := by
  change (checkCertificateUsing sixRows domain allow p496 c496 && checkCertificateUsing sixRows domain allow p497 c497 && checkCertificateUsing sixRows domain allow p603 c603) = true
  simp only [checked496, checked497, checked603] <;> rfl

private def p887 : Fin 15 → Option (Fin 3) := Function.update p991 1 (some 1)
private def p884 : Fin 15 → Option (Fin 3) := Function.update p887 6 (some 0)
private def p647 : Fin 15 → Option (Fin 3) := Function.update p884 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked647 : checkCertificateUsing sixRows domain allow p647 c647 = true := by
  decide +kernel

private def p840 : Fin 15 → Option (Fin 3) := Function.update p884 2 (some 1)
private def p837 : Fin 15 → Option (Fin 3) := Function.update p840 7 (some 0)
private def p834 : Fin 15 → Option (Fin 3) := Function.update p837 8 (some 0)
private def p705 : Fin 15 → Option (Fin 3) := Function.update p834 3 (some 0)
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

private def p769 : Fin 15 → Option (Fin 3) := Function.update p834 3 (some 1)
private def p706 : Fin 15 → Option (Fin 3) := Function.update p769 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked706 : checkCertificateUsing sixRows domain allow p706 c706 = true := by
  decide +kernel

private def p707 : Fin 15 → Option (Fin 3) := Function.update p769 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked707 : checkCertificateUsing sixRows domain allow p707 c707 = true := by
  decide +kernel

private def p768 : Fin 15 → Option (Fin 3) := Function.update p769 10 (some 2)
private def p723 : Fin 15 → Option (Fin 3) := Function.update p768 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked723 : checkCertificateUsing sixRows domain allow p723 c723 = true := by
  decide +kernel

private def p751 : Fin 15 → Option (Fin 3) := Function.update p768 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked751 : checkCertificateUsing sixRows domain allow p751 c751 = true := by
  decide +kernel

private def p767 : Fin 15 → Option (Fin 3) := Function.update p768 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked767 : checkCertificateUsing sixRows domain allow p767 c767 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked768 : checkCertificateUsing sixRows domain allow p768 c768 = true := by
  change (checkCertificateUsing sixRows domain allow p723 c723 && checkCertificateUsing sixRows domain allow p751 c751 && checkCertificateUsing sixRows domain allow p767 c767) = true
  simp only [checked723, checked751, checked767] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked769 : checkCertificateUsing sixRows domain allow p769 c769 = true := by
  change (checkCertificateUsing sixRows domain allow p706 c706 && checkCertificateUsing sixRows domain allow p707 c707 && checkCertificateUsing sixRows domain allow p768 c768) = true
  simp only [checked706, checked707, checked768] <;> rfl

private def p833 : Fin 15 → Option (Fin 3) := Function.update p834 3 (some 2)
private def p770 : Fin 15 → Option (Fin 3) := Function.update p833 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked770 : checkCertificateUsing sixRows domain allow p770 c770 = true := by
  decide +kernel

private def p831 : Fin 15 → Option (Fin 3) := Function.update p833 10 (some 1)
private def p786 : Fin 15 → Option (Fin 3) := Function.update p831 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked786 : checkCertificateUsing sixRows domain allow p786 c786 = true := by
  decide +kernel

private def p802 : Fin 15 → Option (Fin 3) := Function.update p831 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked802 : checkCertificateUsing sixRows domain allow p802 c802 = true := by
  decide +kernel

private def p830 : Fin 15 → Option (Fin 3) := Function.update p831 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked830 : checkCertificateUsing sixRows domain allow p830 c830 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked831 : checkCertificateUsing sixRows domain allow p831 c831 = true := by
  change (checkCertificateUsing sixRows domain allow p786 c786 && checkCertificateUsing sixRows domain allow p802 c802 && checkCertificateUsing sixRows domain allow p830 c830) = true
  simp only [checked786, checked802, checked830] <;> rfl

private def p832 : Fin 15 → Option (Fin 3) := Function.update p833 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked832 : checkCertificateUsing sixRows domain allow p832 c832 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked833 : checkCertificateUsing sixRows domain allow p833 c833 = true := by
  change (checkCertificateUsing sixRows domain allow p770 c770 && checkCertificateUsing sixRows domain allow p831 c831 && checkCertificateUsing sixRows domain allow p832 c832) = true
  simp only [checked770, checked831, checked832] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked834 : checkCertificateUsing sixRows domain allow p834 c834 = true := by
  change (checkCertificateUsing sixRows domain allow p705 c705 && checkCertificateUsing sixRows domain allow p769 c769 && checkCertificateUsing sixRows domain allow p833 c833) = true
  simp only [checked705, checked769, checked833] <;> rfl

private def p835 : Fin 15 → Option (Fin 3) := Function.update p837 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked835 : checkCertificateUsing sixRows domain allow p835 c835 = true := by
  decide +kernel

private def p836 : Fin 15 → Option (Fin 3) := Function.update p837 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked836 : checkCertificateUsing sixRows domain allow p836 c836 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked837 : checkCertificateUsing sixRows domain allow p837 c837 = true := by
  change (checkCertificateUsing sixRows domain allow p834 c834 && checkCertificateUsing sixRows domain allow p835 c835 && checkCertificateUsing sixRows domain allow p836 c836) = true
  simp only [checked834, checked835, checked836] <;> rfl

private def p838 : Fin 15 → Option (Fin 3) := Function.update p840 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked838 : checkCertificateUsing sixRows domain allow p838 c838 = true := by
  decide +kernel

private def p839 : Fin 15 → Option (Fin 3) := Function.update p840 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked839 : checkCertificateUsing sixRows domain allow p839 c839 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked840 : checkCertificateUsing sixRows domain allow p840 c840 = true := by
  change (checkCertificateUsing sixRows domain allow p837 c837 && checkCertificateUsing sixRows domain allow p838 c838 && checkCertificateUsing sixRows domain allow p839 c839) = true
  simp only [checked837, checked838, checked839] <;> rfl

private def p883 : Fin 15 → Option (Fin 3) := Function.update p884 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked883 : checkCertificateUsing sixRows domain allow p883 c883 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked884 : checkCertificateUsing sixRows domain allow p884 c884 = true := by
  change (checkCertificateUsing sixRows domain allow p647 c647 && checkCertificateUsing sixRows domain allow p840 c840 && checkCertificateUsing sixRows domain allow p883 c883) = true
  simp only [checked647, checked840, checked883] <;> rfl

private def p885 : Fin 15 → Option (Fin 3) := Function.update p887 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked885 : checkCertificateUsing sixRows domain allow p885 c885 = true := by
  decide +kernel

private def p886 : Fin 15 → Option (Fin 3) := Function.update p887 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked886 : checkCertificateUsing sixRows domain allow p886 c886 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked887 : checkCertificateUsing sixRows domain allow p887 c887 = true := by
  change (checkCertificateUsing sixRows domain allow p884 c884 && checkCertificateUsing sixRows domain allow p885 c885 && checkCertificateUsing sixRows domain allow p886 c886) = true
  simp only [checked884, checked885, checked886] <;> rfl

private def p990 : Fin 15 → Option (Fin 3) := Function.update p991 1 (some 2)
private def p888 : Fin 15 → Option (Fin 3) := Function.update p990 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked888 : checkCertificateUsing sixRows domain allow p888 c888 = true := by
  decide +kernel

private def p889 : Fin 15 → Option (Fin 3) := Function.update p990 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked889 : checkCertificateUsing sixRows domain allow p889 c889 = true := by
  decide +kernel

private def p989 : Fin 15 → Option (Fin 3) := Function.update p990 3 (some 2)
private def p890 : Fin 15 → Option (Fin 3) := Function.update p989 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked890 : checkCertificateUsing sixRows domain allow p890 c890 = true := by
  decide +kernel

private def p891 : Fin 15 → Option (Fin 3) := Function.update p989 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked891 : checkCertificateUsing sixRows domain allow p891 c891 = true := by
  decide +kernel

private def p988 : Fin 15 → Option (Fin 3) := Function.update p989 6 (some 2)
private def p892 : Fin 15 → Option (Fin 3) := Function.update p988 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked892 : checkCertificateUsing sixRows domain allow p892 c892 = true := by
  decide +kernel

private def p986 : Fin 15 → Option (Fin 3) := Function.update p988 10 (some 1)
private def p917 : Fin 15 → Option (Fin 3) := Function.update p986 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked917 : checkCertificateUsing sixRows domain allow p917 c917 = true := by
  decide +kernel

private def p954 : Fin 15 → Option (Fin 3) := Function.update p986 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked954 : checkCertificateUsing sixRows domain allow p954 c954 = true := by
  decide +kernel

private def p985 : Fin 15 → Option (Fin 3) := Function.update p986 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked985 : checkCertificateUsing sixRows domain allow p985 c985 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked986 : checkCertificateUsing sixRows domain allow p986 c986 = true := by
  change (checkCertificateUsing sixRows domain allow p917 c917 && checkCertificateUsing sixRows domain allow p954 c954 && checkCertificateUsing sixRows domain allow p985 c985) = true
  simp only [checked917, checked954, checked985] <;> rfl

private def p987 : Fin 15 → Option (Fin 3) := Function.update p988 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked987 : checkCertificateUsing sixRows domain allow p987 c987 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked988 : checkCertificateUsing sixRows domain allow p988 c988 = true := by
  change (checkCertificateUsing sixRows domain allow p892 c892 && checkCertificateUsing sixRows domain allow p986 c986 && checkCertificateUsing sixRows domain allow p987 c987) = true
  simp only [checked892, checked986, checked987] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked989 : checkCertificateUsing sixRows domain allow p989 c989 = true := by
  change (checkCertificateUsing sixRows domain allow p890 c890 && checkCertificateUsing sixRows domain allow p891 c891 && checkCertificateUsing sixRows domain allow p988 c988) = true
  simp only [checked890, checked891, checked988] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked990 : checkCertificateUsing sixRows domain allow p990 c990 = true := by
  change (checkCertificateUsing sixRows domain allow p888 c888 && checkCertificateUsing sixRows domain allow p889 c889 && checkCertificateUsing sixRows domain allow p989 c989) = true
  simp only [checked888, checked889, checked989] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked991 : checkCertificateUsing sixRows domain allow p991 c991 = true := by
  change (checkCertificateUsing sixRows domain allow p604 c604 && checkCertificateUsing sixRows domain allow p887 c887 && checkCertificateUsing sixRows domain allow p990 c990) = true
  simp only [checked604, checked887, checked990] <;> rfl

private def p1469 : Fin 15 → Option (Fin 3) := Function.update p1470 0 (some 2)
private def p1094 : Fin 15 → Option (Fin 3) := Function.update p1469 1 (some 0)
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
private def p1031 : Fin 15 → Option (Fin 3) := Function.update p1088 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1031 : checkCertificateUsing sixRows domain allow p1031 c1031 = true := by
  decide +kernel

private def p1056 : Fin 15 → Option (Fin 3) := Function.update p1088 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1056 : checkCertificateUsing sixRows domain allow p1056 c1056 = true := by
  decide +kernel

private def p1087 : Fin 15 → Option (Fin 3) := Function.update p1088 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1087 : checkCertificateUsing sixRows domain allow p1087 c1087 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1088 : checkCertificateUsing sixRows domain allow p1088 c1088 = true := by
  change (checkCertificateUsing sixRows domain allow p1031 c1031 && checkCertificateUsing sixRows domain allow p1056 c1056 && checkCertificateUsing sixRows domain allow p1087 c1087) = true
  simp only [checked1031, checked1056, checked1087] <;> rfl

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

private def p1197 : Fin 15 → Option (Fin 3) := Function.update p1469 1 (some 1)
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

private def p1160 : Fin 15 → Option (Fin 3) := Function.update p1192 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1160 : checkCertificateUsing sixRows domain allow p1160 c1160 = true := by
  decide +kernel

private def p1191 : Fin 15 → Option (Fin 3) := Function.update p1192 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1191 : checkCertificateUsing sixRows domain allow p1191 c1191 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1192 : checkCertificateUsing sixRows domain allow p1192 c1192 = true := by
  change (checkCertificateUsing sixRows domain allow p1123 c1123 && checkCertificateUsing sixRows domain allow p1160 c1160 && checkCertificateUsing sixRows domain allow p1191 c1191) = true
  simp only [checked1123, checked1160, checked1191] <;> rfl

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

private def p1468 : Fin 15 → Option (Fin 3) := Function.update p1469 1 (some 2)
private def p1465 : Fin 15 → Option (Fin 3) := Function.update p1468 10 (some 0)
private def p1234 : Fin 15 → Option (Fin 3) := Function.update p1465 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1234 : checkCertificateUsing sixRows domain allow p1234 c1234 = true := by
  decide +kernel

private def p1271 : Fin 15 → Option (Fin 3) := Function.update p1465 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1271 : checkCertificateUsing sixRows domain allow p1271 c1271 = true := by
  decide +kernel

private def p1464 : Fin 15 → Option (Fin 3) := Function.update p1465 2 (some 2)
private def p1461 : Fin 15 → Option (Fin 3) := Function.update p1464 11 (some 0)
private def p1458 : Fin 15 → Option (Fin 3) := Function.update p1461 12 (some 0)
private def p1329 : Fin 15 → Option (Fin 3) := Function.update p1458 3 (some 0)
private def p1326 : Fin 15 → Option (Fin 3) := Function.update p1329 6 (some 0)
private def p1293 : Fin 15 → Option (Fin 3) := Function.update p1326 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1293 : checkCertificateUsing sixRows domain allow p1293 c1293 = true := by
  decide +kernel

private def p1309 : Fin 15 → Option (Fin 3) := Function.update p1326 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1309 : checkCertificateUsing sixRows domain allow p1309 c1309 = true := by
  decide +kernel

private def p1325 : Fin 15 → Option (Fin 3) := Function.update p1326 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1325 : checkCertificateUsing sixRows domain allow p1325 c1325 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1326 : checkCertificateUsing sixRows domain allow p1326 c1326 = true := by
  change (checkCertificateUsing sixRows domain allow p1293 c1293 && checkCertificateUsing sixRows domain allow p1309 c1309 && checkCertificateUsing sixRows domain allow p1325 c1325) = true
  simp only [checked1293, checked1309, checked1325] <;> rfl

private def p1327 : Fin 15 → Option (Fin 3) := Function.update p1329 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1327 : checkCertificateUsing sixRows domain allow p1327 c1327 = true := by
  decide +kernel

private def p1328 : Fin 15 → Option (Fin 3) := Function.update p1329 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1328 : checkCertificateUsing sixRows domain allow p1328 c1328 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1329 : checkCertificateUsing sixRows domain allow p1329 c1329 = true := by
  change (checkCertificateUsing sixRows domain allow p1326 c1326 && checkCertificateUsing sixRows domain allow p1327 c1327 && checkCertificateUsing sixRows domain allow p1328 c1328) = true
  simp only [checked1326, checked1327, checked1328] <;> rfl

private def p1399 : Fin 15 → Option (Fin 3) := Function.update p1458 3 (some 1)
private def p1330 : Fin 15 → Option (Fin 3) := Function.update p1399 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1330 : checkCertificateUsing sixRows domain allow p1330 c1330 = true := by
  decide +kernel

private def p1397 : Fin 15 → Option (Fin 3) := Function.update p1399 6 (some 1)
private def p1346 : Fin 15 → Option (Fin 3) := Function.update p1397 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1346 : checkCertificateUsing sixRows domain allow p1346 c1346 = true := by
  decide +kernel

private def p1380 : Fin 15 → Option (Fin 3) := Function.update p1397 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1380 : checkCertificateUsing sixRows domain allow p1380 c1380 = true := by
  decide +kernel

private def p1396 : Fin 15 → Option (Fin 3) := Function.update p1397 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1396 : checkCertificateUsing sixRows domain allow p1396 c1396 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1397 : checkCertificateUsing sixRows domain allow p1397 c1397 = true := by
  change (checkCertificateUsing sixRows domain allow p1346 c1346 && checkCertificateUsing sixRows domain allow p1380 c1380 && checkCertificateUsing sixRows domain allow p1396 c1396) = true
  simp only [checked1346, checked1380, checked1396] <;> rfl

private def p1398 : Fin 15 → Option (Fin 3) := Function.update p1399 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1398 : checkCertificateUsing sixRows domain allow p1398 c1398 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1399 : checkCertificateUsing sixRows domain allow p1399 c1399 = true := by
  change (checkCertificateUsing sixRows domain allow p1330 c1330 && checkCertificateUsing sixRows domain allow p1397 c1397 && checkCertificateUsing sixRows domain allow p1398 c1398) = true
  simp only [checked1330, checked1397, checked1398] <;> rfl

private def p1457 : Fin 15 → Option (Fin 3) := Function.update p1458 3 (some 2)
private def p1400 : Fin 15 → Option (Fin 3) := Function.update p1457 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1400 : checkCertificateUsing sixRows domain allow p1400 c1400 = true := by
  decide +kernel

private def p1401 : Fin 15 → Option (Fin 3) := Function.update p1457 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1401 : checkCertificateUsing sixRows domain allow p1401 c1401 = true := by
  decide +kernel

private def p1456 : Fin 15 → Option (Fin 3) := Function.update p1457 6 (some 2)
private def p1417 : Fin 15 → Option (Fin 3) := Function.update p1456 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1417 : checkCertificateUsing sixRows domain allow p1417 c1417 = true := by
  decide +kernel

private def p1433 : Fin 15 → Option (Fin 3) := Function.update p1456 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1433 : checkCertificateUsing sixRows domain allow p1433 c1433 = true := by
  decide +kernel

private def p1455 : Fin 15 → Option (Fin 3) := Function.update p1456 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1455 : checkCertificateUsing sixRows domain allow p1455 c1455 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1456 : checkCertificateUsing sixRows domain allow p1456 c1456 = true := by
  change (checkCertificateUsing sixRows domain allow p1417 c1417 && checkCertificateUsing sixRows domain allow p1433 c1433 && checkCertificateUsing sixRows domain allow p1455 c1455) = true
  simp only [checked1417, checked1433, checked1455] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1457 : checkCertificateUsing sixRows domain allow p1457 c1457 = true := by
  change (checkCertificateUsing sixRows domain allow p1400 c1400 && checkCertificateUsing sixRows domain allow p1401 c1401 && checkCertificateUsing sixRows domain allow p1456 c1456) = true
  simp only [checked1400, checked1401, checked1456] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1458 : checkCertificateUsing sixRows domain allow p1458 c1458 = true := by
  change (checkCertificateUsing sixRows domain allow p1329 c1329 && checkCertificateUsing sixRows domain allow p1399 c1399 && checkCertificateUsing sixRows domain allow p1457 c1457) = true
  simp only [checked1329, checked1399, checked1457] <;> rfl

private def p1459 : Fin 15 → Option (Fin 3) := Function.update p1461 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1459 : checkCertificateUsing sixRows domain allow p1459 c1459 = true := by
  decide +kernel

private def p1460 : Fin 15 → Option (Fin 3) := Function.update p1461 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1460 : checkCertificateUsing sixRows domain allow p1460 c1460 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1461 : checkCertificateUsing sixRows domain allow p1461 c1461 = true := by
  change (checkCertificateUsing sixRows domain allow p1458 c1458 && checkCertificateUsing sixRows domain allow p1459 c1459 && checkCertificateUsing sixRows domain allow p1460 c1460) = true
  simp only [checked1458, checked1459, checked1460] <;> rfl

private def p1462 : Fin 15 → Option (Fin 3) := Function.update p1464 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1462 : checkCertificateUsing sixRows domain allow p1462 c1462 = true := by
  decide +kernel

private def p1463 : Fin 15 → Option (Fin 3) := Function.update p1464 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1463 : checkCertificateUsing sixRows domain allow p1463 c1463 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1464 : checkCertificateUsing sixRows domain allow p1464 c1464 = true := by
  change (checkCertificateUsing sixRows domain allow p1461 c1461 && checkCertificateUsing sixRows domain allow p1462 c1462 && checkCertificateUsing sixRows domain allow p1463 c1463) = true
  simp only [checked1461, checked1462, checked1463] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1465 : checkCertificateUsing sixRows domain allow p1465 c1465 = true := by
  change (checkCertificateUsing sixRows domain allow p1234 c1234 && checkCertificateUsing sixRows domain allow p1271 c1271 && checkCertificateUsing sixRows domain allow p1464 c1464) = true
  simp only [checked1234, checked1271, checked1464] <;> rfl

private def p1466 : Fin 15 → Option (Fin 3) := Function.update p1468 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1466 : checkCertificateUsing sixRows domain allow p1466 c1466 = true := by
  decide +kernel

private def p1467 : Fin 15 → Option (Fin 3) := Function.update p1468 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1467 : checkCertificateUsing sixRows domain allow p1467 c1467 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1468 : checkCertificateUsing sixRows domain allow p1468 c1468 = true := by
  change (checkCertificateUsing sixRows domain allow p1465 c1465 && checkCertificateUsing sixRows domain allow p1466 c1466 && checkCertificateUsing sixRows domain allow p1467 c1467) = true
  simp only [checked1465, checked1466, checked1467] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1469 : checkCertificateUsing sixRows domain allow p1469 c1469 = true := by
  change (checkCertificateUsing sixRows domain allow p1094 c1094 && checkCertificateUsing sixRows domain allow p1197 c1197 && checkCertificateUsing sixRows domain allow p1468 c1468) = true
  simp only [checked1094, checked1197, checked1468] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1470 : checkCertificateUsing sixRows domain allow p1470 c1470 = true := by
  change (checkCertificateUsing sixRows domain allow p495 c495 && checkCertificateUsing sixRows domain allow p991 c991 && checkCertificateUsing sixRows domain allow p1469 c1469) = true
  simp only [checked495, checked991, checked1469] <;> rfl

theorem SixHole9_checked :
    checkCertificate sixRows {0,1,2,3,4,5,6,7,8,10,11,12,13,14} SixHole9Constraints
      (fun _ => none) SixHole9Certificate = true := by
  rw [SixHole9Constraints, checkCertificate_triples]
  exact checked1470

end LinearQuartets
