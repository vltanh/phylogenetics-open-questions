module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,2,3,4,5,6,7,8,9,10,12,13,14}
@[expose] def SixHole11Constraints : Finset (Finset (Fin 15)) := triples ({0,1,2,3,4,5,6,7,8,9,10,12,13,14} : Finset (Fin 15))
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
private def c22 : Certificate 15 105 := .bad {1,8,12}
private def c23 : Certificate 15 105 := .bad {1,8,12}
private def c24 : Certificate 15 105 := .split 12 c21 c22 c23
private def c25 : Certificate 15 105 := .bad {6,7,8}
private def c26 : Certificate 15 105 := .bad {6,7,8}
private def c27 : Certificate 15 105 := .split 8 c24 c25 c26
private def c28 : Certificate 15 105 := .bad {6,7,8}
private def c29 : Certificate 15 105 := .bad {6,7,9}
private def c30 : Certificate 15 105 := .bad {6,7,9}
private def c31 : Certificate 15 105 := .bad {1,8,12}
private def c32 : Certificate 15 105 := .bad {3,9,13}
private def c33 : Certificate 15 105 := .bad {3,9,13}
private def c34 : Certificate 15 105 := .bad {6,7,14}
private def c35 : Certificate 15 105 := .bad {6,7,14}
private def c36 : Certificate 15 105 := .leaf 78
private def c37 : Certificate 15 105 := .split 14 c34 c35 c36
private def c38 : Certificate 15 105 := .split 13 c32 c33 c37
private def c39 : Certificate 15 105 := .bad {1,8,12}
private def c40 : Certificate 15 105 := .split 12 c31 c38 c39
private def c41 : Certificate 15 105 := .split 9 c29 c30 c40
private def c42 : Certificate 15 105 := .bad {6,7,8}
private def c43 : Certificate 15 105 := .split 8 c28 c41 c42
private def c44 : Certificate 15 105 := .bad {6,7,8}
private def c45 : Certificate 15 105 := .bad {6,7,8}
private def c46 : Certificate 15 105 := .bad {6,7,9}
private def c47 : Certificate 15 105 := .bad {6,7,9}
private def c48 : Certificate 15 105 := .bad {1,8,12}
private def c49 : Certificate 15 105 := .bad {1,8,12}
private def c50 : Certificate 15 105 := .bad {3,9,13}
private def c51 : Certificate 15 105 := .bad {3,9,13}
private def c52 : Certificate 15 105 := .bad {6,7,14}
private def c53 : Certificate 15 105 := .bad {6,7,14}
private def c54 : Certificate 15 105 := .leaf 15
private def c55 : Certificate 15 105 := .split 14 c52 c53 c54
private def c56 : Certificate 15 105 := .split 13 c50 c51 c55
private def c57 : Certificate 15 105 := .split 12 c48 c49 c56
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
private def c68 : Certificate 15 105 := .bad {1,8,12}
private def c69 : Certificate 15 105 := .bad {1,8,12}
private def c70 : Certificate 15 105 := .bad {3,9,13}
private def c71 : Certificate 15 105 := .bad {6,7,14}
private def c72 : Certificate 15 105 := .leaf 63
private def c73 : Certificate 15 105 := .bad {6,7,14}
private def c74 : Certificate 15 105 := .split 14 c71 c72 c73
private def c75 : Certificate 15 105 := .bad {3,9,13}
private def c76 : Certificate 15 105 := .split 13 c70 c74 c75
private def c77 : Certificate 15 105 := .split 12 c68 c69 c76
private def c78 : Certificate 15 105 := .bad {6,7,9}
private def c79 : Certificate 15 105 := .split 9 c67 c77 c78
private def c80 : Certificate 15 105 := .split 8 c65 c66 c79
private def c81 : Certificate 15 105 := .leaf 55
private def c82 : Certificate 15 105 := .bad {6,8,14}
private def c83 : Certificate 15 105 := .bad {6,8,14}
private def c84 : Certificate 15 105 := .split 14 c81 c82 c83
private def c85 : Certificate 15 105 := .bad {1,8,12}
private def c86 : Certificate 15 105 := .bad {1,8,12}
private def c87 : Certificate 15 105 := .split 12 c84 c85 c86
private def c88 : Certificate 15 105 := .bad {1,8,12}
private def c89 : Certificate 15 105 := .bad {6,8,14}
private def c90 : Certificate 15 105 := .bad {6,8,14}
private def c91 : Certificate 15 105 := .leaf 82
private def c92 : Certificate 15 105 := .split 14 c89 c90 c91
private def c93 : Certificate 15 105 := .bad {1,8,12}
private def c94 : Certificate 15 105 := .split 12 c88 c92 c93
private def c95 : Certificate 15 105 := .bad {1,8,12}
private def c96 : Certificate 15 105 := .bad {1,8,12}
private def c97 : Certificate 15 105 := .bad {6,8,14}
private def c98 : Certificate 15 105 := .leaf 31
private def c99 : Certificate 15 105 := .bad {6,8,14}
private def c100 : Certificate 15 105 := .split 14 c97 c98 c99
private def c101 : Certificate 15 105 := .split 12 c95 c96 c100
private def c102 : Certificate 15 105 := .split 8 c87 c94 c101
private def c103 : Certificate 15 105 := .bad {3,9,13}
private def c104 : Certificate 15 105 := .bad {3,9,13}
private def c105 : Certificate 15 105 := .split 13 c102 c103 c104
private def c106 : Certificate 15 105 := .bad {6,7,9}
private def c107 : Certificate 15 105 := .bad {6,7,9}
private def c108 : Certificate 15 105 := .split 9 c105 c106 c107
private def c109 : Certificate 15 105 := .bad {6,7,8}
private def c110 : Certificate 15 105 := .bad {6,7,8}
private def c111 : Certificate 15 105 := .bad {6,7,9}
private def c112 : Certificate 15 105 := .bad {6,7,9}
private def c113 : Certificate 15 105 := .bad {1,8,12}
private def c114 : Certificate 15 105 := .bad {1,8,12}
private def c115 : Certificate 15 105 := .bad {3,9,13}
private def c116 : Certificate 15 105 := .bad {3,9,13}
private def c117 : Certificate 15 105 := .bad {6,7,14}
private def c118 : Certificate 15 105 := .leaf 17
private def c119 : Certificate 15 105 := .bad {6,7,14}
private def c120 : Certificate 15 105 := .split 14 c117 c118 c119
private def c121 : Certificate 15 105 := .split 13 c115 c116 c120
private def c122 : Certificate 15 105 := .split 12 c113 c114 c121
private def c123 : Certificate 15 105 := .split 9 c111 c112 c122
private def c124 : Certificate 15 105 := .split 8 c109 c110 c123
private def c125 : Certificate 15 105 := .split 7 c80 c108 c124
private def c126 : Certificate 15 105 := .bad {0,6,10}
private def c127 : Certificate 15 105 := .split 10 c64 c125 c126
private def c128 : Certificate 15 105 := .bad {0,6,10}
private def c129 : Certificate 15 105 := .bad {0,6,10}
private def c130 : Certificate 15 105 := .bad {6,7,8}
private def c131 : Certificate 15 105 := .bad {6,7,9}
private def c132 : Certificate 15 105 := .bad {1,8,12}
private def c133 : Certificate 15 105 := .bad {3,9,13}
private def c134 : Certificate 15 105 := .bad {6,7,14}
private def c135 : Certificate 15 105 := .leaf 70
private def c136 : Certificate 15 105 := .bad {6,7,14}
private def c137 : Certificate 15 105 := .split 14 c134 c135 c136
private def c138 : Certificate 15 105 := .bad {3,9,13}
private def c139 : Certificate 15 105 := .split 13 c133 c137 c138
private def c140 : Certificate 15 105 := .bad {1,8,12}
private def c141 : Certificate 15 105 := .split 12 c132 c139 c140
private def c142 : Certificate 15 105 := .bad {6,7,9}
private def c143 : Certificate 15 105 := .split 9 c131 c141 c142
private def c144 : Certificate 15 105 := .bad {6,7,8}
private def c145 : Certificate 15 105 := .split 8 c130 c143 c144
private def c146 : Certificate 15 105 := .bad {6,7,8}
private def c147 : Certificate 15 105 := .bad {6,7,9}
private def c148 : Certificate 15 105 := .bad {1,8,12}
private def c149 : Certificate 15 105 := .bad {3,9,13}
private def c150 : Certificate 15 105 := .bad {6,7,14}
private def c151 : Certificate 15 105 := .bad {6,7,14}
private def c152 : Certificate 15 105 := .leaf 85
private def c153 : Certificate 15 105 := .split 14 c150 c151 c152
private def c154 : Certificate 15 105 := .bad {3,9,13}
private def c155 : Certificate 15 105 := .split 13 c149 c153 c154
private def c156 : Certificate 15 105 := .bad {1,8,12}
private def c157 : Certificate 15 105 := .split 12 c148 c155 c156
private def c158 : Certificate 15 105 := .bad {6,7,9}
private def c159 : Certificate 15 105 := .split 9 c147 c157 c158
private def c160 : Certificate 15 105 := .bad {6,7,8}
private def c161 : Certificate 15 105 := .split 8 c146 c159 c160
private def c162 : Certificate 15 105 := .leaf 48
private def c163 : Certificate 15 105 := .bad {3,9,13}
private def c164 : Certificate 15 105 := .bad {3,9,13}
private def c165 : Certificate 15 105 := .split 13 c162 c163 c164
private def c166 : Certificate 15 105 := .bad {1,8,12}
private def c167 : Certificate 15 105 := .bad {1,8,12}
private def c168 : Certificate 15 105 := .split 12 c165 c166 c167
private def c169 : Certificate 15 105 := .bad {6,8,9}
private def c170 : Certificate 15 105 := .bad {6,8,9}
private def c171 : Certificate 15 105 := .split 9 c168 c169 c170
private def c172 : Certificate 15 105 := .bad {6,8,9}
private def c173 : Certificate 15 105 := .bad {1,8,12}
private def c174 : Certificate 15 105 := .bad {3,9,13}
private def c175 : Certificate 15 105 := .leaf 34
private def c176 : Certificate 15 105 := .bad {3,9,13}
private def c177 : Certificate 15 105 := .split 13 c174 c175 c176
private def c178 : Certificate 15 105 := .bad {1,8,12}
private def c179 : Certificate 15 105 := .split 12 c173 c177 c178
private def c180 : Certificate 15 105 := .bad {6,8,9}
private def c181 : Certificate 15 105 := .split 9 c172 c179 c180
private def c182 : Certificate 15 105 := .bad {6,8,9}
private def c183 : Certificate 15 105 := .bad {6,8,9}
private def c184 : Certificate 15 105 := .bad {1,8,12}
private def c185 : Certificate 15 105 := .bad {1,8,12}
private def c186 : Certificate 15 105 := .bad {3,9,13}
private def c187 : Certificate 15 105 := .bad {3,9,13}
private def c188 : Certificate 15 105 := .leaf 16
private def c189 : Certificate 15 105 := .split 13 c186 c187 c188
private def c190 : Certificate 15 105 := .split 12 c184 c185 c189
private def c191 : Certificate 15 105 := .split 9 c182 c183 c190
private def c192 : Certificate 15 105 := .split 8 c171 c181 c191
private def c193 : Certificate 15 105 := .bad {6,7,14}
private def c194 : Certificate 15 105 := .bad {6,7,14}
private def c195 : Certificate 15 105 := .split 14 c192 c193 c194
private def c196 : Certificate 15 105 := .split 7 c145 c161 c195
private def c197 : Certificate 15 105 := .split 10 c128 c129 c196
private def c198 : Certificate 15 105 := .split 6 c63 c127 c197
private def c199 : Certificate 15 105 := .bad {1,2,5}
private def c200 : Certificate 15 105 := .bad {1,2,5}
private def c201 : Certificate 15 105 := .split 5 c198 c199 c200
private def c202 : Certificate 15 105 := .bad {0,2,4}
private def c203 : Certificate 15 105 := .bad {0,2,4}
private def c204 : Certificate 15 105 := .split 4 c201 c202 c203
private def c205 : Certificate 15 105 := .bad {0,2,4}
private def c206 : Certificate 15 105 := .bad {1,2,5}
private def c207 : Certificate 15 105 := .bad {0,2,7}
private def c208 : Certificate 15 105 := .bad {0,2,7}
private def c209 : Certificate 15 105 := .bad {1,2,8}
private def c210 : Certificate 15 105 := .bad {1,2,8}
private def c211 : Certificate 15 105 := .bad {3,4,9}
private def c212 : Certificate 15 105 := .bad {3,4,9}
private def c213 : Certificate 15 105 := .bad {1,2,12}
private def c214 : Certificate 15 105 := .bad {1,2,12}
private def c215 : Certificate 15 105 := .bad {3,4,13}
private def c216 : Certificate 15 105 := .bad {3,4,13}
private def c217 : Certificate 15 105 := .bad {6,7,14}
private def c218 : Certificate 15 105 := .bad {6,7,14}
private def c219 : Certificate 15 105 := .leaf 90
private def c220 : Certificate 15 105 := .split 14 c217 c218 c219
private def c221 : Certificate 15 105 := .bad {0,6,10}
private def c222 : Certificate 15 105 := .bad {0,6,10}
private def c223 : Certificate 15 105 := .split 10 c220 c221 c222
private def c224 : Certificate 15 105 := .bad {0,6,10}
private def c225 : Certificate 15 105 := .bad {6,7,14}
private def c226 : Certificate 15 105 := .leaf 92
private def c227 : Certificate 15 105 := .bad {6,7,14}
private def c228 : Certificate 15 105 := .split 14 c225 c226 c227
private def c229 : Certificate 15 105 := .bad {0,6,10}
private def c230 : Certificate 15 105 := .split 10 c224 c228 c229
private def c231 : Certificate 15 105 := .bad {0,6,10}
private def c232 : Certificate 15 105 := .bad {0,6,10}
private def c233 : Certificate 15 105 := .leaf 91
private def c234 : Certificate 15 105 := .bad {6,7,14}
private def c235 : Certificate 15 105 := .bad {6,7,14}
private def c236 : Certificate 15 105 := .split 14 c233 c234 c235
private def c237 : Certificate 15 105 := .split 10 c231 c232 c236
private def c238 : Certificate 15 105 := .split 6 c223 c230 c237
private def c239 : Certificate 15 105 := .split 13 c215 c216 c238
private def c240 : Certificate 15 105 := .split 12 c213 c214 c239
private def c241 : Certificate 15 105 := .split 9 c211 c212 c240
private def c242 : Certificate 15 105 := .split 8 c209 c210 c241
private def c243 : Certificate 15 105 := .split 7 c207 c208 c242
private def c244 : Certificate 15 105 := .bad {1,2,5}
private def c245 : Certificate 15 105 := .split 5 c206 c243 c244
private def c246 : Certificate 15 105 := .bad {0,2,4}
private def c247 : Certificate 15 105 := .split 4 c205 c245 c246
private def c248 : Certificate 15 105 := .bad {0,2,4}
private def c249 : Certificate 15 105 := .bad {0,2,4}
private def c250 : Certificate 15 105 := .bad {1,2,5}
private def c251 : Certificate 15 105 := .bad {1,2,5}
private def c252 : Certificate 15 105 := .bad {0,2,7}
private def c253 : Certificate 15 105 := .bad {0,2,7}
private def c254 : Certificate 15 105 := .bad {1,2,8}
private def c255 : Certificate 15 105 := .bad {1,2,8}
private def c256 : Certificate 15 105 := .bad {3,4,9}
private def c257 : Certificate 15 105 := .bad {3,4,9}
private def c258 : Certificate 15 105 := .bad {1,2,12}
private def c259 : Certificate 15 105 := .bad {1,2,12}
private def c260 : Certificate 15 105 := .bad {3,4,13}
private def c261 : Certificate 15 105 := .bad {3,4,13}
private def c262 : Certificate 15 105 := .bad {6,7,14}
private def c263 : Certificate 15 105 := .bad {6,7,14}
private def c264 : Certificate 15 105 := .leaf 0
private def c265 : Certificate 15 105 := .split 14 c262 c263 c264
private def c266 : Certificate 15 105 := .bad {0,6,10}
private def c267 : Certificate 15 105 := .bad {0,6,10}
private def c268 : Certificate 15 105 := .split 10 c265 c266 c267
private def c269 : Certificate 15 105 := .bad {0,6,10}
private def c270 : Certificate 15 105 := .bad {6,7,14}
private def c271 : Certificate 15 105 := .leaf 2
private def c272 : Certificate 15 105 := .bad {6,7,14}
private def c273 : Certificate 15 105 := .split 14 c270 c271 c272
private def c274 : Certificate 15 105 := .bad {0,6,10}
private def c275 : Certificate 15 105 := .split 10 c269 c273 c274
private def c276 : Certificate 15 105 := .bad {0,6,10}
private def c277 : Certificate 15 105 := .bad {0,6,10}
private def c278 : Certificate 15 105 := .leaf 1
private def c279 : Certificate 15 105 := .bad {6,7,14}
private def c280 : Certificate 15 105 := .bad {6,7,14}
private def c281 : Certificate 15 105 := .split 14 c278 c279 c280
private def c282 : Certificate 15 105 := .split 10 c276 c277 c281
private def c283 : Certificate 15 105 := .split 6 c268 c275 c282
private def c284 : Certificate 15 105 := .split 13 c260 c261 c283
private def c285 : Certificate 15 105 := .split 12 c258 c259 c284
private def c286 : Certificate 15 105 := .split 9 c256 c257 c285
private def c287 : Certificate 15 105 := .split 8 c254 c255 c286
private def c288 : Certificate 15 105 := .split 7 c252 c253 c287
private def c289 : Certificate 15 105 := .split 5 c250 c251 c288
private def c290 : Certificate 15 105 := .split 4 c248 c249 c289
private def c291 : Certificate 15 105 := .split 2 c204 c247 c290
private def c292 : Certificate 15 105 := .bad {0,1,3}
private def c293 : Certificate 15 105 := .bad {0,1,3}
private def c294 : Certificate 15 105 := .split 3 c291 c292 c293
private def c295 : Certificate 15 105 := .bad {0,1,3}
private def c296 : Certificate 15 105 := .bad {0,1,6}
private def c297 : Certificate 15 105 := .bad {0,1,6}
private def c298 : Certificate 15 105 := .bad {0,1,10}
private def c299 : Certificate 15 105 := .bad {0,1,10}
private def c300 : Certificate 15 105 := .bad {1,2,5}
private def c301 : Certificate 15 105 := .bad {1,2,5}
private def c302 : Certificate 15 105 := .bad {1,2,8}
private def c303 : Certificate 15 105 := .bad {3,4,9}
private def c304 : Certificate 15 105 := .bad {1,2,12}
private def c305 : Certificate 15 105 := .bad {3,4,13}
private def c306 : Certificate 15 105 := .bad {6,7,14}
private def c307 : Certificate 15 105 := .leaf 69
private def c308 : Certificate 15 105 := .bad {6,7,14}
private def c309 : Certificate 15 105 := .split 14 c306 c307 c308
private def c310 : Certificate 15 105 := .bad {6,7,14}
private def c311 : Certificate 15 105 := .bad {6,7,14}
private def c312 : Certificate 15 105 := .leaf 84
private def c313 : Certificate 15 105 := .split 14 c310 c311 c312
private def c314 : Certificate 15 105 := .leaf 33
private def c315 : Certificate 15 105 := .bad {6,7,14}
private def c316 : Certificate 15 105 := .bad {6,7,14}
private def c317 : Certificate 15 105 := .split 14 c314 c315 c316
private def c318 : Certificate 15 105 := .split 7 c309 c313 c317
private def c319 : Certificate 15 105 := .bad {3,4,13}
private def c320 : Certificate 15 105 := .split 13 c305 c318 c319
private def c321 : Certificate 15 105 := .bad {1,2,12}
private def c322 : Certificate 15 105 := .split 12 c304 c320 c321
private def c323 : Certificate 15 105 := .bad {3,4,9}
private def c324 : Certificate 15 105 := .split 9 c303 c322 c323
private def c325 : Certificate 15 105 := .bad {1,2,8}
private def c326 : Certificate 15 105 := .split 8 c302 c324 c325
private def c327 : Certificate 15 105 := .split 5 c300 c301 c326
private def c328 : Certificate 15 105 := .bad {0,2,4}
private def c329 : Certificate 15 105 := .bad {0,2,4}
private def c330 : Certificate 15 105 := .split 4 c327 c328 c329
private def c331 : Certificate 15 105 := .bad {0,2,4}
private def c332 : Certificate 15 105 := .bad {0,2,7}
private def c333 : Certificate 15 105 := .bad {0,2,7}
private def c334 : Certificate 15 105 := .leaf 57
private def c335 : Certificate 15 105 := .bad {3,5,13}
private def c336 : Certificate 15 105 := .bad {3,5,13}
private def c337 : Certificate 15 105 := .split 13 c334 c335 c336
private def c338 : Certificate 15 105 := .bad {1,5,12}
private def c339 : Certificate 15 105 := .bad {1,5,12}
private def c340 : Certificate 15 105 := .split 12 c337 c338 c339
private def c341 : Certificate 15 105 := .bad {1,5,12}
private def c342 : Certificate 15 105 := .bad {1,5,12}
private def c343 : Certificate 15 105 := .bad {3,5,13}
private def c344 : Certificate 15 105 := .bad {3,5,13}
private def c345 : Certificate 15 105 := .leaf 96
private def c346 : Certificate 15 105 := .split 13 c343 c344 c345
private def c347 : Certificate 15 105 := .split 12 c341 c342 c346
private def c348 : Certificate 15 105 := .bad {1,5,12}
private def c349 : Certificate 15 105 := .bad {3,5,13}
private def c350 : Certificate 15 105 := .leaf 36
private def c351 : Certificate 15 105 := .bad {3,5,13}
private def c352 : Certificate 15 105 := .split 13 c349 c350 c351
private def c353 : Certificate 15 105 := .bad {1,5,12}
private def c354 : Certificate 15 105 := .split 12 c348 c352 c353
private def c355 : Certificate 15 105 := .split 5 c340 c347 c354
private def c356 : Certificate 15 105 := .bad {6,7,14}
private def c357 : Certificate 15 105 := .bad {6,7,14}
private def c358 : Certificate 15 105 := .split 14 c355 c356 c357
private def c359 : Certificate 15 105 := .bad {3,4,9}
private def c360 : Certificate 15 105 := .bad {3,4,9}
private def c361 : Certificate 15 105 := .split 9 c358 c359 c360
private def c362 : Certificate 15 105 := .bad {1,2,8}
private def c363 : Certificate 15 105 := .bad {1,2,8}
private def c364 : Certificate 15 105 := .split 8 c361 c362 c363
private def c365 : Certificate 15 105 := .split 7 c332 c333 c364
private def c366 : Certificate 15 105 := .bad {0,2,4}
private def c367 : Certificate 15 105 := .split 4 c331 c365 c366
private def c368 : Certificate 15 105 := .bad {0,2,4}
private def c369 : Certificate 15 105 := .bad {0,2,4}
private def c370 : Certificate 15 105 := .bad {1,2,5}
private def c371 : Certificate 15 105 := .bad {1,2,5}
private def c372 : Certificate 15 105 := .bad {0,2,7}
private def c373 : Certificate 15 105 := .bad {0,2,7}
private def c374 : Certificate 15 105 := .bad {1,2,8}
private def c375 : Certificate 15 105 := .bad {1,2,8}
private def c376 : Certificate 15 105 := .bad {3,4,9}
private def c377 : Certificate 15 105 := .bad {3,4,9}
private def c378 : Certificate 15 105 := .bad {1,2,12}
private def c379 : Certificate 15 105 := .bad {3,4,13}
private def c380 : Certificate 15 105 := .leaf 5
private def c381 : Certificate 15 105 := .bad {6,7,14}
private def c382 : Certificate 15 105 := .bad {6,7,14}
private def c383 : Certificate 15 105 := .split 14 c380 c381 c382
private def c384 : Certificate 15 105 := .bad {3,4,13}
private def c385 : Certificate 15 105 := .split 13 c379 c383 c384
private def c386 : Certificate 15 105 := .bad {1,2,12}
private def c387 : Certificate 15 105 := .split 12 c378 c385 c386
private def c388 : Certificate 15 105 := .split 9 c376 c377 c387
private def c389 : Certificate 15 105 := .split 8 c374 c375 c388
private def c390 : Certificate 15 105 := .split 7 c372 c373 c389
private def c391 : Certificate 15 105 := .split 5 c370 c371 c390
private def c392 : Certificate 15 105 := .split 4 c368 c369 c391
private def c393 : Certificate 15 105 := .split 2 c330 c367 c392
private def c394 : Certificate 15 105 := .split 10 c298 c299 c393
private def c395 : Certificate 15 105 := .split 6 c296 c297 c394
private def c396 : Certificate 15 105 := .bad {0,1,3}
private def c397 : Certificate 15 105 := .split 3 c295 c395 c396
private def c398 : Certificate 15 105 := .bad {0,1,3}
private def c399 : Certificate 15 105 := .bad {0,1,3}
private def c400 : Certificate 15 105 := .bad {0,1,6}
private def c401 : Certificate 15 105 := .bad {0,1,6}
private def c402 : Certificate 15 105 := .bad {0,1,10}
private def c403 : Certificate 15 105 := .bad {0,1,10}
private def c404 : Certificate 15 105 := .bad {1,2,5}
private def c405 : Certificate 15 105 := .bad {1,2,8}
private def c406 : Certificate 15 105 := .bad {3,4,9}
private def c407 : Certificate 15 105 := .bad {1,2,12}
private def c408 : Certificate 15 105 := .bad {3,4,13}
private def c409 : Certificate 15 105 := .bad {6,7,14}
private def c410 : Certificate 15 105 := .leaf 71
private def c411 : Certificate 15 105 := .bad {6,7,14}
private def c412 : Certificate 15 105 := .split 14 c409 c410 c411
private def c413 : Certificate 15 105 := .bad {6,7,14}
private def c414 : Certificate 15 105 := .bad {6,7,14}
private def c415 : Certificate 15 105 := .leaf 86
private def c416 : Certificate 15 105 := .split 14 c413 c414 c415
private def c417 : Certificate 15 105 := .leaf 35
private def c418 : Certificate 15 105 := .bad {6,7,14}
private def c419 : Certificate 15 105 := .bad {6,7,14}
private def c420 : Certificate 15 105 := .split 14 c417 c418 c419
private def c421 : Certificate 15 105 := .split 7 c412 c416 c420
private def c422 : Certificate 15 105 := .bad {3,4,13}
private def c423 : Certificate 15 105 := .split 13 c408 c421 c422
private def c424 : Certificate 15 105 := .bad {1,2,12}
private def c425 : Certificate 15 105 := .split 12 c407 c423 c424
private def c426 : Certificate 15 105 := .bad {3,4,9}
private def c427 : Certificate 15 105 := .split 9 c406 c425 c426
private def c428 : Certificate 15 105 := .bad {1,2,8}
private def c429 : Certificate 15 105 := .split 8 c405 c427 c428
private def c430 : Certificate 15 105 := .bad {1,2,5}
private def c431 : Certificate 15 105 := .split 5 c404 c429 c430
private def c432 : Certificate 15 105 := .bad {0,2,4}
private def c433 : Certificate 15 105 := .bad {0,2,4}
private def c434 : Certificate 15 105 := .split 4 c431 c432 c433
private def c435 : Certificate 15 105 := .bad {0,2,4}
private def c436 : Certificate 15 105 := .bad {1,2,5}
private def c437 : Certificate 15 105 := .bad {0,2,7}
private def c438 : Certificate 15 105 := .bad {0,2,7}
private def c439 : Certificate 15 105 := .bad {1,2,8}
private def c440 : Certificate 15 105 := .bad {3,4,9}
private def c441 : Certificate 15 105 := .bad {1,2,12}
private def c442 : Certificate 15 105 := .bad {1,2,12}
private def c443 : Certificate 15 105 := .bad {3,4,13}
private def c444 : Certificate 15 105 := .bad {3,4,13}
private def c445 : Certificate 15 105 := .leaf 95
private def c446 : Certificate 15 105 := .bad {6,7,14}
private def c447 : Certificate 15 105 := .bad {6,7,14}
private def c448 : Certificate 15 105 := .split 14 c445 c446 c447
private def c449 : Certificate 15 105 := .split 13 c443 c444 c448
private def c450 : Certificate 15 105 := .split 12 c441 c442 c449
private def c451 : Certificate 15 105 := .bad {3,4,9}
private def c452 : Certificate 15 105 := .split 9 c440 c450 c451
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
private def c464 : Certificate 15 105 := .leaf 45
private def c465 : Certificate 15 105 := .bad {3,5,9}
private def c466 : Certificate 15 105 := .bad {3,5,9}
private def c467 : Certificate 15 105 := .split 9 c464 c465 c466
private def c468 : Certificate 15 105 := .bad {1,5,8}
private def c469 : Certificate 15 105 := .bad {1,5,8}
private def c470 : Certificate 15 105 := .split 8 c467 c468 c469
private def c471 : Certificate 15 105 := .bad {1,5,8}
private def c472 : Certificate 15 105 := .bad {3,5,9}
private def c473 : Certificate 15 105 := .leaf 24
private def c474 : Certificate 15 105 := .bad {3,5,9}
private def c475 : Certificate 15 105 := .split 9 c472 c473 c474
private def c476 : Certificate 15 105 := .bad {1,5,8}
private def c477 : Certificate 15 105 := .split 8 c471 c475 c476
private def c478 : Certificate 15 105 := .bad {1,5,8}
private def c479 : Certificate 15 105 := .bad {1,5,8}
private def c480 : Certificate 15 105 := .bad {3,5,9}
private def c481 : Certificate 15 105 := .bad {3,5,9}
private def c482 : Certificate 15 105 := .leaf 6
private def c483 : Certificate 15 105 := .split 9 c480 c481 c482
private def c484 : Certificate 15 105 := .split 8 c478 c479 c483
private def c485 : Certificate 15 105 := .split 5 c470 c477 c484
private def c486 : Certificate 15 105 := .bad {6,7,14}
private def c487 : Certificate 15 105 := .bad {6,7,14}
private def c488 : Certificate 15 105 := .split 14 c485 c486 c487
private def c489 : Certificate 15 105 := .bad {3,4,13}
private def c490 : Certificate 15 105 := .bad {3,4,13}
private def c491 : Certificate 15 105 := .split 13 c488 c489 c490
private def c492 : Certificate 15 105 := .bad {1,2,12}
private def c493 : Certificate 15 105 := .bad {1,2,12}
private def c494 : Certificate 15 105 := .split 12 c491 c492 c493
private def c495 : Certificate 15 105 := .split 7 c462 c463 c494
private def c496 : Certificate 15 105 := .split 4 c460 c461 c495
private def c497 : Certificate 15 105 := .split 2 c434 c459 c496
private def c498 : Certificate 15 105 := .split 10 c402 c403 c497
private def c499 : Certificate 15 105 := .split 6 c400 c401 c498
private def c500 : Certificate 15 105 := .split 3 c398 c399 c499
private def c501 : Certificate 15 105 := .split 1 c294 c397 c500
private def c502 : Certificate 15 105 := .bad {0,1,3}
private def c503 : Certificate 15 105 := .bad {0,1,3}
private def c504 : Certificate 15 105 := .bad {0,1,6}
private def c505 : Certificate 15 105 := .bad {0,1,10}
private def c506 : Certificate 15 105 := .bad {0,2,4}
private def c507 : Certificate 15 105 := .bad {0,2,4}
private def c508 : Certificate 15 105 := .bad {0,2,7}
private def c509 : Certificate 15 105 := .leaf 54
private def c510 : Certificate 15 105 := .bad {6,8,14}
private def c511 : Certificate 15 105 := .bad {6,8,14}
private def c512 : Certificate 15 105 := .split 14 c509 c510 c511
private def c513 : Certificate 15 105 := .bad {1,8,12}
private def c514 : Certificate 15 105 := .bad {1,8,12}
private def c515 : Certificate 15 105 := .split 12 c512 c513 c514
private def c516 : Certificate 15 105 := .bad {1,8,12}
private def c517 : Certificate 15 105 := .bad {6,8,14}
private def c518 : Certificate 15 105 := .bad {6,8,14}
private def c519 : Certificate 15 105 := .leaf 81
private def c520 : Certificate 15 105 := .split 14 c517 c518 c519
private def c521 : Certificate 15 105 := .bad {1,8,12}
private def c522 : Certificate 15 105 := .split 12 c516 c520 c521
private def c523 : Certificate 15 105 := .bad {1,8,12}
private def c524 : Certificate 15 105 := .bad {1,8,12}
private def c525 : Certificate 15 105 := .bad {6,8,14}
private def c526 : Certificate 15 105 := .leaf 30
private def c527 : Certificate 15 105 := .bad {6,8,14}
private def c528 : Certificate 15 105 := .split 14 c525 c526 c527
private def c529 : Certificate 15 105 := .split 12 c523 c524 c528
private def c530 : Certificate 15 105 := .split 8 c515 c522 c529
private def c531 : Certificate 15 105 := .bad {3,4,13}
private def c532 : Certificate 15 105 := .bad {3,4,13}
private def c533 : Certificate 15 105 := .split 13 c530 c531 c532
private def c534 : Certificate 15 105 := .bad {3,5,9}
private def c535 : Certificate 15 105 := .bad {3,5,9}
private def c536 : Certificate 15 105 := .split 9 c533 c534 c535
private def c537 : Certificate 15 105 := .bad {0,2,7}
private def c538 : Certificate 15 105 := .split 7 c508 c536 c537
private def c539 : Certificate 15 105 := .bad {1,2,5}
private def c540 : Certificate 15 105 := .bad {1,2,5}
private def c541 : Certificate 15 105 := .split 5 c538 c539 c540
private def c542 : Certificate 15 105 := .split 4 c506 c507 c541
private def c543 : Certificate 15 105 := .bad {1,2,5}
private def c544 : Certificate 15 105 := .bad {1,2,8}
private def c545 : Certificate 15 105 := .bad {1,2,8}
private def c546 : Certificate 15 105 := .bad {3,5,9}
private def c547 : Certificate 15 105 := .bad {1,2,12}
private def c548 : Certificate 15 105 := .bad {1,2,12}
private def c549 : Certificate 15 105 := .bad {6,7,14}
private def c550 : Certificate 15 105 := .bad {3,4,13}
private def c551 : Certificate 15 105 := .leaf 72
private def c552 : Certificate 15 105 := .bad {3,4,13}
private def c553 : Certificate 15 105 := .split 13 c550 c551 c552
private def c554 : Certificate 15 105 := .bad {3,4,13}
private def c555 : Certificate 15 105 := .bad {3,4,13}
private def c556 : Certificate 15 105 := .leaf 99
private def c557 : Certificate 15 105 := .split 13 c554 c555 c556
private def c558 : Certificate 15 105 := .leaf 39
private def c559 : Certificate 15 105 := .bad {3,4,13}
private def c560 : Certificate 15 105 := .bad {3,4,13}
private def c561 : Certificate 15 105 := .split 13 c558 c559 c560
private def c562 : Certificate 15 105 := .split 4 c553 c557 c561
private def c563 : Certificate 15 105 := .bad {6,7,14}
private def c564 : Certificate 15 105 := .split 14 c549 c562 c563
private def c565 : Certificate 15 105 := .split 12 c547 c548 c564
private def c566 : Certificate 15 105 := .bad {3,5,9}
private def c567 : Certificate 15 105 := .split 9 c546 c565 c566
private def c568 : Certificate 15 105 := .split 8 c544 c545 c567
private def c569 : Certificate 15 105 := .bad {0,2,7}
private def c570 : Certificate 15 105 := .bad {0,2,7}
private def c571 : Certificate 15 105 := .split 7 c568 c569 c570
private def c572 : Certificate 15 105 := .bad {1,2,5}
private def c573 : Certificate 15 105 := .split 5 c543 c571 c572
private def c574 : Certificate 15 105 := .bad {0,2,4}
private def c575 : Certificate 15 105 := .bad {0,2,4}
private def c576 : Certificate 15 105 := .bad {1,2,5}
private def c577 : Certificate 15 105 := .bad {1,2,5}
private def c578 : Certificate 15 105 := .bad {0,2,7}
private def c579 : Certificate 15 105 := .bad {0,2,7}
private def c580 : Certificate 15 105 := .bad {1,2,8}
private def c581 : Certificate 15 105 := .bad {1,2,8}
private def c582 : Certificate 15 105 := .bad {3,5,9}
private def c583 : Certificate 15 105 := .bad {3,5,9}
private def c584 : Certificate 15 105 := .bad {1,2,12}
private def c585 : Certificate 15 105 := .bad {1,2,12}
private def c586 : Certificate 15 105 := .bad {6,7,14}
private def c587 : Certificate 15 105 := .leaf 4
private def c588 : Certificate 15 105 := .bad {6,7,14}
private def c589 : Certificate 15 105 := .split 14 c586 c587 c588
private def c590 : Certificate 15 105 := .bad {3,4,13}
private def c591 : Certificate 15 105 := .bad {3,4,13}
private def c592 : Certificate 15 105 := .split 13 c589 c590 c591
private def c593 : Certificate 15 105 := .split 12 c584 c585 c592
private def c594 : Certificate 15 105 := .split 9 c582 c583 c593
private def c595 : Certificate 15 105 := .split 8 c580 c581 c594
private def c596 : Certificate 15 105 := .split 7 c578 c579 c595
private def c597 : Certificate 15 105 := .split 5 c576 c577 c596
private def c598 : Certificate 15 105 := .split 4 c574 c575 c597
private def c599 : Certificate 15 105 := .split 2 c542 c573 c598
private def c600 : Certificate 15 105 := .bad {0,1,10}
private def c601 : Certificate 15 105 := .split 10 c505 c599 c600
private def c602 : Certificate 15 105 := .bad {0,1,6}
private def c603 : Certificate 15 105 := .split 6 c504 c601 c602
private def c604 : Certificate 15 105 := .split 3 c502 c503 c603
private def c605 : Certificate 15 105 := .bad {0,2,4}
private def c606 : Certificate 15 105 := .bad {0,2,4}
private def c607 : Certificate 15 105 := .bad {1,2,5}
private def c608 : Certificate 15 105 := .bad {1,2,5}
private def c609 : Certificate 15 105 := .bad {0,2,7}
private def c610 : Certificate 15 105 := .bad {1,2,8}
private def c611 : Certificate 15 105 := .bad {4,5,9}
private def c612 : Certificate 15 105 := .bad {4,5,9}
private def c613 : Certificate 15 105 := .bad {1,2,12}
private def c614 : Certificate 15 105 := .bad {6,7,14}
private def c615 : Certificate 15 105 := .bad {6,7,14}
private def c616 : Certificate 15 105 := .bad {3,4,13}
private def c617 : Certificate 15 105 := .bad {3,4,13}
private def c618 : Certificate 15 105 := .leaf 75
private def c619 : Certificate 15 105 := .split 13 c616 c617 c618
private def c620 : Certificate 15 105 := .bad {0,3,10}
private def c621 : Certificate 15 105 := .bad {0,3,10}
private def c622 : Certificate 15 105 := .split 10 c619 c620 c621
private def c623 : Certificate 15 105 := .bad {0,3,10}
private def c624 : Certificate 15 105 := .bad {0,3,10}
private def c625 : Certificate 15 105 := .bad {3,4,13}
private def c626 : Certificate 15 105 := .leaf 77
private def c627 : Certificate 15 105 := .bad {3,4,13}
private def c628 : Certificate 15 105 := .split 13 c625 c626 c627
private def c629 : Certificate 15 105 := .split 10 c623 c624 c628
private def c630 : Certificate 15 105 := .bad {0,3,10}
private def c631 : Certificate 15 105 := .leaf 76
private def c632 : Certificate 15 105 := .bad {3,4,13}
private def c633 : Certificate 15 105 := .bad {3,4,13}
private def c634 : Certificate 15 105 := .split 13 c631 c632 c633
private def c635 : Certificate 15 105 := .bad {0,3,10}
private def c636 : Certificate 15 105 := .split 10 c630 c634 c635
private def c637 : Certificate 15 105 := .split 3 c622 c629 c636
private def c638 : Certificate 15 105 := .split 14 c614 c615 c637
private def c639 : Certificate 15 105 := .bad {1,2,12}
private def c640 : Certificate 15 105 := .split 12 c613 c638 c639
private def c641 : Certificate 15 105 := .split 9 c611 c612 c640
private def c642 : Certificate 15 105 := .bad {1,2,8}
private def c643 : Certificate 15 105 := .split 8 c610 c641 c642
private def c644 : Certificate 15 105 := .bad {0,2,7}
private def c645 : Certificate 15 105 := .split 7 c609 c643 c644
private def c646 : Certificate 15 105 := .split 5 c607 c608 c645
private def c647 : Certificate 15 105 := .split 4 c605 c606 c646
private def c648 : Certificate 15 105 := .leaf 53
private def c649 : Certificate 15 105 := .bad {6,9,14}
private def c650 : Certificate 15 105 := .bad {6,9,14}
private def c651 : Certificate 15 105 := .split 14 c648 c649 c650
private def c652 : Certificate 15 105 := .bad {3,9,13}
private def c653 : Certificate 15 105 := .bad {3,9,13}
private def c654 : Certificate 15 105 := .split 13 c651 c652 c653
private def c655 : Certificate 15 105 := .bad {3,9,13}
private def c656 : Certificate 15 105 := .bad {6,9,14}
private def c657 : Certificate 15 105 := .leaf 68
private def c658 : Certificate 15 105 := .bad {6,9,14}
private def c659 : Certificate 15 105 := .split 14 c656 c657 c658
private def c660 : Certificate 15 105 := .bad {3,9,13}
private def c661 : Certificate 15 105 := .split 13 c655 c659 c660
private def c662 : Certificate 15 105 := .bad {3,9,13}
private def c663 : Certificate 15 105 := .bad {3,9,13}
private def c664 : Certificate 15 105 := .bad {6,9,14}
private def c665 : Certificate 15 105 := .bad {6,9,14}
private def c666 : Certificate 15 105 := .leaf 29
private def c667 : Certificate 15 105 := .split 14 c664 c665 c666
private def c668 : Certificate 15 105 := .split 13 c662 c663 c667
private def c669 : Certificate 15 105 := .split 9 c654 c661 c668
private def c670 : Certificate 15 105 := .bad {1,5,12}
private def c671 : Certificate 15 105 := .bad {1,5,12}
private def c672 : Certificate 15 105 := .split 12 c669 c670 c671
private def c673 : Certificate 15 105 := .bad {3,4,5}
private def c674 : Certificate 15 105 := .bad {3,4,5}
private def c675 : Certificate 15 105 := .split 5 c672 c673 c674
private def c676 : Certificate 15 105 := .bad {3,4,5}
private def c677 : Certificate 15 105 := .bad {3,4,9}
private def c678 : Certificate 15 105 := .bad {3,4,9}
private def c679 : Certificate 15 105 := .bad {1,5,12}
private def c680 : Certificate 15 105 := .bad {1,5,12}
private def c681 : Certificate 15 105 := .bad {3,4,13}
private def c682 : Certificate 15 105 := .bad {3,4,13}
private def c683 : Certificate 15 105 := .bad {6,9,14}
private def c684 : Certificate 15 105 := .bad {6,9,14}
private def c685 : Certificate 15 105 := .leaf 93
private def c686 : Certificate 15 105 := .split 14 c683 c684 c685
private def c687 : Certificate 15 105 := .split 13 c681 c682 c686
private def c688 : Certificate 15 105 := .split 12 c679 c680 c687
private def c689 : Certificate 15 105 := .split 9 c677 c678 c688
private def c690 : Certificate 15 105 := .bad {3,4,5}
private def c691 : Certificate 15 105 := .split 5 c676 c689 c690
private def c692 : Certificate 15 105 := .bad {3,4,5}
private def c693 : Certificate 15 105 := .bad {3,4,5}
private def c694 : Certificate 15 105 := .bad {3,4,9}
private def c695 : Certificate 15 105 := .bad {3,4,9}
private def c696 : Certificate 15 105 := .bad {1,5,12}
private def c697 : Certificate 15 105 := .bad {3,4,13}
private def c698 : Certificate 15 105 := .bad {3,4,13}
private def c699 : Certificate 15 105 := .bad {6,9,14}
private def c700 : Certificate 15 105 := .bad {6,9,14}
private def c701 : Certificate 15 105 := .leaf 18
private def c702 : Certificate 15 105 := .split 14 c699 c700 c701
private def c703 : Certificate 15 105 := .split 13 c697 c698 c702
private def c704 : Certificate 15 105 := .bad {1,5,12}
private def c705 : Certificate 15 105 := .split 12 c696 c703 c704
private def c706 : Certificate 15 105 := .split 9 c694 c695 c705
private def c707 : Certificate 15 105 := .split 5 c692 c693 c706
private def c708 : Certificate 15 105 := .split 4 c675 c691 c707
private def c709 : Certificate 15 105 := .bad {0,3,10}
private def c710 : Certificate 15 105 := .bad {0,3,10}
private def c711 : Certificate 15 105 := .split 10 c708 c709 c710
private def c712 : Certificate 15 105 := .bad {0,3,10}
private def c713 : Certificate 15 105 := .bad {0,3,10}
private def c714 : Certificate 15 105 := .bad {3,4,5}
private def c715 : Certificate 15 105 := .bad {3,4,5}
private def c716 : Certificate 15 105 := .bad {3,4,9}
private def c717 : Certificate 15 105 := .bad {1,5,12}
private def c718 : Certificate 15 105 := .bad {3,4,13}
private def c719 : Certificate 15 105 := .bad {6,9,14}
private def c720 : Certificate 15 105 := .leaf 64
private def c721 : Certificate 15 105 := .bad {6,9,14}
private def c722 : Certificate 15 105 := .split 14 c719 c720 c721
private def c723 : Certificate 15 105 := .bad {3,4,13}
private def c724 : Certificate 15 105 := .split 13 c718 c722 c723
private def c725 : Certificate 15 105 := .bad {1,5,12}
private def c726 : Certificate 15 105 := .split 12 c717 c724 c725
private def c727 : Certificate 15 105 := .bad {3,4,9}
private def c728 : Certificate 15 105 := .split 9 c716 c726 c727
private def c729 : Certificate 15 105 := .split 5 c714 c715 c728
private def c730 : Certificate 15 105 := .leaf 58
private def c731 : Certificate 15 105 := .bad {3,5,13}
private def c732 : Certificate 15 105 := .bad {3,5,13}
private def c733 : Certificate 15 105 := .split 13 c730 c731 c732
private def c734 : Certificate 15 105 := .bad {1,5,12}
private def c735 : Certificate 15 105 := .bad {1,5,12}
private def c736 : Certificate 15 105 := .split 12 c733 c734 c735
private def c737 : Certificate 15 105 := .bad {1,5,12}
private def c738 : Certificate 15 105 := .bad {1,5,12}
private def c739 : Certificate 15 105 := .bad {3,5,13}
private def c740 : Certificate 15 105 := .bad {3,5,13}
private def c741 : Certificate 15 105 := .leaf 97
private def c742 : Certificate 15 105 := .split 13 c739 c740 c741
private def c743 : Certificate 15 105 := .split 12 c737 c738 c742
private def c744 : Certificate 15 105 := .bad {1,5,12}
private def c745 : Certificate 15 105 := .bad {3,5,13}
private def c746 : Certificate 15 105 := .leaf 37
private def c747 : Certificate 15 105 := .bad {3,5,13}
private def c748 : Certificate 15 105 := .split 13 c745 c746 c747
private def c749 : Certificate 15 105 := .bad {1,5,12}
private def c750 : Certificate 15 105 := .split 12 c744 c748 c749
private def c751 : Certificate 15 105 := .split 5 c736 c743 c750
private def c752 : Certificate 15 105 := .bad {6,9,14}
private def c753 : Certificate 15 105 := .bad {6,9,14}
private def c754 : Certificate 15 105 := .split 14 c751 c752 c753
private def c755 : Certificate 15 105 := .bad {3,4,9}
private def c756 : Certificate 15 105 := .bad {3,4,9}
private def c757 : Certificate 15 105 := .split 9 c754 c755 c756
private def c758 : Certificate 15 105 := .bad {3,4,5}
private def c759 : Certificate 15 105 := .bad {3,4,5}
private def c760 : Certificate 15 105 := .bad {3,4,9}
private def c761 : Certificate 15 105 := .bad {3,4,9}
private def c762 : Certificate 15 105 := .bad {1,5,12}
private def c763 : Certificate 15 105 := .bad {3,4,13}
private def c764 : Certificate 15 105 := .bad {6,9,14}
private def c765 : Certificate 15 105 := .bad {6,9,14}
private def c766 : Certificate 15 105 := .leaf 20
private def c767 : Certificate 15 105 := .split 14 c764 c765 c766
private def c768 : Certificate 15 105 := .bad {3,4,13}
private def c769 : Certificate 15 105 := .split 13 c763 c767 c768
private def c770 : Certificate 15 105 := .bad {1,5,12}
private def c771 : Certificate 15 105 := .split 12 c762 c769 c770
private def c772 : Certificate 15 105 := .split 9 c760 c761 c771
private def c773 : Certificate 15 105 := .split 5 c758 c759 c772
private def c774 : Certificate 15 105 := .split 4 c729 c757 c773
private def c775 : Certificate 15 105 := .split 10 c712 c713 c774
private def c776 : Certificate 15 105 := .bad {0,3,10}
private def c777 : Certificate 15 105 := .bad {3,4,5}
private def c778 : Certificate 15 105 := .bad {3,4,9}
private def c779 : Certificate 15 105 := .bad {1,5,12}
private def c780 : Certificate 15 105 := .bad {1,5,12}
private def c781 : Certificate 15 105 := .bad {3,4,13}
private def c782 : Certificate 15 105 := .bad {6,9,14}
private def c783 : Certificate 15 105 := .leaf 73
private def c784 : Certificate 15 105 := .bad {6,9,14}
private def c785 : Certificate 15 105 := .split 14 c782 c783 c784
private def c786 : Certificate 15 105 := .bad {3,4,13}
private def c787 : Certificate 15 105 := .split 13 c781 c785 c786
private def c788 : Certificate 15 105 := .split 12 c779 c780 c787
private def c789 : Certificate 15 105 := .bad {3,4,9}
private def c790 : Certificate 15 105 := .split 9 c778 c788 c789
private def c791 : Certificate 15 105 := .bad {3,4,5}
private def c792 : Certificate 15 105 := .split 5 c777 c790 c791
private def c793 : Certificate 15 105 := .bad {3,4,5}
private def c794 : Certificate 15 105 := .bad {3,4,9}
private def c795 : Certificate 15 105 := .bad {1,5,12}
private def c796 : Certificate 15 105 := .bad {1,5,12}
private def c797 : Certificate 15 105 := .bad {3,4,13}
private def c798 : Certificate 15 105 := .bad {3,4,13}
private def c799 : Certificate 15 105 := .bad {6,9,14}
private def c800 : Certificate 15 105 := .leaf 100
private def c801 : Certificate 15 105 := .bad {6,9,14}
private def c802 : Certificate 15 105 := .split 14 c799 c800 c801
private def c803 : Certificate 15 105 := .split 13 c797 c798 c802
private def c804 : Certificate 15 105 := .split 12 c795 c796 c803
private def c805 : Certificate 15 105 := .bad {3,4,9}
private def c806 : Certificate 15 105 := .split 9 c794 c804 c805
private def c807 : Certificate 15 105 := .bad {3,4,5}
private def c808 : Certificate 15 105 := .split 5 c793 c806 c807
private def c809 : Certificate 15 105 := .leaf 49
private def c810 : Certificate 15 105 := .bad {6,9,14}
private def c811 : Certificate 15 105 := .bad {6,9,14}
private def c812 : Certificate 15 105 := .split 14 c809 c810 c811
private def c813 : Certificate 15 105 := .bad {1,5,12}
private def c814 : Certificate 15 105 := .bad {1,5,12}
private def c815 : Certificate 15 105 := .split 12 c812 c813 c814
private def c816 : Certificate 15 105 := .bad {3,5,9}
private def c817 : Certificate 15 105 := .bad {3,5,9}
private def c818 : Certificate 15 105 := .split 9 c815 c816 c817
private def c819 : Certificate 15 105 := .bad {3,5,9}
private def c820 : Certificate 15 105 := .bad {1,5,12}
private def c821 : Certificate 15 105 := .bad {1,5,12}
private def c822 : Certificate 15 105 := .bad {6,9,14}
private def c823 : Certificate 15 105 := .leaf 40
private def c824 : Certificate 15 105 := .bad {6,9,14}
private def c825 : Certificate 15 105 := .split 14 c822 c823 c824
private def c826 : Certificate 15 105 := .split 12 c820 c821 c825
private def c827 : Certificate 15 105 := .bad {3,5,9}
private def c828 : Certificate 15 105 := .split 9 c819 c826 c827
private def c829 : Certificate 15 105 := .bad {3,5,9}
private def c830 : Certificate 15 105 := .bad {3,5,9}
private def c831 : Certificate 15 105 := .bad {1,5,12}
private def c832 : Certificate 15 105 := .bad {6,9,14}
private def c833 : Certificate 15 105 := .bad {6,9,14}
private def c834 : Certificate 15 105 := .leaf 19
private def c835 : Certificate 15 105 := .split 14 c832 c833 c834
private def c836 : Certificate 15 105 := .bad {1,5,12}
private def c837 : Certificate 15 105 := .split 12 c831 c835 c836
private def c838 : Certificate 15 105 := .split 9 c829 c830 c837
private def c839 : Certificate 15 105 := .split 5 c818 c828 c838
private def c840 : Certificate 15 105 := .bad {3,4,13}
private def c841 : Certificate 15 105 := .bad {3,4,13}
private def c842 : Certificate 15 105 := .split 13 c839 c840 c841
private def c843 : Certificate 15 105 := .split 4 c792 c808 c842
private def c844 : Certificate 15 105 := .bad {0,3,10}
private def c845 : Certificate 15 105 := .split 10 c776 c843 c844
private def c846 : Certificate 15 105 := .split 3 c711 c775 c845
private def c847 : Certificate 15 105 := .bad {1,2,8}
private def c848 : Certificate 15 105 := .bad {1,2,8}
private def c849 : Certificate 15 105 := .split 8 c846 c847 c848
private def c850 : Certificate 15 105 := .bad {0,2,7}
private def c851 : Certificate 15 105 := .bad {0,2,7}
private def c852 : Certificate 15 105 := .split 7 c849 c850 c851
private def c853 : Certificate 15 105 := .bad {0,2,4}
private def c854 : Certificate 15 105 := .bad {0,2,4}
private def c855 : Certificate 15 105 := .bad {1,2,5}
private def c856 : Certificate 15 105 := .bad {1,2,5}
private def c857 : Certificate 15 105 := .bad {0,2,7}
private def c858 : Certificate 15 105 := .bad {0,2,7}
private def c859 : Certificate 15 105 := .bad {1,2,8}
private def c860 : Certificate 15 105 := .bad {1,2,8}
private def c861 : Certificate 15 105 := .bad {4,5,9}
private def c862 : Certificate 15 105 := .bad {4,5,9}
private def c863 : Certificate 15 105 := .bad {1,2,12}
private def c864 : Certificate 15 105 := .bad {6,7,14}
private def c865 : Certificate 15 105 := .bad {6,7,14}
private def c866 : Certificate 15 105 := .bad {3,4,13}
private def c867 : Certificate 15 105 := .bad {3,4,13}
private def c868 : Certificate 15 105 := .leaf 12
private def c869 : Certificate 15 105 := .split 13 c866 c867 c868
private def c870 : Certificate 15 105 := .bad {0,3,10}
private def c871 : Certificate 15 105 := .bad {0,3,10}
private def c872 : Certificate 15 105 := .split 10 c869 c870 c871
private def c873 : Certificate 15 105 := .bad {0,3,10}
private def c874 : Certificate 15 105 := .bad {0,3,10}
private def c875 : Certificate 15 105 := .bad {3,4,13}
private def c876 : Certificate 15 105 := .leaf 14
private def c877 : Certificate 15 105 := .bad {3,4,13}
private def c878 : Certificate 15 105 := .split 13 c875 c876 c877
private def c879 : Certificate 15 105 := .split 10 c873 c874 c878
private def c880 : Certificate 15 105 := .bad {0,3,10}
private def c881 : Certificate 15 105 := .leaf 13
private def c882 : Certificate 15 105 := .bad {3,4,13}
private def c883 : Certificate 15 105 := .bad {3,4,13}
private def c884 : Certificate 15 105 := .split 13 c881 c882 c883
private def c885 : Certificate 15 105 := .bad {0,3,10}
private def c886 : Certificate 15 105 := .split 10 c880 c884 c885
private def c887 : Certificate 15 105 := .split 3 c872 c879 c886
private def c888 : Certificate 15 105 := .split 14 c864 c865 c887
private def c889 : Certificate 15 105 := .bad {1,2,12}
private def c890 : Certificate 15 105 := .split 12 c863 c888 c889
private def c891 : Certificate 15 105 := .split 9 c861 c862 c890
private def c892 : Certificate 15 105 := .split 8 c859 c860 c891
private def c893 : Certificate 15 105 := .split 7 c857 c858 c892
private def c894 : Certificate 15 105 := .split 5 c855 c856 c893
private def c895 : Certificate 15 105 := .split 4 c853 c854 c894
private def c896 : Certificate 15 105 := .split 2 c647 c852 c895
private def c897 : Certificate 15 105 := .bad {0,1,6}
private def c898 : Certificate 15 105 := .bad {0,1,6}
private def c899 : Certificate 15 105 := .split 6 c896 c897 c898
private def c900 : Certificate 15 105 := .bad {0,1,3}
private def c901 : Certificate 15 105 := .bad {0,1,3}
private def c902 : Certificate 15 105 := .bad {0,1,6}
private def c903 : Certificate 15 105 := .bad {0,1,6}
private def c904 : Certificate 15 105 := .bad {0,1,10}
private def c905 : Certificate 15 105 := .bad {0,2,4}
private def c906 : Certificate 15 105 := .bad {0,2,4}
private def c907 : Certificate 15 105 := .bad {1,2,5}
private def c908 : Certificate 15 105 := .bad {0,2,7}
private def c909 : Certificate 15 105 := .bad {1,2,8}
private def c910 : Certificate 15 105 := .bad {3,5,9}
private def c911 : Certificate 15 105 := .bad {1,2,12}
private def c912 : Certificate 15 105 := .bad {6,7,14}
private def c913 : Certificate 15 105 := .bad {6,7,14}
private def c914 : Certificate 15 105 := .leaf 80
private def c915 : Certificate 15 105 := .split 14 c912 c913 c914
private def c916 : Certificate 15 105 := .bad {3,4,13}
private def c917 : Certificate 15 105 := .bad {3,4,13}
private def c918 : Certificate 15 105 := .split 13 c915 c916 c917
private def c919 : Certificate 15 105 := .bad {1,2,12}
private def c920 : Certificate 15 105 := .split 12 c911 c918 c919
private def c921 : Certificate 15 105 := .bad {3,5,9}
private def c922 : Certificate 15 105 := .split 9 c910 c920 c921
private def c923 : Certificate 15 105 := .bad {1,2,8}
private def c924 : Certificate 15 105 := .split 8 c909 c922 c923
private def c925 : Certificate 15 105 := .bad {0,2,7}
private def c926 : Certificate 15 105 := .split 7 c908 c924 c925
private def c927 : Certificate 15 105 := .bad {1,2,5}
private def c928 : Certificate 15 105 := .split 5 c907 c926 c927
private def c929 : Certificate 15 105 := .split 4 c905 c906 c928
private def c930 : Certificate 15 105 := .bad {1,2,5}
private def c931 : Certificate 15 105 := .bad {1,2,8}
private def c932 : Certificate 15 105 := .bad {3,5,9}
private def c933 : Certificate 15 105 := .bad {1,2,12}
private def c934 : Certificate 15 105 := .bad {1,2,12}
private def c935 : Certificate 15 105 := .bad {6,7,14}
private def c936 : Certificate 15 105 := .bad {3,4,13}
private def c937 : Certificate 15 105 := .leaf 74
private def c938 : Certificate 15 105 := .bad {3,4,13}
private def c939 : Certificate 15 105 := .split 13 c936 c937 c938
private def c940 : Certificate 15 105 := .bad {3,4,13}
private def c941 : Certificate 15 105 := .bad {3,4,13}
private def c942 : Certificate 15 105 := .leaf 101
private def c943 : Certificate 15 105 := .split 13 c940 c941 c942
private def c944 : Certificate 15 105 := .leaf 41
private def c945 : Certificate 15 105 := .bad {3,4,13}
private def c946 : Certificate 15 105 := .bad {3,4,13}
private def c947 : Certificate 15 105 := .split 13 c944 c945 c946
private def c948 : Certificate 15 105 := .split 4 c939 c943 c947
private def c949 : Certificate 15 105 := .bad {6,7,14}
private def c950 : Certificate 15 105 := .split 14 c935 c948 c949
private def c951 : Certificate 15 105 := .split 12 c933 c934 c950
private def c952 : Certificate 15 105 := .bad {3,5,9}
private def c953 : Certificate 15 105 := .split 9 c932 c951 c952
private def c954 : Certificate 15 105 := .bad {1,2,8}
private def c955 : Certificate 15 105 := .split 8 c931 c953 c954
private def c956 : Certificate 15 105 := .bad {0,2,7}
private def c957 : Certificate 15 105 := .bad {0,2,7}
private def c958 : Certificate 15 105 := .split 7 c955 c956 c957
private def c959 : Certificate 15 105 := .bad {1,2,5}
private def c960 : Certificate 15 105 := .split 5 c930 c958 c959
private def c961 : Certificate 15 105 := .bad {0,2,4}
private def c962 : Certificate 15 105 := .bad {0,2,4}
private def c963 : Certificate 15 105 := .bad {0,2,7}
private def c964 : Certificate 15 105 := .bad {0,2,7}
private def c965 : Certificate 15 105 := .leaf 47
private def c966 : Certificate 15 105 := .bad {3,5,9}
private def c967 : Certificate 15 105 := .bad {3,5,9}
private def c968 : Certificate 15 105 := .split 9 c965 c966 c967
private def c969 : Certificate 15 105 := .bad {1,5,8}
private def c970 : Certificate 15 105 := .bad {1,5,8}
private def c971 : Certificate 15 105 := .split 8 c968 c969 c970
private def c972 : Certificate 15 105 := .bad {1,5,8}
private def c973 : Certificate 15 105 := .bad {3,5,9}
private def c974 : Certificate 15 105 := .leaf 26
private def c975 : Certificate 15 105 := .bad {3,5,9}
private def c976 : Certificate 15 105 := .split 9 c973 c974 c975
private def c977 : Certificate 15 105 := .bad {1,5,8}
private def c978 : Certificate 15 105 := .split 8 c972 c976 c977
private def c979 : Certificate 15 105 := .bad {1,5,8}
private def c980 : Certificate 15 105 := .bad {1,5,8}
private def c981 : Certificate 15 105 := .bad {3,5,9}
private def c982 : Certificate 15 105 := .bad {3,5,9}
private def c983 : Certificate 15 105 := .leaf 8
private def c984 : Certificate 15 105 := .split 9 c981 c982 c983
private def c985 : Certificate 15 105 := .split 8 c979 c980 c984
private def c986 : Certificate 15 105 := .split 5 c971 c978 c985
private def c987 : Certificate 15 105 := .bad {6,7,14}
private def c988 : Certificate 15 105 := .bad {6,7,14}
private def c989 : Certificate 15 105 := .split 14 c986 c987 c988
private def c990 : Certificate 15 105 := .bad {3,4,13}
private def c991 : Certificate 15 105 := .bad {3,4,13}
private def c992 : Certificate 15 105 := .split 13 c989 c990 c991
private def c993 : Certificate 15 105 := .bad {1,2,12}
private def c994 : Certificate 15 105 := .bad {1,2,12}
private def c995 : Certificate 15 105 := .split 12 c992 c993 c994
private def c996 : Certificate 15 105 := .split 7 c963 c964 c995
private def c997 : Certificate 15 105 := .split 4 c961 c962 c996
private def c998 : Certificate 15 105 := .split 2 c929 c960 c997
private def c999 : Certificate 15 105 := .bad {0,1,10}
private def c1000 : Certificate 15 105 := .split 10 c904 c998 c999
private def c1001 : Certificate 15 105 := .split 6 c902 c903 c1000
private def c1002 : Certificate 15 105 := .split 3 c900 c901 c1001
private def c1003 : Certificate 15 105 := .split 1 c604 c899 c1002
private def c1004 : Certificate 15 105 := .bad {0,1,3}
private def c1005 : Certificate 15 105 := .bad {0,1,6}
private def c1006 : Certificate 15 105 := .bad {0,1,10}
private def c1007 : Certificate 15 105 := .bad {0,2,4}
private def c1008 : Certificate 15 105 := .bad {0,2,7}
private def c1009 : Certificate 15 105 := .leaf 56
private def c1010 : Certificate 15 105 := .bad {6,8,14}
private def c1011 : Certificate 15 105 := .bad {6,8,14}
private def c1012 : Certificate 15 105 := .split 14 c1009 c1010 c1011
private def c1013 : Certificate 15 105 := .bad {1,8,12}
private def c1014 : Certificate 15 105 := .bad {1,8,12}
private def c1015 : Certificate 15 105 := .split 12 c1012 c1013 c1014
private def c1016 : Certificate 15 105 := .bad {1,8,12}
private def c1017 : Certificate 15 105 := .bad {6,8,14}
private def c1018 : Certificate 15 105 := .bad {6,8,14}
private def c1019 : Certificate 15 105 := .leaf 83
private def c1020 : Certificate 15 105 := .split 14 c1017 c1018 c1019
private def c1021 : Certificate 15 105 := .bad {1,8,12}
private def c1022 : Certificate 15 105 := .split 12 c1016 c1020 c1021
private def c1023 : Certificate 15 105 := .bad {1,8,12}
private def c1024 : Certificate 15 105 := .bad {1,8,12}
private def c1025 : Certificate 15 105 := .bad {6,8,14}
private def c1026 : Certificate 15 105 := .leaf 32
private def c1027 : Certificate 15 105 := .bad {6,8,14}
private def c1028 : Certificate 15 105 := .split 14 c1025 c1026 c1027
private def c1029 : Certificate 15 105 := .split 12 c1023 c1024 c1028
private def c1030 : Certificate 15 105 := .split 8 c1015 c1022 c1029
private def c1031 : Certificate 15 105 := .bad {3,5,13}
private def c1032 : Certificate 15 105 := .bad {3,5,13}
private def c1033 : Certificate 15 105 := .split 13 c1030 c1031 c1032
private def c1034 : Certificate 15 105 := .bad {3,4,9}
private def c1035 : Certificate 15 105 := .bad {3,4,9}
private def c1036 : Certificate 15 105 := .split 9 c1033 c1034 c1035
private def c1037 : Certificate 15 105 := .bad {0,2,7}
private def c1038 : Certificate 15 105 := .split 7 c1008 c1036 c1037
private def c1039 : Certificate 15 105 := .bad {1,2,5}
private def c1040 : Certificate 15 105 := .bad {1,2,5}
private def c1041 : Certificate 15 105 := .split 5 c1038 c1039 c1040
private def c1042 : Certificate 15 105 := .bad {0,2,4}
private def c1043 : Certificate 15 105 := .split 4 c1007 c1041 c1042
private def c1044 : Certificate 15 105 := .bad {0,2,4}
private def c1045 : Certificate 15 105 := .bad {1,2,5}
private def c1046 : Certificate 15 105 := .bad {0,2,7}
private def c1047 : Certificate 15 105 := .bad {1,2,8}
private def c1048 : Certificate 15 105 := .bad {1,2,8}
private def c1049 : Certificate 15 105 := .bad {1,2,12}
private def c1050 : Certificate 15 105 := .bad {1,2,12}
private def c1051 : Certificate 15 105 := .bad {3,5,13}
private def c1052 : Certificate 15 105 := .bad {3,5,13}
private def c1053 : Certificate 15 105 := .bad {6,8,14}
private def c1054 : Certificate 15 105 := .leaf 94
private def c1055 : Certificate 15 105 := .bad {6,8,14}
private def c1056 : Certificate 15 105 := .split 14 c1053 c1054 c1055
private def c1057 : Certificate 15 105 := .split 13 c1051 c1052 c1056
private def c1058 : Certificate 15 105 := .split 12 c1049 c1050 c1057
private def c1059 : Certificate 15 105 := .bad {3,4,9}
private def c1060 : Certificate 15 105 := .bad {3,4,9}
private def c1061 : Certificate 15 105 := .split 9 c1058 c1059 c1060
private def c1062 : Certificate 15 105 := .split 8 c1047 c1048 c1061
private def c1063 : Certificate 15 105 := .bad {0,2,7}
private def c1064 : Certificate 15 105 := .split 7 c1046 c1062 c1063
private def c1065 : Certificate 15 105 := .bad {1,2,5}
private def c1066 : Certificate 15 105 := .split 5 c1045 c1064 c1065
private def c1067 : Certificate 15 105 := .bad {0,2,4}
private def c1068 : Certificate 15 105 := .split 4 c1044 c1066 c1067
private def c1069 : Certificate 15 105 := .bad {1,2,5}
private def c1070 : Certificate 15 105 := .bad {1,2,5}
private def c1071 : Certificate 15 105 := .bad {1,2,8}
private def c1072 : Certificate 15 105 := .bad {1,2,8}
private def c1073 : Certificate 15 105 := .bad {1,2,12}
private def c1074 : Certificate 15 105 := .bad {1,2,12}
private def c1075 : Certificate 15 105 := .bad {3,5,13}
private def c1076 : Certificate 15 105 := .bad {6,8,14}
private def c1077 : Certificate 15 105 := .bad {3,4,9}
private def c1078 : Certificate 15 105 := .leaf 60
private def c1079 : Certificate 15 105 := .bad {3,4,9}
private def c1080 : Certificate 15 105 := .split 9 c1077 c1078 c1079
private def c1081 : Certificate 15 105 := .bad {0,4,7}
private def c1082 : Certificate 15 105 := .bad {0,4,7}
private def c1083 : Certificate 15 105 := .split 7 c1080 c1081 c1082
private def c1084 : Certificate 15 105 := .bad {0,4,7}
private def c1085 : Certificate 15 105 := .leaf 21
private def c1086 : Certificate 15 105 := .bad {3,4,9}
private def c1087 : Certificate 15 105 := .bad {3,4,9}
private def c1088 : Certificate 15 105 := .split 9 c1085 c1086 c1087
private def c1089 : Certificate 15 105 := .bad {0,4,7}
private def c1090 : Certificate 15 105 := .split 7 c1084 c1088 c1089
private def c1091 : Certificate 15 105 := .bad {0,4,7}
private def c1092 : Certificate 15 105 := .bad {0,4,7}
private def c1093 : Certificate 15 105 := .bad {3,4,9}
private def c1094 : Certificate 15 105 := .bad {3,4,9}
private def c1095 : Certificate 15 105 := .leaf 9
private def c1096 : Certificate 15 105 := .split 9 c1093 c1094 c1095
private def c1097 : Certificate 15 105 := .split 7 c1091 c1092 c1096
private def c1098 : Certificate 15 105 := .split 4 c1083 c1090 c1097
private def c1099 : Certificate 15 105 := .bad {6,8,14}
private def c1100 : Certificate 15 105 := .split 14 c1076 c1098 c1099
private def c1101 : Certificate 15 105 := .bad {3,5,13}
private def c1102 : Certificate 15 105 := .split 13 c1075 c1100 c1101
private def c1103 : Certificate 15 105 := .split 12 c1073 c1074 c1102
private def c1104 : Certificate 15 105 := .split 8 c1071 c1072 c1103
private def c1105 : Certificate 15 105 := .split 5 c1069 c1070 c1104
private def c1106 : Certificate 15 105 := .split 2 c1043 c1068 c1105
private def c1107 : Certificate 15 105 := .bad {0,1,10}
private def c1108 : Certificate 15 105 := .split 10 c1006 c1106 c1107
private def c1109 : Certificate 15 105 := .bad {0,1,6}
private def c1110 : Certificate 15 105 := .split 6 c1005 c1108 c1109
private def c1111 : Certificate 15 105 := .bad {0,1,3}
private def c1112 : Certificate 15 105 := .split 3 c1004 c1110 c1111
private def c1113 : Certificate 15 105 := .bad {0,1,3}
private def c1114 : Certificate 15 105 := .bad {0,1,6}
private def c1115 : Certificate 15 105 := .bad {0,1,10}
private def c1116 : Certificate 15 105 := .bad {0,1,10}
private def c1117 : Certificate 15 105 := .bad {0,2,4}
private def c1118 : Certificate 15 105 := .bad {1,2,5}
private def c1119 : Certificate 15 105 := .bad {1,2,5}
private def c1120 : Certificate 15 105 := .bad {0,2,7}
private def c1121 : Certificate 15 105 := .bad {1,2,8}
private def c1122 : Certificate 15 105 := .bad {1,2,12}
private def c1123 : Certificate 15 105 := .bad {3,5,13}
private def c1124 : Certificate 15 105 := .bad {6,8,14}
private def c1125 : Certificate 15 105 := .bad {6,8,14}
private def c1126 : Certificate 15 105 := .leaf 79
private def c1127 : Certificate 15 105 := .split 14 c1124 c1125 c1126
private def c1128 : Certificate 15 105 := .bad {3,5,13}
private def c1129 : Certificate 15 105 := .split 13 c1123 c1127 c1128
private def c1130 : Certificate 15 105 := .bad {1,2,12}
private def c1131 : Certificate 15 105 := .split 12 c1122 c1129 c1130
private def c1132 : Certificate 15 105 := .bad {3,4,9}
private def c1133 : Certificate 15 105 := .bad {3,4,9}
private def c1134 : Certificate 15 105 := .split 9 c1131 c1132 c1133
private def c1135 : Certificate 15 105 := .bad {1,2,8}
private def c1136 : Certificate 15 105 := .split 8 c1121 c1134 c1135
private def c1137 : Certificate 15 105 := .bad {0,2,7}
private def c1138 : Certificate 15 105 := .split 7 c1120 c1136 c1137
private def c1139 : Certificate 15 105 := .split 5 c1118 c1119 c1138
private def c1140 : Certificate 15 105 := .bad {0,2,4}
private def c1141 : Certificate 15 105 := .split 4 c1117 c1139 c1140
private def c1142 : Certificate 15 105 := .bad {0,2,4}
private def c1143 : Certificate 15 105 := .bad {0,2,7}
private def c1144 : Certificate 15 105 := .leaf 59
private def c1145 : Certificate 15 105 := .bad {3,5,13}
private def c1146 : Certificate 15 105 := .bad {3,5,13}
private def c1147 : Certificate 15 105 := .split 13 c1144 c1145 c1146
private def c1148 : Certificate 15 105 := .bad {1,5,12}
private def c1149 : Certificate 15 105 := .bad {1,5,12}
private def c1150 : Certificate 15 105 := .split 12 c1147 c1148 c1149
private def c1151 : Certificate 15 105 := .bad {1,5,12}
private def c1152 : Certificate 15 105 := .bad {1,5,12}
private def c1153 : Certificate 15 105 := .bad {3,5,13}
private def c1154 : Certificate 15 105 := .bad {3,5,13}
private def c1155 : Certificate 15 105 := .leaf 98
private def c1156 : Certificate 15 105 := .split 13 c1153 c1154 c1155
private def c1157 : Certificate 15 105 := .split 12 c1151 c1152 c1156
private def c1158 : Certificate 15 105 := .bad {1,5,12}
private def c1159 : Certificate 15 105 := .bad {3,5,13}
private def c1160 : Certificate 15 105 := .leaf 38
private def c1161 : Certificate 15 105 := .bad {3,5,13}
private def c1162 : Certificate 15 105 := .split 13 c1159 c1160 c1161
private def c1163 : Certificate 15 105 := .bad {1,5,12}
private def c1164 : Certificate 15 105 := .split 12 c1158 c1162 c1163
private def c1165 : Certificate 15 105 := .split 5 c1150 c1157 c1164
private def c1166 : Certificate 15 105 := .bad {6,8,14}
private def c1167 : Certificate 15 105 := .bad {6,8,14}
private def c1168 : Certificate 15 105 := .split 14 c1165 c1166 c1167
private def c1169 : Certificate 15 105 := .bad {3,4,9}
private def c1170 : Certificate 15 105 := .bad {3,4,9}
private def c1171 : Certificate 15 105 := .split 9 c1168 c1169 c1170
private def c1172 : Certificate 15 105 := .bad {1,2,8}
private def c1173 : Certificate 15 105 := .bad {1,2,8}
private def c1174 : Certificate 15 105 := .split 8 c1171 c1172 c1173
private def c1175 : Certificate 15 105 := .bad {0,2,7}
private def c1176 : Certificate 15 105 := .split 7 c1143 c1174 c1175
private def c1177 : Certificate 15 105 := .bad {0,2,4}
private def c1178 : Certificate 15 105 := .split 4 c1142 c1176 c1177
private def c1179 : Certificate 15 105 := .bad {1,2,5}
private def c1180 : Certificate 15 105 := .bad {1,2,5}
private def c1181 : Certificate 15 105 := .bad {1,2,8}
private def c1182 : Certificate 15 105 := .bad {1,2,8}
private def c1183 : Certificate 15 105 := .bad {1,2,12}
private def c1184 : Certificate 15 105 := .bad {3,5,13}
private def c1185 : Certificate 15 105 := .bad {6,8,14}
private def c1186 : Certificate 15 105 := .bad {3,4,9}
private def c1187 : Certificate 15 105 := .leaf 62
private def c1188 : Certificate 15 105 := .bad {3,4,9}
private def c1189 : Certificate 15 105 := .split 9 c1186 c1187 c1188
private def c1190 : Certificate 15 105 := .bad {0,4,7}
private def c1191 : Certificate 15 105 := .bad {0,4,7}
private def c1192 : Certificate 15 105 := .split 7 c1189 c1190 c1191
private def c1193 : Certificate 15 105 := .bad {0,4,7}
private def c1194 : Certificate 15 105 := .leaf 23
private def c1195 : Certificate 15 105 := .bad {3,4,9}
private def c1196 : Certificate 15 105 := .bad {3,4,9}
private def c1197 : Certificate 15 105 := .split 9 c1194 c1195 c1196
private def c1198 : Certificate 15 105 := .bad {0,4,7}
private def c1199 : Certificate 15 105 := .split 7 c1193 c1197 c1198
private def c1200 : Certificate 15 105 := .bad {0,4,7}
private def c1201 : Certificate 15 105 := .bad {0,4,7}
private def c1202 : Certificate 15 105 := .bad {3,4,9}
private def c1203 : Certificate 15 105 := .bad {3,4,9}
private def c1204 : Certificate 15 105 := .leaf 11
private def c1205 : Certificate 15 105 := .split 9 c1202 c1203 c1204
private def c1206 : Certificate 15 105 := .split 7 c1200 c1201 c1205
private def c1207 : Certificate 15 105 := .split 4 c1192 c1199 c1206
private def c1208 : Certificate 15 105 := .bad {6,8,14}
private def c1209 : Certificate 15 105 := .split 14 c1185 c1207 c1208
private def c1210 : Certificate 15 105 := .bad {3,5,13}
private def c1211 : Certificate 15 105 := .split 13 c1184 c1209 c1210
private def c1212 : Certificate 15 105 := .bad {1,2,12}
private def c1213 : Certificate 15 105 := .split 12 c1183 c1211 c1212
private def c1214 : Certificate 15 105 := .split 8 c1181 c1182 c1213
private def c1215 : Certificate 15 105 := .split 5 c1179 c1180 c1214
private def c1216 : Certificate 15 105 := .split 2 c1141 c1178 c1215
private def c1217 : Certificate 15 105 := .split 10 c1115 c1116 c1216
private def c1218 : Certificate 15 105 := .bad {0,1,6}
private def c1219 : Certificate 15 105 := .split 6 c1114 c1217 c1218
private def c1220 : Certificate 15 105 := .bad {0,1,3}
private def c1221 : Certificate 15 105 := .split 3 c1113 c1219 c1220
private def c1222 : Certificate 15 105 := .bad {0,2,4}
private def c1223 : Certificate 15 105 := .bad {1,2,5}
private def c1224 : Certificate 15 105 := .bad {0,2,7}
private def c1225 : Certificate 15 105 := .bad {1,2,8}
private def c1226 : Certificate 15 105 := .bad {1,2,12}
private def c1227 : Certificate 15 105 := .bad {4,5,13}
private def c1228 : Certificate 15 105 := .bad {4,5,13}
private def c1229 : Certificate 15 105 := .bad {7,8,14}
private def c1230 : Certificate 15 105 := .bad {7,8,14}
private def c1231 : Certificate 15 105 := .bad {3,4,9}
private def c1232 : Certificate 15 105 := .bad {3,4,9}
private def c1233 : Certificate 15 105 := .leaf 87
private def c1234 : Certificate 15 105 := .split 9 c1231 c1232 c1233
private def c1235 : Certificate 15 105 := .bad {0,3,6}
private def c1236 : Certificate 15 105 := .bad {0,3,6}
private def c1237 : Certificate 15 105 := .split 6 c1234 c1235 c1236
private def c1238 : Certificate 15 105 := .bad {0,3,6}
private def c1239 : Certificate 15 105 := .leaf 88
private def c1240 : Certificate 15 105 := .bad {3,4,9}
private def c1241 : Certificate 15 105 := .bad {3,4,9}
private def c1242 : Certificate 15 105 := .split 9 c1239 c1240 c1241
private def c1243 : Certificate 15 105 := .bad {0,3,6}
private def c1244 : Certificate 15 105 := .split 6 c1238 c1242 c1243
private def c1245 : Certificate 15 105 := .bad {0,3,6}
private def c1246 : Certificate 15 105 := .bad {0,3,6}
private def c1247 : Certificate 15 105 := .bad {3,4,9}
private def c1248 : Certificate 15 105 := .leaf 89
private def c1249 : Certificate 15 105 := .bad {3,4,9}
private def c1250 : Certificate 15 105 := .split 9 c1247 c1248 c1249
private def c1251 : Certificate 15 105 := .split 6 c1245 c1246 c1250
private def c1252 : Certificate 15 105 := .split 3 c1237 c1244 c1251
private def c1253 : Certificate 15 105 := .split 14 c1229 c1230 c1252
private def c1254 : Certificate 15 105 := .split 13 c1227 c1228 c1253
private def c1255 : Certificate 15 105 := .bad {1,2,12}
private def c1256 : Certificate 15 105 := .split 12 c1226 c1254 c1255
private def c1257 : Certificate 15 105 := .bad {1,2,8}
private def c1258 : Certificate 15 105 := .split 8 c1225 c1256 c1257
private def c1259 : Certificate 15 105 := .bad {0,2,7}
private def c1260 : Certificate 15 105 := .split 7 c1224 c1258 c1259
private def c1261 : Certificate 15 105 := .bad {1,2,5}
private def c1262 : Certificate 15 105 := .split 5 c1223 c1260 c1261
private def c1263 : Certificate 15 105 := .bad {0,2,4}
private def c1264 : Certificate 15 105 := .split 4 c1222 c1262 c1263
private def c1265 : Certificate 15 105 := .bad {0,2,4}
private def c1266 : Certificate 15 105 := .bad {1,2,5}
private def c1267 : Certificate 15 105 := .bad {0,2,7}
private def c1268 : Certificate 15 105 := .bad {1,2,8}
private def c1269 : Certificate 15 105 := .bad {1,2,12}
private def c1270 : Certificate 15 105 := .bad {1,2,12}
private def c1271 : Certificate 15 105 := .bad {4,5,13}
private def c1272 : Certificate 15 105 := .bad {4,5,13}
private def c1273 : Certificate 15 105 := .bad {7,8,14}
private def c1274 : Certificate 15 105 := .bad {7,8,14}
private def c1275 : Certificate 15 105 := .bad {3,4,9}
private def c1276 : Certificate 15 105 := .bad {3,4,9}
private def c1277 : Certificate 15 105 := .leaf 102
private def c1278 : Certificate 15 105 := .split 9 c1275 c1276 c1277
private def c1279 : Certificate 15 105 := .bad {0,3,6}
private def c1280 : Certificate 15 105 := .bad {0,3,6}
private def c1281 : Certificate 15 105 := .split 6 c1278 c1279 c1280
private def c1282 : Certificate 15 105 := .bad {0,3,6}
private def c1283 : Certificate 15 105 := .leaf 103
private def c1284 : Certificate 15 105 := .bad {3,4,9}
private def c1285 : Certificate 15 105 := .bad {3,4,9}
private def c1286 : Certificate 15 105 := .split 9 c1283 c1284 c1285
private def c1287 : Certificate 15 105 := .bad {0,3,6}
private def c1288 : Certificate 15 105 := .split 6 c1282 c1286 c1287
private def c1289 : Certificate 15 105 := .bad {0,3,6}
private def c1290 : Certificate 15 105 := .bad {0,3,6}
private def c1291 : Certificate 15 105 := .bad {3,4,9}
private def c1292 : Certificate 15 105 := .leaf 104
private def c1293 : Certificate 15 105 := .bad {3,4,9}
private def c1294 : Certificate 15 105 := .split 9 c1291 c1292 c1293
private def c1295 : Certificate 15 105 := .split 6 c1289 c1290 c1294
private def c1296 : Certificate 15 105 := .split 3 c1281 c1288 c1295
private def c1297 : Certificate 15 105 := .split 14 c1273 c1274 c1296
private def c1298 : Certificate 15 105 := .split 13 c1271 c1272 c1297
private def c1299 : Certificate 15 105 := .split 12 c1269 c1270 c1298
private def c1300 : Certificate 15 105 := .bad {1,2,8}
private def c1301 : Certificate 15 105 := .split 8 c1268 c1299 c1300
private def c1302 : Certificate 15 105 := .bad {0,2,7}
private def c1303 : Certificate 15 105 := .split 7 c1267 c1301 c1302
private def c1304 : Certificate 15 105 := .bad {1,2,5}
private def c1305 : Certificate 15 105 := .split 5 c1266 c1303 c1304
private def c1306 : Certificate 15 105 := .bad {0,2,4}
private def c1307 : Certificate 15 105 := .split 4 c1265 c1305 c1306
private def c1308 : Certificate 15 105 := .leaf 51
private def c1309 : Certificate 15 105 := .bad {6,9,14}
private def c1310 : Certificate 15 105 := .bad {6,9,14}
private def c1311 : Certificate 15 105 := .split 14 c1308 c1309 c1310
private def c1312 : Certificate 15 105 := .bad {3,9,13}
private def c1313 : Certificate 15 105 := .bad {3,9,13}
private def c1314 : Certificate 15 105 := .split 13 c1311 c1312 c1313
private def c1315 : Certificate 15 105 := .bad {3,9,13}
private def c1316 : Certificate 15 105 := .bad {6,9,14}
private def c1317 : Certificate 15 105 := .leaf 66
private def c1318 : Certificate 15 105 := .bad {6,9,14}
private def c1319 : Certificate 15 105 := .split 14 c1316 c1317 c1318
private def c1320 : Certificate 15 105 := .bad {3,9,13}
private def c1321 : Certificate 15 105 := .split 13 c1315 c1319 c1320
private def c1322 : Certificate 15 105 := .bad {3,9,13}
private def c1323 : Certificate 15 105 := .bad {3,9,13}
private def c1324 : Certificate 15 105 := .bad {6,9,14}
private def c1325 : Certificate 15 105 := .bad {6,9,14}
private def c1326 : Certificate 15 105 := .leaf 27
private def c1327 : Certificate 15 105 := .split 14 c1324 c1325 c1326
private def c1328 : Certificate 15 105 := .split 13 c1322 c1323 c1327
private def c1329 : Certificate 15 105 := .split 9 c1314 c1321 c1328
private def c1330 : Certificate 15 105 := .bad {1,5,8}
private def c1331 : Certificate 15 105 := .bad {1,5,8}
private def c1332 : Certificate 15 105 := .split 8 c1329 c1330 c1331
private def c1333 : Certificate 15 105 := .bad {0,4,7}
private def c1334 : Certificate 15 105 := .bad {0,4,7}
private def c1335 : Certificate 15 105 := .split 7 c1332 c1333 c1334
private def c1336 : Certificate 15 105 := .bad {3,4,5}
private def c1337 : Certificate 15 105 := .bad {3,4,5}
private def c1338 : Certificate 15 105 := .split 5 c1335 c1336 c1337
private def c1339 : Certificate 15 105 := .bad {3,4,5}
private def c1340 : Certificate 15 105 := .bad {0,4,7}
private def c1341 : Certificate 15 105 := .bad {1,5,8}
private def c1342 : Certificate 15 105 := .bad {3,4,9}
private def c1343 : Certificate 15 105 := .bad {3,4,9}
private def c1344 : Certificate 15 105 := .bad {3,4,13}
private def c1345 : Certificate 15 105 := .bad {3,4,13}
private def c1346 : Certificate 15 105 := .bad {6,7,14}
private def c1347 : Certificate 15 105 := .bad {6,7,14}
private def c1348 : Certificate 15 105 := .leaf 42
private def c1349 : Certificate 15 105 := .split 14 c1346 c1347 c1348
private def c1350 : Certificate 15 105 := .split 13 c1344 c1345 c1349
private def c1351 : Certificate 15 105 := .split 9 c1342 c1343 c1350
private def c1352 : Certificate 15 105 := .bad {1,5,8}
private def c1353 : Certificate 15 105 := .split 8 c1341 c1351 c1352
private def c1354 : Certificate 15 105 := .bad {0,4,7}
private def c1355 : Certificate 15 105 := .split 7 c1340 c1353 c1354
private def c1356 : Certificate 15 105 := .bad {3,4,5}
private def c1357 : Certificate 15 105 := .split 5 c1339 c1355 c1356
private def c1358 : Certificate 15 105 := .bad {3,4,5}
private def c1359 : Certificate 15 105 := .bad {3,4,5}
private def c1360 : Certificate 15 105 := .bad {0,4,7}
private def c1361 : Certificate 15 105 := .bad {0,4,7}
private def c1362 : Certificate 15 105 := .bad {1,5,8}
private def c1363 : Certificate 15 105 := .bad {1,5,8}
private def c1364 : Certificate 15 105 := .bad {3,4,9}
private def c1365 : Certificate 15 105 := .bad {3,4,9}
private def c1366 : Certificate 15 105 := .bad {3,4,13}
private def c1367 : Certificate 15 105 := .bad {3,4,13}
private def c1368 : Certificate 15 105 := .bad {6,7,14}
private def c1369 : Certificate 15 105 := .bad {6,7,14}
private def c1370 : Certificate 15 105 := .leaf 3
private def c1371 : Certificate 15 105 := .split 14 c1368 c1369 c1370
private def c1372 : Certificate 15 105 := .split 13 c1366 c1367 c1371
private def c1373 : Certificate 15 105 := .split 9 c1364 c1365 c1372
private def c1374 : Certificate 15 105 := .split 8 c1362 c1363 c1373
private def c1375 : Certificate 15 105 := .split 7 c1360 c1361 c1374
private def c1376 : Certificate 15 105 := .split 5 c1358 c1359 c1375
private def c1377 : Certificate 15 105 := .split 4 c1338 c1357 c1376
private def c1378 : Certificate 15 105 := .bad {0,3,6}
private def c1379 : Certificate 15 105 := .bad {0,3,6}
private def c1380 : Certificate 15 105 := .split 6 c1377 c1378 c1379
private def c1381 : Certificate 15 105 := .bad {0,3,6}
private def c1382 : Certificate 15 105 := .bad {3,4,5}
private def c1383 : Certificate 15 105 := .bad {3,4,5}
private def c1384 : Certificate 15 105 := .bad {1,5,8}
private def c1385 : Certificate 15 105 := .bad {1,5,8}
private def c1386 : Certificate 15 105 := .bad {3,4,9}
private def c1387 : Certificate 15 105 := .bad {3,4,13}
private def c1388 : Certificate 15 105 := .bad {6,7,14}
private def c1389 : Certificate 15 105 := .leaf 61
private def c1390 : Certificate 15 105 := .bad {6,7,14}
private def c1391 : Certificate 15 105 := .split 14 c1388 c1389 c1390
private def c1392 : Certificate 15 105 := .bad {3,4,13}
private def c1393 : Certificate 15 105 := .split 13 c1387 c1391 c1392
private def c1394 : Certificate 15 105 := .bad {3,4,9}
private def c1395 : Certificate 15 105 := .split 9 c1386 c1393 c1394
private def c1396 : Certificate 15 105 := .split 8 c1384 c1385 c1395
private def c1397 : Certificate 15 105 := .bad {0,4,7}
private def c1398 : Certificate 15 105 := .bad {0,4,7}
private def c1399 : Certificate 15 105 := .split 7 c1396 c1397 c1398
private def c1400 : Certificate 15 105 := .split 5 c1382 c1383 c1399
private def c1401 : Certificate 15 105 := .bad {0,4,7}
private def c1402 : Certificate 15 105 := .leaf 50
private def c1403 : Certificate 15 105 := .bad {6,8,14}
private def c1404 : Certificate 15 105 := .bad {6,8,14}
private def c1405 : Certificate 15 105 := .split 14 c1402 c1403 c1404
private def c1406 : Certificate 15 105 := .bad {3,5,13}
private def c1407 : Certificate 15 105 := .bad {3,5,13}
private def c1408 : Certificate 15 105 := .split 13 c1405 c1406 c1407
private def c1409 : Certificate 15 105 := .bad {1,5,8}
private def c1410 : Certificate 15 105 := .bad {1,5,8}
private def c1411 : Certificate 15 105 := .split 8 c1408 c1409 c1410
private def c1412 : Certificate 15 105 := .bad {1,5,8}
private def c1413 : Certificate 15 105 := .bad {3,5,13}
private def c1414 : Certificate 15 105 := .bad {3,5,13}
private def c1415 : Certificate 15 105 := .bad {6,8,14}
private def c1416 : Certificate 15 105 := .bad {6,8,14}
private def c1417 : Certificate 15 105 := .leaf 43
private def c1418 : Certificate 15 105 := .split 14 c1415 c1416 c1417
private def c1419 : Certificate 15 105 := .split 13 c1413 c1414 c1418
private def c1420 : Certificate 15 105 := .bad {1,5,8}
private def c1421 : Certificate 15 105 := .split 8 c1412 c1419 c1420
private def c1422 : Certificate 15 105 := .bad {1,5,8}
private def c1423 : Certificate 15 105 := .bad {1,5,8}
private def c1424 : Certificate 15 105 := .bad {3,5,13}
private def c1425 : Certificate 15 105 := .bad {6,8,14}
private def c1426 : Certificate 15 105 := .leaf 22
private def c1427 : Certificate 15 105 := .bad {6,8,14}
private def c1428 : Certificate 15 105 := .split 14 c1425 c1426 c1427
private def c1429 : Certificate 15 105 := .bad {3,5,13}
private def c1430 : Certificate 15 105 := .split 13 c1424 c1428 c1429
private def c1431 : Certificate 15 105 := .split 8 c1422 c1423 c1430
private def c1432 : Certificate 15 105 := .split 5 c1411 c1421 c1431
private def c1433 : Certificate 15 105 := .bad {3,4,9}
private def c1434 : Certificate 15 105 := .bad {3,4,9}
private def c1435 : Certificate 15 105 := .split 9 c1432 c1433 c1434
private def c1436 : Certificate 15 105 := .bad {0,4,7}
private def c1437 : Certificate 15 105 := .split 7 c1401 c1435 c1436
private def c1438 : Certificate 15 105 := .bad {3,4,5}
private def c1439 : Certificate 15 105 := .bad {3,4,5}
private def c1440 : Certificate 15 105 := .bad {0,4,7}
private def c1441 : Certificate 15 105 := .bad {0,4,7}
private def c1442 : Certificate 15 105 := .bad {1,5,8}
private def c1443 : Certificate 15 105 := .bad {1,5,8}
private def c1444 : Certificate 15 105 := .bad {3,4,9}
private def c1445 : Certificate 15 105 := .bad {3,4,9}
private def c1446 : Certificate 15 105 := .bad {3,4,13}
private def c1447 : Certificate 15 105 := .bad {6,7,14}
private def c1448 : Certificate 15 105 := .leaf 10
private def c1449 : Certificate 15 105 := .bad {6,7,14}
private def c1450 : Certificate 15 105 := .split 14 c1447 c1448 c1449
private def c1451 : Certificate 15 105 := .bad {3,4,13}
private def c1452 : Certificate 15 105 := .split 13 c1446 c1450 c1451
private def c1453 : Certificate 15 105 := .split 9 c1444 c1445 c1452
private def c1454 : Certificate 15 105 := .split 8 c1442 c1443 c1453
private def c1455 : Certificate 15 105 := .split 7 c1440 c1441 c1454
private def c1456 : Certificate 15 105 := .split 5 c1438 c1439 c1455
private def c1457 : Certificate 15 105 := .split 4 c1400 c1437 c1456
private def c1458 : Certificate 15 105 := .bad {0,3,6}
private def c1459 : Certificate 15 105 := .split 6 c1381 c1457 c1458
private def c1460 : Certificate 15 105 := .bad {0,3,6}
private def c1461 : Certificate 15 105 := .bad {0,3,6}
private def c1462 : Certificate 15 105 := .bad {3,4,5}
private def c1463 : Certificate 15 105 := .bad {1,5,8}
private def c1464 : Certificate 15 105 := .bad {3,4,9}
private def c1465 : Certificate 15 105 := .bad {3,4,13}
private def c1466 : Certificate 15 105 := .bad {6,7,14}
private def c1467 : Certificate 15 105 := .leaf 65
private def c1468 : Certificate 15 105 := .bad {6,7,14}
private def c1469 : Certificate 15 105 := .split 14 c1466 c1467 c1468
private def c1470 : Certificate 15 105 := .bad {3,4,13}
private def c1471 : Certificate 15 105 := .split 13 c1465 c1469 c1470
private def c1472 : Certificate 15 105 := .bad {3,4,9}
private def c1473 : Certificate 15 105 := .split 9 c1464 c1471 c1472
private def c1474 : Certificate 15 105 := .bad {1,5,8}
private def c1475 : Certificate 15 105 := .split 8 c1463 c1473 c1474
private def c1476 : Certificate 15 105 := .bad {0,4,7}
private def c1477 : Certificate 15 105 := .bad {0,4,7}
private def c1478 : Certificate 15 105 := .split 7 c1475 c1476 c1477
private def c1479 : Certificate 15 105 := .bad {3,4,5}
private def c1480 : Certificate 15 105 := .split 5 c1462 c1478 c1479
private def c1481 : Certificate 15 105 := .bad {3,4,5}
private def c1482 : Certificate 15 105 := .bad {0,4,7}
private def c1483 : Certificate 15 105 := .bad {1,5,8}
private def c1484 : Certificate 15 105 := .bad {3,4,9}
private def c1485 : Certificate 15 105 := .bad {3,4,13}
private def c1486 : Certificate 15 105 := .bad {3,4,13}
private def c1487 : Certificate 15 105 := .bad {6,7,14}
private def c1488 : Certificate 15 105 := .bad {6,7,14}
private def c1489 : Certificate 15 105 := .leaf 44
private def c1490 : Certificate 15 105 := .split 14 c1487 c1488 c1489
private def c1491 : Certificate 15 105 := .split 13 c1485 c1486 c1490
private def c1492 : Certificate 15 105 := .bad {3,4,9}
private def c1493 : Certificate 15 105 := .split 9 c1484 c1491 c1492
private def c1494 : Certificate 15 105 := .bad {1,5,8}
private def c1495 : Certificate 15 105 := .split 8 c1483 c1493 c1494
private def c1496 : Certificate 15 105 := .bad {0,4,7}
private def c1497 : Certificate 15 105 := .split 7 c1482 c1495 c1496
private def c1498 : Certificate 15 105 := .bad {3,4,5}
private def c1499 : Certificate 15 105 := .split 5 c1481 c1497 c1498
private def c1500 : Certificate 15 105 := .bad {0,4,7}
private def c1501 : Certificate 15 105 := .bad {0,4,7}
private def c1502 : Certificate 15 105 := .leaf 46
private def c1503 : Certificate 15 105 := .bad {3,5,9}
private def c1504 : Certificate 15 105 := .bad {3,5,9}
private def c1505 : Certificate 15 105 := .split 9 c1502 c1503 c1504
private def c1506 : Certificate 15 105 := .bad {1,5,8}
private def c1507 : Certificate 15 105 := .bad {1,5,8}
private def c1508 : Certificate 15 105 := .split 8 c1505 c1506 c1507
private def c1509 : Certificate 15 105 := .bad {1,5,8}
private def c1510 : Certificate 15 105 := .bad {3,5,9}
private def c1511 : Certificate 15 105 := .leaf 25
private def c1512 : Certificate 15 105 := .bad {3,5,9}
private def c1513 : Certificate 15 105 := .split 9 c1510 c1511 c1512
private def c1514 : Certificate 15 105 := .bad {1,5,8}
private def c1515 : Certificate 15 105 := .split 8 c1509 c1513 c1514
private def c1516 : Certificate 15 105 := .bad {1,5,8}
private def c1517 : Certificate 15 105 := .bad {1,5,8}
private def c1518 : Certificate 15 105 := .bad {3,5,9}
private def c1519 : Certificate 15 105 := .bad {3,5,9}
private def c1520 : Certificate 15 105 := .leaf 7
private def c1521 : Certificate 15 105 := .split 9 c1518 c1519 c1520
private def c1522 : Certificate 15 105 := .split 8 c1516 c1517 c1521
private def c1523 : Certificate 15 105 := .split 5 c1508 c1515 c1522
private def c1524 : Certificate 15 105 := .bad {6,7,14}
private def c1525 : Certificate 15 105 := .bad {6,7,14}
private def c1526 : Certificate 15 105 := .split 14 c1523 c1524 c1525
private def c1527 : Certificate 15 105 := .bad {3,4,13}
private def c1528 : Certificate 15 105 := .bad {3,4,13}
private def c1529 : Certificate 15 105 := .split 13 c1526 c1527 c1528
private def c1530 : Certificate 15 105 := .split 7 c1500 c1501 c1529
private def c1531 : Certificate 15 105 := .split 4 c1480 c1499 c1530
private def c1532 : Certificate 15 105 := .split 6 c1460 c1461 c1531
private def c1533 : Certificate 15 105 := .split 3 c1380 c1459 c1532
private def c1534 : Certificate 15 105 := .bad {1,2,12}
private def c1535 : Certificate 15 105 := .bad {1,2,12}
private def c1536 : Certificate 15 105 := .split 12 c1533 c1534 c1535
private def c1537 : Certificate 15 105 := .split 2 c1264 c1307 c1536
private def c1538 : Certificate 15 105 := .bad {0,1,10}
private def c1539 : Certificate 15 105 := .bad {0,1,10}
private def c1540 : Certificate 15 105 := .split 10 c1537 c1538 c1539
private def c1541 : Certificate 15 105 := .split 1 c1112 c1221 c1540
private def c1542 : Certificate 15 105 := .split 0 c501 c1003 c1541

def SixHole11Certificate : Certificate 15 105 := c1542

private def p1542 : Fin 15 → Option (Fin 3) := fun _ => none
private def p501 : Fin 15 → Option (Fin 3) := Function.update p1542 0 (some 0)
private def p294 : Fin 15 → Option (Fin 3) := Function.update p501 1 (some 0)
private def p291 : Fin 15 → Option (Fin 3) := Function.update p294 3 (some 0)
private def p204 : Fin 15 → Option (Fin 3) := Function.update p291 2 (some 0)
private def p201 : Fin 15 → Option (Fin 3) := Function.update p204 4 (some 0)
private def p198 : Fin 15 → Option (Fin 3) := Function.update p201 5 (some 0)
private def p63 : Fin 15 → Option (Fin 3) := Function.update p198 6 (some 0)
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

private def p127 : Fin 15 → Option (Fin 3) := Function.update p198 6 (some 1)
private def p64 : Fin 15 → Option (Fin 3) := Function.update p127 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked64 : checkCertificateUsing sixRows domain allow p64 c64 = true := by
  decide +kernel

private def p125 : Fin 15 → Option (Fin 3) := Function.update p127 10 (some 1)
private def p80 : Fin 15 → Option (Fin 3) := Function.update p125 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked80 : checkCertificateUsing sixRows domain allow p80 c80 = true := by
  decide +kernel

private def p108 : Fin 15 → Option (Fin 3) := Function.update p125 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked108 : checkCertificateUsing sixRows domain allow p108 c108 = true := by
  decide +kernel

private def p124 : Fin 15 → Option (Fin 3) := Function.update p125 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked124 : checkCertificateUsing sixRows domain allow p124 c124 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked125 : checkCertificateUsing sixRows domain allow p125 c125 = true := by
  change (checkCertificateUsing sixRows domain allow p80 c80 && checkCertificateUsing sixRows domain allow p108 c108 && checkCertificateUsing sixRows domain allow p124 c124) = true
  simp only [checked80, checked108, checked124] <;> rfl

private def p126 : Fin 15 → Option (Fin 3) := Function.update p127 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked126 : checkCertificateUsing sixRows domain allow p126 c126 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked127 : checkCertificateUsing sixRows domain allow p127 c127 = true := by
  change (checkCertificateUsing sixRows domain allow p64 c64 && checkCertificateUsing sixRows domain allow p125 c125 && checkCertificateUsing sixRows domain allow p126 c126) = true
  simp only [checked64, checked125, checked126] <;> rfl

private def p197 : Fin 15 → Option (Fin 3) := Function.update p198 6 (some 2)
private def p128 : Fin 15 → Option (Fin 3) := Function.update p197 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked128 : checkCertificateUsing sixRows domain allow p128 c128 = true := by
  decide +kernel

private def p129 : Fin 15 → Option (Fin 3) := Function.update p197 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked129 : checkCertificateUsing sixRows domain allow p129 c129 = true := by
  decide +kernel

private def p196 : Fin 15 → Option (Fin 3) := Function.update p197 10 (some 2)
private def p145 : Fin 15 → Option (Fin 3) := Function.update p196 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked145 : checkCertificateUsing sixRows domain allow p145 c145 = true := by
  decide +kernel

private def p161 : Fin 15 → Option (Fin 3) := Function.update p196 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked161 : checkCertificateUsing sixRows domain allow p161 c161 = true := by
  decide +kernel

private def p195 : Fin 15 → Option (Fin 3) := Function.update p196 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked195 : checkCertificateUsing sixRows domain allow p195 c195 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked196 : checkCertificateUsing sixRows domain allow p196 c196 = true := by
  change (checkCertificateUsing sixRows domain allow p145 c145 && checkCertificateUsing sixRows domain allow p161 c161 && checkCertificateUsing sixRows domain allow p195 c195) = true
  simp only [checked145, checked161, checked195] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked197 : checkCertificateUsing sixRows domain allow p197 c197 = true := by
  change (checkCertificateUsing sixRows domain allow p128 c128 && checkCertificateUsing sixRows domain allow p129 c129 && checkCertificateUsing sixRows domain allow p196 c196) = true
  simp only [checked128, checked129, checked196] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked198 : checkCertificateUsing sixRows domain allow p198 c198 = true := by
  change (checkCertificateUsing sixRows domain allow p63 c63 && checkCertificateUsing sixRows domain allow p127 c127 && checkCertificateUsing sixRows domain allow p197 c197) = true
  simp only [checked63, checked127, checked197] <;> rfl

private def p199 : Fin 15 → Option (Fin 3) := Function.update p201 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked199 : checkCertificateUsing sixRows domain allow p199 c199 = true := by
  decide +kernel

private def p200 : Fin 15 → Option (Fin 3) := Function.update p201 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked200 : checkCertificateUsing sixRows domain allow p200 c200 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked201 : checkCertificateUsing sixRows domain allow p201 c201 = true := by
  change (checkCertificateUsing sixRows domain allow p198 c198 && checkCertificateUsing sixRows domain allow p199 c199 && checkCertificateUsing sixRows domain allow p200 c200) = true
  simp only [checked198, checked199, checked200] <;> rfl

private def p202 : Fin 15 → Option (Fin 3) := Function.update p204 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked202 : checkCertificateUsing sixRows domain allow p202 c202 = true := by
  decide +kernel

private def p203 : Fin 15 → Option (Fin 3) := Function.update p204 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked203 : checkCertificateUsing sixRows domain allow p203 c203 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked204 : checkCertificateUsing sixRows domain allow p204 c204 = true := by
  change (checkCertificateUsing sixRows domain allow p201 c201 && checkCertificateUsing sixRows domain allow p202 c202 && checkCertificateUsing sixRows domain allow p203 c203) = true
  simp only [checked201, checked202, checked203] <;> rfl

private def p247 : Fin 15 → Option (Fin 3) := Function.update p291 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked247 : checkCertificateUsing sixRows domain allow p247 c247 = true := by
  decide +kernel

private def p290 : Fin 15 → Option (Fin 3) := Function.update p291 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked290 : checkCertificateUsing sixRows domain allow p290 c290 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked291 : checkCertificateUsing sixRows domain allow p291 c291 = true := by
  change (checkCertificateUsing sixRows domain allow p204 c204 && checkCertificateUsing sixRows domain allow p247 c247 && checkCertificateUsing sixRows domain allow p290 c290) = true
  simp only [checked204, checked247, checked290] <;> rfl

private def p292 : Fin 15 → Option (Fin 3) := Function.update p294 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked292 : checkCertificateUsing sixRows domain allow p292 c292 = true := by
  decide +kernel

private def p293 : Fin 15 → Option (Fin 3) := Function.update p294 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked293 : checkCertificateUsing sixRows domain allow p293 c293 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked294 : checkCertificateUsing sixRows domain allow p294 c294 = true := by
  change (checkCertificateUsing sixRows domain allow p291 c291 && checkCertificateUsing sixRows domain allow p292 c292 && checkCertificateUsing sixRows domain allow p293 c293) = true
  simp only [checked291, checked292, checked293] <;> rfl

private def p397 : Fin 15 → Option (Fin 3) := Function.update p501 1 (some 1)
private def p295 : Fin 15 → Option (Fin 3) := Function.update p397 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked295 : checkCertificateUsing sixRows domain allow p295 c295 = true := by
  decide +kernel

private def p395 : Fin 15 → Option (Fin 3) := Function.update p397 3 (some 1)
private def p296 : Fin 15 → Option (Fin 3) := Function.update p395 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked296 : checkCertificateUsing sixRows domain allow p296 c296 = true := by
  decide +kernel

private def p297 : Fin 15 → Option (Fin 3) := Function.update p395 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked297 : checkCertificateUsing sixRows domain allow p297 c297 = true := by
  decide +kernel

private def p394 : Fin 15 → Option (Fin 3) := Function.update p395 6 (some 2)
private def p298 : Fin 15 → Option (Fin 3) := Function.update p394 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked298 : checkCertificateUsing sixRows domain allow p298 c298 = true := by
  decide +kernel

private def p299 : Fin 15 → Option (Fin 3) := Function.update p394 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked299 : checkCertificateUsing sixRows domain allow p299 c299 = true := by
  decide +kernel

private def p393 : Fin 15 → Option (Fin 3) := Function.update p394 10 (some 2)
private def p330 : Fin 15 → Option (Fin 3) := Function.update p393 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked330 : checkCertificateUsing sixRows domain allow p330 c330 = true := by
  decide +kernel

private def p367 : Fin 15 → Option (Fin 3) := Function.update p393 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked367 : checkCertificateUsing sixRows domain allow p367 c367 = true := by
  decide +kernel

private def p392 : Fin 15 → Option (Fin 3) := Function.update p393 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked392 : checkCertificateUsing sixRows domain allow p392 c392 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked393 : checkCertificateUsing sixRows domain allow p393 c393 = true := by
  change (checkCertificateUsing sixRows domain allow p330 c330 && checkCertificateUsing sixRows domain allow p367 c367 && checkCertificateUsing sixRows domain allow p392 c392) = true
  simp only [checked330, checked367, checked392] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked394 : checkCertificateUsing sixRows domain allow p394 c394 = true := by
  change (checkCertificateUsing sixRows domain allow p298 c298 && checkCertificateUsing sixRows domain allow p299 c299 && checkCertificateUsing sixRows domain allow p393 c393) = true
  simp only [checked298, checked299, checked393] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked395 : checkCertificateUsing sixRows domain allow p395 c395 = true := by
  change (checkCertificateUsing sixRows domain allow p296 c296 && checkCertificateUsing sixRows domain allow p297 c297 && checkCertificateUsing sixRows domain allow p394 c394) = true
  simp only [checked296, checked297, checked394] <;> rfl

private def p396 : Fin 15 → Option (Fin 3) := Function.update p397 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked396 : checkCertificateUsing sixRows domain allow p396 c396 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked397 : checkCertificateUsing sixRows domain allow p397 c397 = true := by
  change (checkCertificateUsing sixRows domain allow p295 c295 && checkCertificateUsing sixRows domain allow p395 c395 && checkCertificateUsing sixRows domain allow p396 c396) = true
  simp only [checked295, checked395, checked396] <;> rfl

private def p500 : Fin 15 → Option (Fin 3) := Function.update p501 1 (some 2)
private def p398 : Fin 15 → Option (Fin 3) := Function.update p500 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked398 : checkCertificateUsing sixRows domain allow p398 c398 = true := by
  decide +kernel

private def p399 : Fin 15 → Option (Fin 3) := Function.update p500 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked399 : checkCertificateUsing sixRows domain allow p399 c399 = true := by
  decide +kernel

private def p499 : Fin 15 → Option (Fin 3) := Function.update p500 3 (some 2)
private def p400 : Fin 15 → Option (Fin 3) := Function.update p499 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked400 : checkCertificateUsing sixRows domain allow p400 c400 = true := by
  decide +kernel

private def p401 : Fin 15 → Option (Fin 3) := Function.update p499 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked401 : checkCertificateUsing sixRows domain allow p401 c401 = true := by
  decide +kernel

private def p498 : Fin 15 → Option (Fin 3) := Function.update p499 6 (some 2)
private def p402 : Fin 15 → Option (Fin 3) := Function.update p498 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked402 : checkCertificateUsing sixRows domain allow p402 c402 = true := by
  decide +kernel

private def p403 : Fin 15 → Option (Fin 3) := Function.update p498 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked403 : checkCertificateUsing sixRows domain allow p403 c403 = true := by
  decide +kernel

private def p497 : Fin 15 → Option (Fin 3) := Function.update p498 10 (some 2)
private def p434 : Fin 15 → Option (Fin 3) := Function.update p497 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked434 : checkCertificateUsing sixRows domain allow p434 c434 = true := by
  decide +kernel

private def p459 : Fin 15 → Option (Fin 3) := Function.update p497 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked459 : checkCertificateUsing sixRows domain allow p459 c459 = true := by
  decide +kernel

private def p496 : Fin 15 → Option (Fin 3) := Function.update p497 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked496 : checkCertificateUsing sixRows domain allow p496 c496 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked497 : checkCertificateUsing sixRows domain allow p497 c497 = true := by
  change (checkCertificateUsing sixRows domain allow p434 c434 && checkCertificateUsing sixRows domain allow p459 c459 && checkCertificateUsing sixRows domain allow p496 c496) = true
  simp only [checked434, checked459, checked496] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked498 : checkCertificateUsing sixRows domain allow p498 c498 = true := by
  change (checkCertificateUsing sixRows domain allow p402 c402 && checkCertificateUsing sixRows domain allow p403 c403 && checkCertificateUsing sixRows domain allow p497 c497) = true
  simp only [checked402, checked403, checked497] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked499 : checkCertificateUsing sixRows domain allow p499 c499 = true := by
  change (checkCertificateUsing sixRows domain allow p400 c400 && checkCertificateUsing sixRows domain allow p401 c401 && checkCertificateUsing sixRows domain allow p498 c498) = true
  simp only [checked400, checked401, checked498] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked500 : checkCertificateUsing sixRows domain allow p500 c500 = true := by
  change (checkCertificateUsing sixRows domain allow p398 c398 && checkCertificateUsing sixRows domain allow p399 c399 && checkCertificateUsing sixRows domain allow p499 c499) = true
  simp only [checked398, checked399, checked499] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked501 : checkCertificateUsing sixRows domain allow p501 c501 = true := by
  change (checkCertificateUsing sixRows domain allow p294 c294 && checkCertificateUsing sixRows domain allow p397 c397 && checkCertificateUsing sixRows domain allow p500 c500) = true
  simp only [checked294, checked397, checked500] <;> rfl

private def p1003 : Fin 15 → Option (Fin 3) := Function.update p1542 0 (some 1)
private def p604 : Fin 15 → Option (Fin 3) := Function.update p1003 1 (some 0)
private def p502 : Fin 15 → Option (Fin 3) := Function.update p604 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked502 : checkCertificateUsing sixRows domain allow p502 c502 = true := by
  decide +kernel

private def p503 : Fin 15 → Option (Fin 3) := Function.update p604 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked503 : checkCertificateUsing sixRows domain allow p503 c503 = true := by
  decide +kernel

private def p603 : Fin 15 → Option (Fin 3) := Function.update p604 3 (some 2)
private def p504 : Fin 15 → Option (Fin 3) := Function.update p603 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked504 : checkCertificateUsing sixRows domain allow p504 c504 = true := by
  decide +kernel

private def p601 : Fin 15 → Option (Fin 3) := Function.update p603 6 (some 1)
private def p505 : Fin 15 → Option (Fin 3) := Function.update p601 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked505 : checkCertificateUsing sixRows domain allow p505 c505 = true := by
  decide +kernel

private def p599 : Fin 15 → Option (Fin 3) := Function.update p601 10 (some 1)
private def p542 : Fin 15 → Option (Fin 3) := Function.update p599 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked542 : checkCertificateUsing sixRows domain allow p542 c542 = true := by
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
  change (checkCertificateUsing sixRows domain allow p542 c542 && checkCertificateUsing sixRows domain allow p573 c573 && checkCertificateUsing sixRows domain allow p598 c598) = true
  simp only [checked542, checked573, checked598] <;> rfl

private def p600 : Fin 15 → Option (Fin 3) := Function.update p601 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked600 : checkCertificateUsing sixRows domain allow p600 c600 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked601 : checkCertificateUsing sixRows domain allow p601 c601 = true := by
  change (checkCertificateUsing sixRows domain allow p505 c505 && checkCertificateUsing sixRows domain allow p599 c599 && checkCertificateUsing sixRows domain allow p600 c600) = true
  simp only [checked505, checked599, checked600] <;> rfl

private def p602 : Fin 15 → Option (Fin 3) := Function.update p603 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked602 : checkCertificateUsing sixRows domain allow p602 c602 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked603 : checkCertificateUsing sixRows domain allow p603 c603 = true := by
  change (checkCertificateUsing sixRows domain allow p504 c504 && checkCertificateUsing sixRows domain allow p601 c601 && checkCertificateUsing sixRows domain allow p602 c602) = true
  simp only [checked504, checked601, checked602] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked604 : checkCertificateUsing sixRows domain allow p604 c604 = true := by
  change (checkCertificateUsing sixRows domain allow p502 c502 && checkCertificateUsing sixRows domain allow p503 c503 && checkCertificateUsing sixRows domain allow p603 c603) = true
  simp only [checked502, checked503, checked603] <;> rfl

private def p899 : Fin 15 → Option (Fin 3) := Function.update p1003 1 (some 1)
private def p896 : Fin 15 → Option (Fin 3) := Function.update p899 6 (some 0)
private def p647 : Fin 15 → Option (Fin 3) := Function.update p896 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked647 : checkCertificateUsing sixRows domain allow p647 c647 = true := by
  decide +kernel

private def p852 : Fin 15 → Option (Fin 3) := Function.update p896 2 (some 1)
private def p849 : Fin 15 → Option (Fin 3) := Function.update p852 7 (some 0)
private def p846 : Fin 15 → Option (Fin 3) := Function.update p849 8 (some 0)
private def p711 : Fin 15 → Option (Fin 3) := Function.update p846 3 (some 0)
private def p708 : Fin 15 → Option (Fin 3) := Function.update p711 10 (some 0)
private def p675 : Fin 15 → Option (Fin 3) := Function.update p708 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked675 : checkCertificateUsing sixRows domain allow p675 c675 = true := by
  decide +kernel

private def p691 : Fin 15 → Option (Fin 3) := Function.update p708 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked691 : checkCertificateUsing sixRows domain allow p691 c691 = true := by
  decide +kernel

private def p707 : Fin 15 → Option (Fin 3) := Function.update p708 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked707 : checkCertificateUsing sixRows domain allow p707 c707 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked708 : checkCertificateUsing sixRows domain allow p708 c708 = true := by
  change (checkCertificateUsing sixRows domain allow p675 c675 && checkCertificateUsing sixRows domain allow p691 c691 && checkCertificateUsing sixRows domain allow p707 c707) = true
  simp only [checked675, checked691, checked707] <;> rfl

private def p709 : Fin 15 → Option (Fin 3) := Function.update p711 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked709 : checkCertificateUsing sixRows domain allow p709 c709 = true := by
  decide +kernel

private def p710 : Fin 15 → Option (Fin 3) := Function.update p711 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked710 : checkCertificateUsing sixRows domain allow p710 c710 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked711 : checkCertificateUsing sixRows domain allow p711 c711 = true := by
  change (checkCertificateUsing sixRows domain allow p708 c708 && checkCertificateUsing sixRows domain allow p709 c709 && checkCertificateUsing sixRows domain allow p710 c710) = true
  simp only [checked708, checked709, checked710] <;> rfl

private def p775 : Fin 15 → Option (Fin 3) := Function.update p846 3 (some 1)
private def p712 : Fin 15 → Option (Fin 3) := Function.update p775 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked712 : checkCertificateUsing sixRows domain allow p712 c712 = true := by
  decide +kernel

private def p713 : Fin 15 → Option (Fin 3) := Function.update p775 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked713 : checkCertificateUsing sixRows domain allow p713 c713 = true := by
  decide +kernel

private def p774 : Fin 15 → Option (Fin 3) := Function.update p775 10 (some 2)
private def p729 : Fin 15 → Option (Fin 3) := Function.update p774 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked729 : checkCertificateUsing sixRows domain allow p729 c729 = true := by
  decide +kernel

private def p757 : Fin 15 → Option (Fin 3) := Function.update p774 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked757 : checkCertificateUsing sixRows domain allow p757 c757 = true := by
  decide +kernel

private def p773 : Fin 15 → Option (Fin 3) := Function.update p774 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked773 : checkCertificateUsing sixRows domain allow p773 c773 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked774 : checkCertificateUsing sixRows domain allow p774 c774 = true := by
  change (checkCertificateUsing sixRows domain allow p729 c729 && checkCertificateUsing sixRows domain allow p757 c757 && checkCertificateUsing sixRows domain allow p773 c773) = true
  simp only [checked729, checked757, checked773] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked775 : checkCertificateUsing sixRows domain allow p775 c775 = true := by
  change (checkCertificateUsing sixRows domain allow p712 c712 && checkCertificateUsing sixRows domain allow p713 c713 && checkCertificateUsing sixRows domain allow p774 c774) = true
  simp only [checked712, checked713, checked774] <;> rfl

private def p845 : Fin 15 → Option (Fin 3) := Function.update p846 3 (some 2)
private def p776 : Fin 15 → Option (Fin 3) := Function.update p845 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked776 : checkCertificateUsing sixRows domain allow p776 c776 = true := by
  decide +kernel

private def p843 : Fin 15 → Option (Fin 3) := Function.update p845 10 (some 1)
private def p792 : Fin 15 → Option (Fin 3) := Function.update p843 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked792 : checkCertificateUsing sixRows domain allow p792 c792 = true := by
  decide +kernel

private def p808 : Fin 15 → Option (Fin 3) := Function.update p843 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked808 : checkCertificateUsing sixRows domain allow p808 c808 = true := by
  decide +kernel

private def p842 : Fin 15 → Option (Fin 3) := Function.update p843 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked842 : checkCertificateUsing sixRows domain allow p842 c842 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked843 : checkCertificateUsing sixRows domain allow p843 c843 = true := by
  change (checkCertificateUsing sixRows domain allow p792 c792 && checkCertificateUsing sixRows domain allow p808 c808 && checkCertificateUsing sixRows domain allow p842 c842) = true
  simp only [checked792, checked808, checked842] <;> rfl

private def p844 : Fin 15 → Option (Fin 3) := Function.update p845 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked844 : checkCertificateUsing sixRows domain allow p844 c844 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked845 : checkCertificateUsing sixRows domain allow p845 c845 = true := by
  change (checkCertificateUsing sixRows domain allow p776 c776 && checkCertificateUsing sixRows domain allow p843 c843 && checkCertificateUsing sixRows domain allow p844 c844) = true
  simp only [checked776, checked843, checked844] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked846 : checkCertificateUsing sixRows domain allow p846 c846 = true := by
  change (checkCertificateUsing sixRows domain allow p711 c711 && checkCertificateUsing sixRows domain allow p775 c775 && checkCertificateUsing sixRows domain allow p845 c845) = true
  simp only [checked711, checked775, checked845] <;> rfl

private def p847 : Fin 15 → Option (Fin 3) := Function.update p849 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked847 : checkCertificateUsing sixRows domain allow p847 c847 = true := by
  decide +kernel

private def p848 : Fin 15 → Option (Fin 3) := Function.update p849 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked848 : checkCertificateUsing sixRows domain allow p848 c848 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked849 : checkCertificateUsing sixRows domain allow p849 c849 = true := by
  change (checkCertificateUsing sixRows domain allow p846 c846 && checkCertificateUsing sixRows domain allow p847 c847 && checkCertificateUsing sixRows domain allow p848 c848) = true
  simp only [checked846, checked847, checked848] <;> rfl

private def p850 : Fin 15 → Option (Fin 3) := Function.update p852 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked850 : checkCertificateUsing sixRows domain allow p850 c850 = true := by
  decide +kernel

private def p851 : Fin 15 → Option (Fin 3) := Function.update p852 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked851 : checkCertificateUsing sixRows domain allow p851 c851 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked852 : checkCertificateUsing sixRows domain allow p852 c852 = true := by
  change (checkCertificateUsing sixRows domain allow p849 c849 && checkCertificateUsing sixRows domain allow p850 c850 && checkCertificateUsing sixRows domain allow p851 c851) = true
  simp only [checked849, checked850, checked851] <;> rfl

private def p895 : Fin 15 → Option (Fin 3) := Function.update p896 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked895 : checkCertificateUsing sixRows domain allow p895 c895 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked896 : checkCertificateUsing sixRows domain allow p896 c896 = true := by
  change (checkCertificateUsing sixRows domain allow p647 c647 && checkCertificateUsing sixRows domain allow p852 c852 && checkCertificateUsing sixRows domain allow p895 c895) = true
  simp only [checked647, checked852, checked895] <;> rfl

private def p897 : Fin 15 → Option (Fin 3) := Function.update p899 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked897 : checkCertificateUsing sixRows domain allow p897 c897 = true := by
  decide +kernel

private def p898 : Fin 15 → Option (Fin 3) := Function.update p899 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked898 : checkCertificateUsing sixRows domain allow p898 c898 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked899 : checkCertificateUsing sixRows domain allow p899 c899 = true := by
  change (checkCertificateUsing sixRows domain allow p896 c896 && checkCertificateUsing sixRows domain allow p897 c897 && checkCertificateUsing sixRows domain allow p898 c898) = true
  simp only [checked896, checked897, checked898] <;> rfl

private def p1002 : Fin 15 → Option (Fin 3) := Function.update p1003 1 (some 2)
private def p900 : Fin 15 → Option (Fin 3) := Function.update p1002 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked900 : checkCertificateUsing sixRows domain allow p900 c900 = true := by
  decide +kernel

private def p901 : Fin 15 → Option (Fin 3) := Function.update p1002 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked901 : checkCertificateUsing sixRows domain allow p901 c901 = true := by
  decide +kernel

private def p1001 : Fin 15 → Option (Fin 3) := Function.update p1002 3 (some 2)
private def p902 : Fin 15 → Option (Fin 3) := Function.update p1001 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked902 : checkCertificateUsing sixRows domain allow p902 c902 = true := by
  decide +kernel

private def p903 : Fin 15 → Option (Fin 3) := Function.update p1001 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked903 : checkCertificateUsing sixRows domain allow p903 c903 = true := by
  decide +kernel

private def p1000 : Fin 15 → Option (Fin 3) := Function.update p1001 6 (some 2)
private def p904 : Fin 15 → Option (Fin 3) := Function.update p1000 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked904 : checkCertificateUsing sixRows domain allow p904 c904 = true := by
  decide +kernel

private def p998 : Fin 15 → Option (Fin 3) := Function.update p1000 10 (some 1)
private def p929 : Fin 15 → Option (Fin 3) := Function.update p998 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked929 : checkCertificateUsing sixRows domain allow p929 c929 = true := by
  decide +kernel

private def p960 : Fin 15 → Option (Fin 3) := Function.update p998 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked960 : checkCertificateUsing sixRows domain allow p960 c960 = true := by
  decide +kernel

private def p997 : Fin 15 → Option (Fin 3) := Function.update p998 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked997 : checkCertificateUsing sixRows domain allow p997 c997 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked998 : checkCertificateUsing sixRows domain allow p998 c998 = true := by
  change (checkCertificateUsing sixRows domain allow p929 c929 && checkCertificateUsing sixRows domain allow p960 c960 && checkCertificateUsing sixRows domain allow p997 c997) = true
  simp only [checked929, checked960, checked997] <;> rfl

private def p999 : Fin 15 → Option (Fin 3) := Function.update p1000 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked999 : checkCertificateUsing sixRows domain allow p999 c999 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1000 : checkCertificateUsing sixRows domain allow p1000 c1000 = true := by
  change (checkCertificateUsing sixRows domain allow p904 c904 && checkCertificateUsing sixRows domain allow p998 c998 && checkCertificateUsing sixRows domain allow p999 c999) = true
  simp only [checked904, checked998, checked999] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1001 : checkCertificateUsing sixRows domain allow p1001 c1001 = true := by
  change (checkCertificateUsing sixRows domain allow p902 c902 && checkCertificateUsing sixRows domain allow p903 c903 && checkCertificateUsing sixRows domain allow p1000 c1000) = true
  simp only [checked902, checked903, checked1000] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1002 : checkCertificateUsing sixRows domain allow p1002 c1002 = true := by
  change (checkCertificateUsing sixRows domain allow p900 c900 && checkCertificateUsing sixRows domain allow p901 c901 && checkCertificateUsing sixRows domain allow p1001 c1001) = true
  simp only [checked900, checked901, checked1001] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1003 : checkCertificateUsing sixRows domain allow p1003 c1003 = true := by
  change (checkCertificateUsing sixRows domain allow p604 c604 && checkCertificateUsing sixRows domain allow p899 c899 && checkCertificateUsing sixRows domain allow p1002 c1002) = true
  simp only [checked604, checked899, checked1002] <;> rfl

private def p1541 : Fin 15 → Option (Fin 3) := Function.update p1542 0 (some 2)
private def p1112 : Fin 15 → Option (Fin 3) := Function.update p1541 1 (some 0)
private def p1004 : Fin 15 → Option (Fin 3) := Function.update p1112 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1004 : checkCertificateUsing sixRows domain allow p1004 c1004 = true := by
  decide +kernel

private def p1110 : Fin 15 → Option (Fin 3) := Function.update p1112 3 (some 1)
private def p1005 : Fin 15 → Option (Fin 3) := Function.update p1110 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1005 : checkCertificateUsing sixRows domain allow p1005 c1005 = true := by
  decide +kernel

private def p1108 : Fin 15 → Option (Fin 3) := Function.update p1110 6 (some 1)
private def p1006 : Fin 15 → Option (Fin 3) := Function.update p1108 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1006 : checkCertificateUsing sixRows domain allow p1006 c1006 = true := by
  decide +kernel

private def p1106 : Fin 15 → Option (Fin 3) := Function.update p1108 10 (some 1)
private def p1043 : Fin 15 → Option (Fin 3) := Function.update p1106 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1043 : checkCertificateUsing sixRows domain allow p1043 c1043 = true := by
  decide +kernel

private def p1068 : Fin 15 → Option (Fin 3) := Function.update p1106 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1068 : checkCertificateUsing sixRows domain allow p1068 c1068 = true := by
  decide +kernel

private def p1105 : Fin 15 → Option (Fin 3) := Function.update p1106 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1105 : checkCertificateUsing sixRows domain allow p1105 c1105 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1106 : checkCertificateUsing sixRows domain allow p1106 c1106 = true := by
  change (checkCertificateUsing sixRows domain allow p1043 c1043 && checkCertificateUsing sixRows domain allow p1068 c1068 && checkCertificateUsing sixRows domain allow p1105 c1105) = true
  simp only [checked1043, checked1068, checked1105] <;> rfl

private def p1107 : Fin 15 → Option (Fin 3) := Function.update p1108 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1107 : checkCertificateUsing sixRows domain allow p1107 c1107 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1108 : checkCertificateUsing sixRows domain allow p1108 c1108 = true := by
  change (checkCertificateUsing sixRows domain allow p1006 c1006 && checkCertificateUsing sixRows domain allow p1106 c1106 && checkCertificateUsing sixRows domain allow p1107 c1107) = true
  simp only [checked1006, checked1106, checked1107] <;> rfl

private def p1109 : Fin 15 → Option (Fin 3) := Function.update p1110 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1109 : checkCertificateUsing sixRows domain allow p1109 c1109 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1110 : checkCertificateUsing sixRows domain allow p1110 c1110 = true := by
  change (checkCertificateUsing sixRows domain allow p1005 c1005 && checkCertificateUsing sixRows domain allow p1108 c1108 && checkCertificateUsing sixRows domain allow p1109 c1109) = true
  simp only [checked1005, checked1108, checked1109] <;> rfl

private def p1111 : Fin 15 → Option (Fin 3) := Function.update p1112 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1111 : checkCertificateUsing sixRows domain allow p1111 c1111 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1112 : checkCertificateUsing sixRows domain allow p1112 c1112 = true := by
  change (checkCertificateUsing sixRows domain allow p1004 c1004 && checkCertificateUsing sixRows domain allow p1110 c1110 && checkCertificateUsing sixRows domain allow p1111 c1111) = true
  simp only [checked1004, checked1110, checked1111] <;> rfl

private def p1221 : Fin 15 → Option (Fin 3) := Function.update p1541 1 (some 1)
private def p1113 : Fin 15 → Option (Fin 3) := Function.update p1221 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1113 : checkCertificateUsing sixRows domain allow p1113 c1113 = true := by
  decide +kernel

private def p1219 : Fin 15 → Option (Fin 3) := Function.update p1221 3 (some 1)
private def p1114 : Fin 15 → Option (Fin 3) := Function.update p1219 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1114 : checkCertificateUsing sixRows domain allow p1114 c1114 = true := by
  decide +kernel

private def p1217 : Fin 15 → Option (Fin 3) := Function.update p1219 6 (some 1)
private def p1115 : Fin 15 → Option (Fin 3) := Function.update p1217 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1115 : checkCertificateUsing sixRows domain allow p1115 c1115 = true := by
  decide +kernel

private def p1116 : Fin 15 → Option (Fin 3) := Function.update p1217 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1116 : checkCertificateUsing sixRows domain allow p1116 c1116 = true := by
  decide +kernel

private def p1216 : Fin 15 → Option (Fin 3) := Function.update p1217 10 (some 2)
private def p1141 : Fin 15 → Option (Fin 3) := Function.update p1216 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1141 : checkCertificateUsing sixRows domain allow p1141 c1141 = true := by
  decide +kernel

private def p1178 : Fin 15 → Option (Fin 3) := Function.update p1216 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1178 : checkCertificateUsing sixRows domain allow p1178 c1178 = true := by
  decide +kernel

private def p1215 : Fin 15 → Option (Fin 3) := Function.update p1216 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1215 : checkCertificateUsing sixRows domain allow p1215 c1215 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1216 : checkCertificateUsing sixRows domain allow p1216 c1216 = true := by
  change (checkCertificateUsing sixRows domain allow p1141 c1141 && checkCertificateUsing sixRows domain allow p1178 c1178 && checkCertificateUsing sixRows domain allow p1215 c1215) = true
  simp only [checked1141, checked1178, checked1215] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1217 : checkCertificateUsing sixRows domain allow p1217 c1217 = true := by
  change (checkCertificateUsing sixRows domain allow p1115 c1115 && checkCertificateUsing sixRows domain allow p1116 c1116 && checkCertificateUsing sixRows domain allow p1216 c1216) = true
  simp only [checked1115, checked1116, checked1216] <;> rfl

private def p1218 : Fin 15 → Option (Fin 3) := Function.update p1219 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1218 : checkCertificateUsing sixRows domain allow p1218 c1218 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1219 : checkCertificateUsing sixRows domain allow p1219 c1219 = true := by
  change (checkCertificateUsing sixRows domain allow p1114 c1114 && checkCertificateUsing sixRows domain allow p1217 c1217 && checkCertificateUsing sixRows domain allow p1218 c1218) = true
  simp only [checked1114, checked1217, checked1218] <;> rfl

private def p1220 : Fin 15 → Option (Fin 3) := Function.update p1221 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1220 : checkCertificateUsing sixRows domain allow p1220 c1220 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1221 : checkCertificateUsing sixRows domain allow p1221 c1221 = true := by
  change (checkCertificateUsing sixRows domain allow p1113 c1113 && checkCertificateUsing sixRows domain allow p1219 c1219 && checkCertificateUsing sixRows domain allow p1220 c1220) = true
  simp only [checked1113, checked1219, checked1220] <;> rfl

private def p1540 : Fin 15 → Option (Fin 3) := Function.update p1541 1 (some 2)
private def p1537 : Fin 15 → Option (Fin 3) := Function.update p1540 10 (some 0)
private def p1264 : Fin 15 → Option (Fin 3) := Function.update p1537 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1264 : checkCertificateUsing sixRows domain allow p1264 c1264 = true := by
  decide +kernel

private def p1307 : Fin 15 → Option (Fin 3) := Function.update p1537 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1307 : checkCertificateUsing sixRows domain allow p1307 c1307 = true := by
  decide +kernel

private def p1536 : Fin 15 → Option (Fin 3) := Function.update p1537 2 (some 2)
private def p1533 : Fin 15 → Option (Fin 3) := Function.update p1536 12 (some 0)
private def p1380 : Fin 15 → Option (Fin 3) := Function.update p1533 3 (some 0)
private def p1377 : Fin 15 → Option (Fin 3) := Function.update p1380 6 (some 0)
private def p1338 : Fin 15 → Option (Fin 3) := Function.update p1377 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1338 : checkCertificateUsing sixRows domain allow p1338 c1338 = true := by
  decide +kernel

private def p1357 : Fin 15 → Option (Fin 3) := Function.update p1377 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1357 : checkCertificateUsing sixRows domain allow p1357 c1357 = true := by
  decide +kernel

private def p1376 : Fin 15 → Option (Fin 3) := Function.update p1377 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1376 : checkCertificateUsing sixRows domain allow p1376 c1376 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1377 : checkCertificateUsing sixRows domain allow p1377 c1377 = true := by
  change (checkCertificateUsing sixRows domain allow p1338 c1338 && checkCertificateUsing sixRows domain allow p1357 c1357 && checkCertificateUsing sixRows domain allow p1376 c1376) = true
  simp only [checked1338, checked1357, checked1376] <;> rfl

private def p1378 : Fin 15 → Option (Fin 3) := Function.update p1380 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1378 : checkCertificateUsing sixRows domain allow p1378 c1378 = true := by
  decide +kernel

private def p1379 : Fin 15 → Option (Fin 3) := Function.update p1380 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1379 : checkCertificateUsing sixRows domain allow p1379 c1379 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1380 : checkCertificateUsing sixRows domain allow p1380 c1380 = true := by
  change (checkCertificateUsing sixRows domain allow p1377 c1377 && checkCertificateUsing sixRows domain allow p1378 c1378 && checkCertificateUsing sixRows domain allow p1379 c1379) = true
  simp only [checked1377, checked1378, checked1379] <;> rfl

private def p1459 : Fin 15 → Option (Fin 3) := Function.update p1533 3 (some 1)
private def p1381 : Fin 15 → Option (Fin 3) := Function.update p1459 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1381 : checkCertificateUsing sixRows domain allow p1381 c1381 = true := by
  decide +kernel

private def p1457 : Fin 15 → Option (Fin 3) := Function.update p1459 6 (some 1)
private def p1400 : Fin 15 → Option (Fin 3) := Function.update p1457 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1400 : checkCertificateUsing sixRows domain allow p1400 c1400 = true := by
  decide +kernel

private def p1437 : Fin 15 → Option (Fin 3) := Function.update p1457 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1437 : checkCertificateUsing sixRows domain allow p1437 c1437 = true := by
  decide +kernel

private def p1456 : Fin 15 → Option (Fin 3) := Function.update p1457 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1456 : checkCertificateUsing sixRows domain allow p1456 c1456 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1457 : checkCertificateUsing sixRows domain allow p1457 c1457 = true := by
  change (checkCertificateUsing sixRows domain allow p1400 c1400 && checkCertificateUsing sixRows domain allow p1437 c1437 && checkCertificateUsing sixRows domain allow p1456 c1456) = true
  simp only [checked1400, checked1437, checked1456] <;> rfl

private def p1458 : Fin 15 → Option (Fin 3) := Function.update p1459 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1458 : checkCertificateUsing sixRows domain allow p1458 c1458 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1459 : checkCertificateUsing sixRows domain allow p1459 c1459 = true := by
  change (checkCertificateUsing sixRows domain allow p1381 c1381 && checkCertificateUsing sixRows domain allow p1457 c1457 && checkCertificateUsing sixRows domain allow p1458 c1458) = true
  simp only [checked1381, checked1457, checked1458] <;> rfl

private def p1532 : Fin 15 → Option (Fin 3) := Function.update p1533 3 (some 2)
private def p1460 : Fin 15 → Option (Fin 3) := Function.update p1532 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1460 : checkCertificateUsing sixRows domain allow p1460 c1460 = true := by
  decide +kernel

private def p1461 : Fin 15 → Option (Fin 3) := Function.update p1532 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1461 : checkCertificateUsing sixRows domain allow p1461 c1461 = true := by
  decide +kernel

private def p1531 : Fin 15 → Option (Fin 3) := Function.update p1532 6 (some 2)
private def p1480 : Fin 15 → Option (Fin 3) := Function.update p1531 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1480 : checkCertificateUsing sixRows domain allow p1480 c1480 = true := by
  decide +kernel

private def p1499 : Fin 15 → Option (Fin 3) := Function.update p1531 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1499 : checkCertificateUsing sixRows domain allow p1499 c1499 = true := by
  decide +kernel

private def p1530 : Fin 15 → Option (Fin 3) := Function.update p1531 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1530 : checkCertificateUsing sixRows domain allow p1530 c1530 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1531 : checkCertificateUsing sixRows domain allow p1531 c1531 = true := by
  change (checkCertificateUsing sixRows domain allow p1480 c1480 && checkCertificateUsing sixRows domain allow p1499 c1499 && checkCertificateUsing sixRows domain allow p1530 c1530) = true
  simp only [checked1480, checked1499, checked1530] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1532 : checkCertificateUsing sixRows domain allow p1532 c1532 = true := by
  change (checkCertificateUsing sixRows domain allow p1460 c1460 && checkCertificateUsing sixRows domain allow p1461 c1461 && checkCertificateUsing sixRows domain allow p1531 c1531) = true
  simp only [checked1460, checked1461, checked1531] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1533 : checkCertificateUsing sixRows domain allow p1533 c1533 = true := by
  change (checkCertificateUsing sixRows domain allow p1380 c1380 && checkCertificateUsing sixRows domain allow p1459 c1459 && checkCertificateUsing sixRows domain allow p1532 c1532) = true
  simp only [checked1380, checked1459, checked1532] <;> rfl

private def p1534 : Fin 15 → Option (Fin 3) := Function.update p1536 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1534 : checkCertificateUsing sixRows domain allow p1534 c1534 = true := by
  decide +kernel

private def p1535 : Fin 15 → Option (Fin 3) := Function.update p1536 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1535 : checkCertificateUsing sixRows domain allow p1535 c1535 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1536 : checkCertificateUsing sixRows domain allow p1536 c1536 = true := by
  change (checkCertificateUsing sixRows domain allow p1533 c1533 && checkCertificateUsing sixRows domain allow p1534 c1534 && checkCertificateUsing sixRows domain allow p1535 c1535) = true
  simp only [checked1533, checked1534, checked1535] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1537 : checkCertificateUsing sixRows domain allow p1537 c1537 = true := by
  change (checkCertificateUsing sixRows domain allow p1264 c1264 && checkCertificateUsing sixRows domain allow p1307 c1307 && checkCertificateUsing sixRows domain allow p1536 c1536) = true
  simp only [checked1264, checked1307, checked1536] <;> rfl

private def p1538 : Fin 15 → Option (Fin 3) := Function.update p1540 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1538 : checkCertificateUsing sixRows domain allow p1538 c1538 = true := by
  decide +kernel

private def p1539 : Fin 15 → Option (Fin 3) := Function.update p1540 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1539 : checkCertificateUsing sixRows domain allow p1539 c1539 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1540 : checkCertificateUsing sixRows domain allow p1540 c1540 = true := by
  change (checkCertificateUsing sixRows domain allow p1537 c1537 && checkCertificateUsing sixRows domain allow p1538 c1538 && checkCertificateUsing sixRows domain allow p1539 c1539) = true
  simp only [checked1537, checked1538, checked1539] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1541 : checkCertificateUsing sixRows domain allow p1541 c1541 = true := by
  change (checkCertificateUsing sixRows domain allow p1112 c1112 && checkCertificateUsing sixRows domain allow p1221 c1221 && checkCertificateUsing sixRows domain allow p1540 c1540) = true
  simp only [checked1112, checked1221, checked1540] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1542 : checkCertificateUsing sixRows domain allow p1542 c1542 = true := by
  change (checkCertificateUsing sixRows domain allow p501 c501 && checkCertificateUsing sixRows domain allow p1003 c1003 && checkCertificateUsing sixRows domain allow p1541 c1541) = true
  simp only [checked501, checked1003, checked1541] <;> rfl

theorem SixHole11_checked :
    checkCertificate sixRows {0,1,2,3,4,5,6,7,8,9,10,12,13,14} SixHole11Constraints
      (fun _ => none) SixHole11Certificate = true := by
  rw [SixHole11Constraints, checkCertificate_triples]
  exact checked1542

end LinearQuartets
