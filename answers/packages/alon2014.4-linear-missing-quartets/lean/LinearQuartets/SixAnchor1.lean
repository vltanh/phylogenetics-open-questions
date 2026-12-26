module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,2,3,4,5,10,11,12,13}
@[expose] def SixAnchor1Constraints : Finset (Finset (Fin 15)) := triples ({0,1,2,3,4,5,10,11,12,13} : Finset (Fin 15))
private def allow (S : Finset (Fin 15)) : Bool := decide (S ⊆ domain ∧ S.card = 3)

private def c0 : Certificate 15 105 := .leaf 52
private def c1 : Certificate 15 105 := .leaf 67
private def c2 : Certificate 15 105 := .leaf 28
private def c3 : Certificate 15 105 := .split 13 c0 c1 c2
private def c4 : Certificate 15 105 := .bad {10,11,12}
private def c5 : Certificate 15 105 := .bad {10,11,12}
private def c6 : Certificate 15 105 := .split 12 c3 c4 c5
private def c7 : Certificate 15 105 := .bad {10,11,12}
private def c8 : Certificate 15 105 := .bad {10,11,13}
private def c9 : Certificate 15 105 := .bad {10,11,13}
private def c10 : Certificate 15 105 := .leaf 78
private def c11 : Certificate 15 105 := .split 13 c8 c9 c10
private def c12 : Certificate 15 105 := .bad {10,11,12}
private def c13 : Certificate 15 105 := .split 12 c7 c11 c12
private def c14 : Certificate 15 105 := .bad {10,11,12}
private def c15 : Certificate 15 105 := .bad {10,11,12}
private def c16 : Certificate 15 105 := .bad {10,11,13}
private def c17 : Certificate 15 105 := .bad {10,11,13}
private def c18 : Certificate 15 105 := .leaf 15
private def c19 : Certificate 15 105 := .split 13 c16 c17 c18
private def c20 : Certificate 15 105 := .split 12 c14 c15 c19
private def c21 : Certificate 15 105 := .split 11 c6 c13 c20
private def c22 : Certificate 15 105 := .bad {10,11,12}
private def c23 : Certificate 15 105 := .bad {10,11,12}
private def c24 : Certificate 15 105 := .bad {10,11,13}
private def c25 : Certificate 15 105 := .leaf 63
private def c26 : Certificate 15 105 := .bad {10,11,13}
private def c27 : Certificate 15 105 := .split 13 c24 c25 c26
private def c28 : Certificate 15 105 := .split 12 c22 c23 c27
private def c29 : Certificate 15 105 := .leaf 55
private def c30 : Certificate 15 105 := .leaf 82
private def c31 : Certificate 15 105 := .leaf 31
private def c32 : Certificate 15 105 := .split 12 c29 c30 c31
private def c33 : Certificate 15 105 := .bad {10,11,13}
private def c34 : Certificate 15 105 := .bad {10,11,13}
private def c35 : Certificate 15 105 := .split 13 c32 c33 c34
private def c36 : Certificate 15 105 := .bad {10,11,12}
private def c37 : Certificate 15 105 := .bad {10,11,12}
private def c38 : Certificate 15 105 := .bad {10,11,13}
private def c39 : Certificate 15 105 := .bad {10,11,13}
private def c40 : Certificate 15 105 := .leaf 17
private def c41 : Certificate 15 105 := .split 13 c38 c39 c40
private def c42 : Certificate 15 105 := .split 12 c36 c37 c41
private def c43 : Certificate 15 105 := .split 11 c28 c35 c42
private def c44 : Certificate 15 105 := .bad {10,11,12}
private def c45 : Certificate 15 105 := .bad {10,11,13}
private def c46 : Certificate 15 105 := .leaf 70
private def c47 : Certificate 15 105 := .bad {10,11,13}
private def c48 : Certificate 15 105 := .split 13 c45 c46 c47
private def c49 : Certificate 15 105 := .bad {10,11,12}
private def c50 : Certificate 15 105 := .split 12 c44 c48 c49
private def c51 : Certificate 15 105 := .bad {10,11,12}
private def c52 : Certificate 15 105 := .bad {10,11,13}
private def c53 : Certificate 15 105 := .leaf 85
private def c54 : Certificate 15 105 := .bad {10,11,13}
private def c55 : Certificate 15 105 := .split 13 c52 c53 c54
private def c56 : Certificate 15 105 := .bad {10,11,12}
private def c57 : Certificate 15 105 := .split 12 c51 c55 c56
private def c58 : Certificate 15 105 := .leaf 48
private def c59 : Certificate 15 105 := .bad {10,12,13}
private def c60 : Certificate 15 105 := .bad {10,12,13}
private def c61 : Certificate 15 105 := .split 13 c58 c59 c60
private def c62 : Certificate 15 105 := .bad {10,12,13}
private def c63 : Certificate 15 105 := .leaf 34
private def c64 : Certificate 15 105 := .bad {10,12,13}
private def c65 : Certificate 15 105 := .split 13 c62 c63 c64
private def c66 : Certificate 15 105 := .bad {10,12,13}
private def c67 : Certificate 15 105 := .bad {10,12,13}
private def c68 : Certificate 15 105 := .leaf 16
private def c69 : Certificate 15 105 := .split 13 c66 c67 c68
private def c70 : Certificate 15 105 := .split 12 c61 c65 c69
private def c71 : Certificate 15 105 := .split 11 c50 c57 c70
private def c72 : Certificate 15 105 := .split 10 c21 c43 c71
private def c73 : Certificate 15 105 := .bad {1,2,5}
private def c74 : Certificate 15 105 := .bad {1,2,5}
private def c75 : Certificate 15 105 := .split 5 c72 c73 c74
private def c76 : Certificate 15 105 := .bad {0,2,4}
private def c77 : Certificate 15 105 := .bad {0,2,4}
private def c78 : Certificate 15 105 := .split 4 c75 c76 c77
private def c79 : Certificate 15 105 := .bad {0,2,4}
private def c80 : Certificate 15 105 := .bad {1,2,5}
private def c81 : Certificate 15 105 := .bad {0,2,11}
private def c82 : Certificate 15 105 := .bad {0,2,11}
private def c83 : Certificate 15 105 := .bad {1,2,12}
private def c84 : Certificate 15 105 := .bad {1,2,12}
private def c85 : Certificate 15 105 := .bad {3,4,13}
private def c86 : Certificate 15 105 := .bad {3,4,13}
private def c87 : Certificate 15 105 := .leaf 90
private def c88 : Certificate 15 105 := .leaf 92
private def c89 : Certificate 15 105 := .leaf 91
private def c90 : Certificate 15 105 := .split 10 c87 c88 c89
private def c91 : Certificate 15 105 := .split 13 c85 c86 c90
private def c92 : Certificate 15 105 := .split 12 c83 c84 c91
private def c93 : Certificate 15 105 := .split 11 c81 c82 c92
private def c94 : Certificate 15 105 := .bad {1,2,5}
private def c95 : Certificate 15 105 := .split 5 c80 c93 c94
private def c96 : Certificate 15 105 := .bad {0,2,4}
private def c97 : Certificate 15 105 := .split 4 c79 c95 c96
private def c98 : Certificate 15 105 := .bad {0,2,4}
private def c99 : Certificate 15 105 := .bad {0,2,4}
private def c100 : Certificate 15 105 := .bad {1,2,5}
private def c101 : Certificate 15 105 := .bad {1,2,5}
private def c102 : Certificate 15 105 := .bad {0,2,11}
private def c103 : Certificate 15 105 := .bad {0,2,11}
private def c104 : Certificate 15 105 := .bad {1,2,12}
private def c105 : Certificate 15 105 := .bad {1,2,12}
private def c106 : Certificate 15 105 := .bad {3,4,13}
private def c107 : Certificate 15 105 := .bad {3,4,13}
private def c108 : Certificate 15 105 := .leaf 0
private def c109 : Certificate 15 105 := .leaf 2
private def c110 : Certificate 15 105 := .leaf 1
private def c111 : Certificate 15 105 := .split 10 c108 c109 c110
private def c112 : Certificate 15 105 := .split 13 c106 c107 c111
private def c113 : Certificate 15 105 := .split 12 c104 c105 c112
private def c114 : Certificate 15 105 := .split 11 c102 c103 c113
private def c115 : Certificate 15 105 := .split 5 c100 c101 c114
private def c116 : Certificate 15 105 := .split 4 c98 c99 c115
private def c117 : Certificate 15 105 := .split 2 c78 c97 c116
private def c118 : Certificate 15 105 := .bad {0,1,3}
private def c119 : Certificate 15 105 := .bad {0,1,3}
private def c120 : Certificate 15 105 := .split 3 c117 c118 c119
private def c121 : Certificate 15 105 := .bad {0,1,3}
private def c122 : Certificate 15 105 := .bad {0,1,10}
private def c123 : Certificate 15 105 := .bad {0,1,10}
private def c124 : Certificate 15 105 := .bad {1,2,5}
private def c125 : Certificate 15 105 := .bad {1,2,5}
private def c126 : Certificate 15 105 := .bad {1,2,12}
private def c127 : Certificate 15 105 := .bad {3,4,13}
private def c128 : Certificate 15 105 := .leaf 69
private def c129 : Certificate 15 105 := .leaf 84
private def c130 : Certificate 15 105 := .leaf 33
private def c131 : Certificate 15 105 := .split 11 c128 c129 c130
private def c132 : Certificate 15 105 := .bad {3,4,13}
private def c133 : Certificate 15 105 := .split 13 c127 c131 c132
private def c134 : Certificate 15 105 := .bad {1,2,12}
private def c135 : Certificate 15 105 := .split 12 c126 c133 c134
private def c136 : Certificate 15 105 := .split 5 c124 c125 c135
private def c137 : Certificate 15 105 := .bad {0,2,4}
private def c138 : Certificate 15 105 := .bad {0,2,4}
private def c139 : Certificate 15 105 := .split 4 c136 c137 c138
private def c140 : Certificate 15 105 := .bad {0,2,4}
private def c141 : Certificate 15 105 := .bad {0,2,11}
private def c142 : Certificate 15 105 := .bad {0,2,11}
private def c143 : Certificate 15 105 := .leaf 57
private def c144 : Certificate 15 105 := .bad {3,5,13}
private def c145 : Certificate 15 105 := .bad {3,5,13}
private def c146 : Certificate 15 105 := .split 13 c143 c144 c145
private def c147 : Certificate 15 105 := .bad {1,5,12}
private def c148 : Certificate 15 105 := .bad {1,5,12}
private def c149 : Certificate 15 105 := .split 12 c146 c147 c148
private def c150 : Certificate 15 105 := .bad {1,5,12}
private def c151 : Certificate 15 105 := .bad {1,5,12}
private def c152 : Certificate 15 105 := .bad {3,5,13}
private def c153 : Certificate 15 105 := .bad {3,5,13}
private def c154 : Certificate 15 105 := .leaf 96
private def c155 : Certificate 15 105 := .split 13 c152 c153 c154
private def c156 : Certificate 15 105 := .split 12 c150 c151 c155
private def c157 : Certificate 15 105 := .bad {1,5,12}
private def c158 : Certificate 15 105 := .bad {3,5,13}
private def c159 : Certificate 15 105 := .leaf 36
private def c160 : Certificate 15 105 := .bad {3,5,13}
private def c161 : Certificate 15 105 := .split 13 c158 c159 c160
private def c162 : Certificate 15 105 := .bad {1,5,12}
private def c163 : Certificate 15 105 := .split 12 c157 c161 c162
private def c164 : Certificate 15 105 := .split 5 c149 c156 c163
private def c165 : Certificate 15 105 := .split 11 c141 c142 c164
private def c166 : Certificate 15 105 := .bad {0,2,4}
private def c167 : Certificate 15 105 := .split 4 c140 c165 c166
private def c168 : Certificate 15 105 := .bad {0,2,4}
private def c169 : Certificate 15 105 := .bad {0,2,4}
private def c170 : Certificate 15 105 := .bad {1,2,5}
private def c171 : Certificate 15 105 := .bad {1,2,5}
private def c172 : Certificate 15 105 := .bad {0,2,11}
private def c173 : Certificate 15 105 := .bad {0,2,11}
private def c174 : Certificate 15 105 := .bad {1,2,12}
private def c175 : Certificate 15 105 := .bad {3,4,13}
private def c176 : Certificate 15 105 := .leaf 5
private def c177 : Certificate 15 105 := .bad {3,4,13}
private def c178 : Certificate 15 105 := .split 13 c175 c176 c177
private def c179 : Certificate 15 105 := .bad {1,2,12}
private def c180 : Certificate 15 105 := .split 12 c174 c178 c179
private def c181 : Certificate 15 105 := .split 11 c172 c173 c180
private def c182 : Certificate 15 105 := .split 5 c170 c171 c181
private def c183 : Certificate 15 105 := .split 4 c168 c169 c182
private def c184 : Certificate 15 105 := .split 2 c139 c167 c183
private def c185 : Certificate 15 105 := .split 10 c122 c123 c184
private def c186 : Certificate 15 105 := .bad {0,1,3}
private def c187 : Certificate 15 105 := .split 3 c121 c185 c186
private def c188 : Certificate 15 105 := .bad {0,1,3}
private def c189 : Certificate 15 105 := .bad {0,1,3}
private def c190 : Certificate 15 105 := .bad {0,1,10}
private def c191 : Certificate 15 105 := .bad {0,1,10}
private def c192 : Certificate 15 105 := .bad {1,2,5}
private def c193 : Certificate 15 105 := .bad {1,2,12}
private def c194 : Certificate 15 105 := .bad {3,4,13}
private def c195 : Certificate 15 105 := .leaf 71
private def c196 : Certificate 15 105 := .leaf 86
private def c197 : Certificate 15 105 := .leaf 35
private def c198 : Certificate 15 105 := .split 11 c195 c196 c197
private def c199 : Certificate 15 105 := .bad {3,4,13}
private def c200 : Certificate 15 105 := .split 13 c194 c198 c199
private def c201 : Certificate 15 105 := .bad {1,2,12}
private def c202 : Certificate 15 105 := .split 12 c193 c200 c201
private def c203 : Certificate 15 105 := .bad {1,2,5}
private def c204 : Certificate 15 105 := .split 5 c192 c202 c203
private def c205 : Certificate 15 105 := .bad {0,2,4}
private def c206 : Certificate 15 105 := .bad {0,2,4}
private def c207 : Certificate 15 105 := .split 4 c204 c205 c206
private def c208 : Certificate 15 105 := .bad {0,2,4}
private def c209 : Certificate 15 105 := .bad {1,2,5}
private def c210 : Certificate 15 105 := .bad {0,2,11}
private def c211 : Certificate 15 105 := .bad {0,2,11}
private def c212 : Certificate 15 105 := .bad {1,2,12}
private def c213 : Certificate 15 105 := .bad {1,2,12}
private def c214 : Certificate 15 105 := .bad {3,4,13}
private def c215 : Certificate 15 105 := .bad {3,4,13}
private def c216 : Certificate 15 105 := .leaf 95
private def c217 : Certificate 15 105 := .split 13 c214 c215 c216
private def c218 : Certificate 15 105 := .split 12 c212 c213 c217
private def c219 : Certificate 15 105 := .split 11 c210 c211 c218
private def c220 : Certificate 15 105 := .bad {1,2,5}
private def c221 : Certificate 15 105 := .split 5 c209 c219 c220
private def c222 : Certificate 15 105 := .bad {0,2,4}
private def c223 : Certificate 15 105 := .split 4 c208 c221 c222
private def c224 : Certificate 15 105 := .bad {0,2,4}
private def c225 : Certificate 15 105 := .bad {0,2,4}
private def c226 : Certificate 15 105 := .bad {0,2,11}
private def c227 : Certificate 15 105 := .bad {0,2,11}
private def c228 : Certificate 15 105 := .leaf 45
private def c229 : Certificate 15 105 := .leaf 24
private def c230 : Certificate 15 105 := .leaf 6
private def c231 : Certificate 15 105 := .split 5 c228 c229 c230
private def c232 : Certificate 15 105 := .bad {3,4,13}
private def c233 : Certificate 15 105 := .bad {3,4,13}
private def c234 : Certificate 15 105 := .split 13 c231 c232 c233
private def c235 : Certificate 15 105 := .bad {1,2,12}
private def c236 : Certificate 15 105 := .bad {1,2,12}
private def c237 : Certificate 15 105 := .split 12 c234 c235 c236
private def c238 : Certificate 15 105 := .split 11 c226 c227 c237
private def c239 : Certificate 15 105 := .split 4 c224 c225 c238
private def c240 : Certificate 15 105 := .split 2 c207 c223 c239
private def c241 : Certificate 15 105 := .split 10 c190 c191 c240
private def c242 : Certificate 15 105 := .split 3 c188 c189 c241
private def c243 : Certificate 15 105 := .split 1 c120 c187 c242
private def c244 : Certificate 15 105 := .bad {0,1,3}
private def c245 : Certificate 15 105 := .bad {0,1,3}
private def c246 : Certificate 15 105 := .bad {0,1,10}
private def c247 : Certificate 15 105 := .bad {0,2,4}
private def c248 : Certificate 15 105 := .bad {0,2,4}
private def c249 : Certificate 15 105 := .bad {0,2,11}
private def c250 : Certificate 15 105 := .leaf 54
private def c251 : Certificate 15 105 := .leaf 81
private def c252 : Certificate 15 105 := .leaf 30
private def c253 : Certificate 15 105 := .split 12 c250 c251 c252
private def c254 : Certificate 15 105 := .bad {3,4,13}
private def c255 : Certificate 15 105 := .bad {3,4,13}
private def c256 : Certificate 15 105 := .split 13 c253 c254 c255
private def c257 : Certificate 15 105 := .bad {0,2,11}
private def c258 : Certificate 15 105 := .split 11 c249 c256 c257
private def c259 : Certificate 15 105 := .bad {1,2,5}
private def c260 : Certificate 15 105 := .bad {1,2,5}
private def c261 : Certificate 15 105 := .split 5 c258 c259 c260
private def c262 : Certificate 15 105 := .split 4 c247 c248 c261
private def c263 : Certificate 15 105 := .bad {1,2,5}
private def c264 : Certificate 15 105 := .bad {1,2,12}
private def c265 : Certificate 15 105 := .bad {1,2,12}
private def c266 : Certificate 15 105 := .bad {3,4,13}
private def c267 : Certificate 15 105 := .leaf 72
private def c268 : Certificate 15 105 := .bad {3,4,13}
private def c269 : Certificate 15 105 := .split 13 c266 c267 c268
private def c270 : Certificate 15 105 := .bad {0,4,11}
private def c271 : Certificate 15 105 := .bad {0,4,11}
private def c272 : Certificate 15 105 := .split 11 c269 c270 c271
private def c273 : Certificate 15 105 := .bad {0,4,11}
private def c274 : Certificate 15 105 := .bad {0,4,11}
private def c275 : Certificate 15 105 := .bad {3,4,13}
private def c276 : Certificate 15 105 := .bad {3,4,13}
private def c277 : Certificate 15 105 := .leaf 99
private def c278 : Certificate 15 105 := .split 13 c275 c276 c277
private def c279 : Certificate 15 105 := .split 11 c273 c274 c278
private def c280 : Certificate 15 105 := .bad {0,4,11}
private def c281 : Certificate 15 105 := .leaf 39
private def c282 : Certificate 15 105 := .bad {3,4,13}
private def c283 : Certificate 15 105 := .bad {3,4,13}
private def c284 : Certificate 15 105 := .split 13 c281 c282 c283
private def c285 : Certificate 15 105 := .bad {0,4,11}
private def c286 : Certificate 15 105 := .split 11 c280 c284 c285
private def c287 : Certificate 15 105 := .split 4 c272 c279 c286
private def c288 : Certificate 15 105 := .split 12 c264 c265 c287
private def c289 : Certificate 15 105 := .bad {1,2,5}
private def c290 : Certificate 15 105 := .split 5 c263 c288 c289
private def c291 : Certificate 15 105 := .bad {0,2,4}
private def c292 : Certificate 15 105 := .bad {0,2,4}
private def c293 : Certificate 15 105 := .bad {1,2,5}
private def c294 : Certificate 15 105 := .bad {1,2,5}
private def c295 : Certificate 15 105 := .bad {0,2,11}
private def c296 : Certificate 15 105 := .bad {1,2,12}
private def c297 : Certificate 15 105 := .bad {1,2,12}
private def c298 : Certificate 15 105 := .leaf 4
private def c299 : Certificate 15 105 := .bad {3,4,13}
private def c300 : Certificate 15 105 := .bad {3,4,13}
private def c301 : Certificate 15 105 := .split 13 c298 c299 c300
private def c302 : Certificate 15 105 := .split 12 c296 c297 c301
private def c303 : Certificate 15 105 := .bad {0,2,11}
private def c304 : Certificate 15 105 := .split 11 c295 c302 c303
private def c305 : Certificate 15 105 := .split 5 c293 c294 c304
private def c306 : Certificate 15 105 := .split 4 c291 c292 c305
private def c307 : Certificate 15 105 := .split 2 c262 c290 c306
private def c308 : Certificate 15 105 := .bad {0,1,10}
private def c309 : Certificate 15 105 := .split 10 c246 c307 c308
private def c310 : Certificate 15 105 := .split 3 c244 c245 c309
private def c311 : Certificate 15 105 := .bad {0,2,4}
private def c312 : Certificate 15 105 := .bad {0,2,4}
private def c313 : Certificate 15 105 := .bad {1,2,5}
private def c314 : Certificate 15 105 := .bad {1,2,5}
private def c315 : Certificate 15 105 := .bad {0,2,11}
private def c316 : Certificate 15 105 := .bad {1,2,12}
private def c317 : Certificate 15 105 := .bad {3,4,13}
private def c318 : Certificate 15 105 := .bad {3,4,13}
private def c319 : Certificate 15 105 := .leaf 75
private def c320 : Certificate 15 105 := .split 13 c317 c318 c319
private def c321 : Certificate 15 105 := .bad {0,3,10}
private def c322 : Certificate 15 105 := .bad {0,3,10}
private def c323 : Certificate 15 105 := .split 10 c320 c321 c322
private def c324 : Certificate 15 105 := .bad {0,3,10}
private def c325 : Certificate 15 105 := .bad {0,3,10}
private def c326 : Certificate 15 105 := .bad {3,4,13}
private def c327 : Certificate 15 105 := .leaf 77
private def c328 : Certificate 15 105 := .bad {3,4,13}
private def c329 : Certificate 15 105 := .split 13 c326 c327 c328
private def c330 : Certificate 15 105 := .split 10 c324 c325 c329
private def c331 : Certificate 15 105 := .bad {0,3,10}
private def c332 : Certificate 15 105 := .leaf 76
private def c333 : Certificate 15 105 := .bad {3,4,13}
private def c334 : Certificate 15 105 := .bad {3,4,13}
private def c335 : Certificate 15 105 := .split 13 c332 c333 c334
private def c336 : Certificate 15 105 := .bad {0,3,10}
private def c337 : Certificate 15 105 := .split 10 c331 c335 c336
private def c338 : Certificate 15 105 := .split 3 c323 c330 c337
private def c339 : Certificate 15 105 := .bad {1,2,12}
private def c340 : Certificate 15 105 := .split 12 c316 c338 c339
private def c341 : Certificate 15 105 := .bad {0,2,11}
private def c342 : Certificate 15 105 := .split 11 c315 c340 c341
private def c343 : Certificate 15 105 := .split 5 c313 c314 c342
private def c344 : Certificate 15 105 := .split 4 c311 c312 c343
private def c345 : Certificate 15 105 := .leaf 53
private def c346 : Certificate 15 105 := .leaf 68
private def c347 : Certificate 15 105 := .leaf 29
private def c348 : Certificate 15 105 := .split 13 c345 c346 c347
private def c349 : Certificate 15 105 := .bad {1,5,12}
private def c350 : Certificate 15 105 := .bad {1,5,12}
private def c351 : Certificate 15 105 := .split 12 c348 c349 c350
private def c352 : Certificate 15 105 := .bad {0,4,11}
private def c353 : Certificate 15 105 := .bad {0,4,11}
private def c354 : Certificate 15 105 := .split 11 c351 c352 c353
private def c355 : Certificate 15 105 := .bad {3,4,5}
private def c356 : Certificate 15 105 := .bad {3,4,5}
private def c357 : Certificate 15 105 := .split 5 c354 c355 c356
private def c358 : Certificate 15 105 := .bad {3,4,5}
private def c359 : Certificate 15 105 := .bad {0,4,11}
private def c360 : Certificate 15 105 := .bad {0,4,11}
private def c361 : Certificate 15 105 := .bad {1,5,12}
private def c362 : Certificate 15 105 := .bad {1,5,12}
private def c363 : Certificate 15 105 := .bad {3,4,13}
private def c364 : Certificate 15 105 := .bad {3,4,13}
private def c365 : Certificate 15 105 := .leaf 93
private def c366 : Certificate 15 105 := .split 13 c363 c364 c365
private def c367 : Certificate 15 105 := .split 12 c361 c362 c366
private def c368 : Certificate 15 105 := .split 11 c359 c360 c367
private def c369 : Certificate 15 105 := .bad {3,4,5}
private def c370 : Certificate 15 105 := .split 5 c358 c368 c369
private def c371 : Certificate 15 105 := .bad {3,4,5}
private def c372 : Certificate 15 105 := .bad {3,4,5}
private def c373 : Certificate 15 105 := .bad {0,4,11}
private def c374 : Certificate 15 105 := .bad {1,5,12}
private def c375 : Certificate 15 105 := .bad {3,4,13}
private def c376 : Certificate 15 105 := .bad {3,4,13}
private def c377 : Certificate 15 105 := .leaf 18
private def c378 : Certificate 15 105 := .split 13 c375 c376 c377
private def c379 : Certificate 15 105 := .bad {1,5,12}
private def c380 : Certificate 15 105 := .split 12 c374 c378 c379
private def c381 : Certificate 15 105 := .bad {0,4,11}
private def c382 : Certificate 15 105 := .split 11 c373 c380 c381
private def c383 : Certificate 15 105 := .split 5 c371 c372 c382
private def c384 : Certificate 15 105 := .split 4 c357 c370 c383
private def c385 : Certificate 15 105 := .bad {0,3,10}
private def c386 : Certificate 15 105 := .bad {0,3,10}
private def c387 : Certificate 15 105 := .split 10 c384 c385 c386
private def c388 : Certificate 15 105 := .bad {0,3,10}
private def c389 : Certificate 15 105 := .bad {0,3,10}
private def c390 : Certificate 15 105 := .bad {3,4,5}
private def c391 : Certificate 15 105 := .bad {3,4,5}
private def c392 : Certificate 15 105 := .bad {1,5,12}
private def c393 : Certificate 15 105 := .bad {3,4,13}
private def c394 : Certificate 15 105 := .leaf 64
private def c395 : Certificate 15 105 := .bad {3,4,13}
private def c396 : Certificate 15 105 := .split 13 c393 c394 c395
private def c397 : Certificate 15 105 := .bad {1,5,12}
private def c398 : Certificate 15 105 := .split 12 c392 c396 c397
private def c399 : Certificate 15 105 := .bad {0,4,11}
private def c400 : Certificate 15 105 := .bad {0,4,11}
private def c401 : Certificate 15 105 := .split 11 c398 c399 c400
private def c402 : Certificate 15 105 := .split 5 c390 c391 c401
private def c403 : Certificate 15 105 := .bad {0,4,11}
private def c404 : Certificate 15 105 := .bad {0,4,11}
private def c405 : Certificate 15 105 := .leaf 58
private def c406 : Certificate 15 105 := .bad {3,5,13}
private def c407 : Certificate 15 105 := .bad {3,5,13}
private def c408 : Certificate 15 105 := .split 13 c405 c406 c407
private def c409 : Certificate 15 105 := .bad {1,5,12}
private def c410 : Certificate 15 105 := .bad {1,5,12}
private def c411 : Certificate 15 105 := .split 12 c408 c409 c410
private def c412 : Certificate 15 105 := .bad {1,5,12}
private def c413 : Certificate 15 105 := .bad {1,5,12}
private def c414 : Certificate 15 105 := .bad {3,5,13}
private def c415 : Certificate 15 105 := .bad {3,5,13}
private def c416 : Certificate 15 105 := .leaf 97
private def c417 : Certificate 15 105 := .split 13 c414 c415 c416
private def c418 : Certificate 15 105 := .split 12 c412 c413 c417
private def c419 : Certificate 15 105 := .bad {1,5,12}
private def c420 : Certificate 15 105 := .bad {3,5,13}
private def c421 : Certificate 15 105 := .leaf 37
private def c422 : Certificate 15 105 := .bad {3,5,13}
private def c423 : Certificate 15 105 := .split 13 c420 c421 c422
private def c424 : Certificate 15 105 := .bad {1,5,12}
private def c425 : Certificate 15 105 := .split 12 c419 c423 c424
private def c426 : Certificate 15 105 := .split 5 c411 c418 c425
private def c427 : Certificate 15 105 := .split 11 c403 c404 c426
private def c428 : Certificate 15 105 := .bad {3,4,5}
private def c429 : Certificate 15 105 := .bad {3,4,5}
private def c430 : Certificate 15 105 := .bad {0,4,11}
private def c431 : Certificate 15 105 := .bad {1,5,12}
private def c432 : Certificate 15 105 := .bad {3,4,13}
private def c433 : Certificate 15 105 := .leaf 20
private def c434 : Certificate 15 105 := .bad {3,4,13}
private def c435 : Certificate 15 105 := .split 13 c432 c433 c434
private def c436 : Certificate 15 105 := .bad {1,5,12}
private def c437 : Certificate 15 105 := .split 12 c431 c435 c436
private def c438 : Certificate 15 105 := .bad {0,4,11}
private def c439 : Certificate 15 105 := .split 11 c430 c437 c438
private def c440 : Certificate 15 105 := .split 5 c428 c429 c439
private def c441 : Certificate 15 105 := .split 4 c402 c427 c440
private def c442 : Certificate 15 105 := .split 10 c388 c389 c441
private def c443 : Certificate 15 105 := .bad {0,3,10}
private def c444 : Certificate 15 105 := .bad {3,4,5}
private def c445 : Certificate 15 105 := .bad {1,5,12}
private def c446 : Certificate 15 105 := .bad {1,5,12}
private def c447 : Certificate 15 105 := .bad {3,4,13}
private def c448 : Certificate 15 105 := .leaf 73
private def c449 : Certificate 15 105 := .bad {3,4,13}
private def c450 : Certificate 15 105 := .split 13 c447 c448 c449
private def c451 : Certificate 15 105 := .split 12 c445 c446 c450
private def c452 : Certificate 15 105 := .bad {0,4,11}
private def c453 : Certificate 15 105 := .bad {0,4,11}
private def c454 : Certificate 15 105 := .split 11 c451 c452 c453
private def c455 : Certificate 15 105 := .bad {3,4,5}
private def c456 : Certificate 15 105 := .split 5 c444 c454 c455
private def c457 : Certificate 15 105 := .bad {3,4,5}
private def c458 : Certificate 15 105 := .bad {0,4,11}
private def c459 : Certificate 15 105 := .bad {0,4,11}
private def c460 : Certificate 15 105 := .bad {1,5,12}
private def c461 : Certificate 15 105 := .bad {1,5,12}
private def c462 : Certificate 15 105 := .bad {3,4,13}
private def c463 : Certificate 15 105 := .bad {3,4,13}
private def c464 : Certificate 15 105 := .leaf 100
private def c465 : Certificate 15 105 := .split 13 c462 c463 c464
private def c466 : Certificate 15 105 := .split 12 c460 c461 c465
private def c467 : Certificate 15 105 := .split 11 c458 c459 c466
private def c468 : Certificate 15 105 := .bad {3,4,5}
private def c469 : Certificate 15 105 := .split 5 c457 c467 c468
private def c470 : Certificate 15 105 := .bad {0,4,11}
private def c471 : Certificate 15 105 := .leaf 49
private def c472 : Certificate 15 105 := .bad {1,5,12}
private def c473 : Certificate 15 105 := .bad {1,5,12}
private def c474 : Certificate 15 105 := .split 12 c471 c472 c473
private def c475 : Certificate 15 105 := .bad {1,5,12}
private def c476 : Certificate 15 105 := .bad {1,5,12}
private def c477 : Certificate 15 105 := .leaf 40
private def c478 : Certificate 15 105 := .split 12 c475 c476 c477
private def c479 : Certificate 15 105 := .bad {1,5,12}
private def c480 : Certificate 15 105 := .leaf 19
private def c481 : Certificate 15 105 := .bad {1,5,12}
private def c482 : Certificate 15 105 := .split 12 c479 c480 c481
private def c483 : Certificate 15 105 := .split 5 c474 c478 c482
private def c484 : Certificate 15 105 := .bad {3,4,13}
private def c485 : Certificate 15 105 := .bad {3,4,13}
private def c486 : Certificate 15 105 := .split 13 c483 c484 c485
private def c487 : Certificate 15 105 := .bad {0,4,11}
private def c488 : Certificate 15 105 := .split 11 c470 c486 c487
private def c489 : Certificate 15 105 := .split 4 c456 c469 c488
private def c490 : Certificate 15 105 := .bad {0,3,10}
private def c491 : Certificate 15 105 := .split 10 c443 c489 c490
private def c492 : Certificate 15 105 := .split 3 c387 c442 c491
private def c493 : Certificate 15 105 := .bad {0,2,4}
private def c494 : Certificate 15 105 := .bad {0,2,4}
private def c495 : Certificate 15 105 := .bad {1,2,5}
private def c496 : Certificate 15 105 := .bad {1,2,5}
private def c497 : Certificate 15 105 := .bad {0,2,11}
private def c498 : Certificate 15 105 := .bad {1,2,12}
private def c499 : Certificate 15 105 := .bad {3,4,13}
private def c500 : Certificate 15 105 := .bad {3,4,13}
private def c501 : Certificate 15 105 := .leaf 12
private def c502 : Certificate 15 105 := .split 13 c499 c500 c501
private def c503 : Certificate 15 105 := .bad {0,3,10}
private def c504 : Certificate 15 105 := .bad {0,3,10}
private def c505 : Certificate 15 105 := .split 10 c502 c503 c504
private def c506 : Certificate 15 105 := .bad {0,3,10}
private def c507 : Certificate 15 105 := .bad {0,3,10}
private def c508 : Certificate 15 105 := .bad {3,4,13}
private def c509 : Certificate 15 105 := .leaf 14
private def c510 : Certificate 15 105 := .bad {3,4,13}
private def c511 : Certificate 15 105 := .split 13 c508 c509 c510
private def c512 : Certificate 15 105 := .split 10 c506 c507 c511
private def c513 : Certificate 15 105 := .bad {0,3,10}
private def c514 : Certificate 15 105 := .leaf 13
private def c515 : Certificate 15 105 := .bad {3,4,13}
private def c516 : Certificate 15 105 := .bad {3,4,13}
private def c517 : Certificate 15 105 := .split 13 c514 c515 c516
private def c518 : Certificate 15 105 := .bad {0,3,10}
private def c519 : Certificate 15 105 := .split 10 c513 c517 c518
private def c520 : Certificate 15 105 := .split 3 c505 c512 c519
private def c521 : Certificate 15 105 := .bad {1,2,12}
private def c522 : Certificate 15 105 := .split 12 c498 c520 c521
private def c523 : Certificate 15 105 := .bad {0,2,11}
private def c524 : Certificate 15 105 := .split 11 c497 c522 c523
private def c525 : Certificate 15 105 := .split 5 c495 c496 c524
private def c526 : Certificate 15 105 := .split 4 c493 c494 c525
private def c527 : Certificate 15 105 := .split 2 c344 c492 c526
private def c528 : Certificate 15 105 := .bad {0,1,3}
private def c529 : Certificate 15 105 := .bad {0,1,3}
private def c530 : Certificate 15 105 := .bad {0,1,10}
private def c531 : Certificate 15 105 := .bad {0,2,4}
private def c532 : Certificate 15 105 := .bad {0,2,4}
private def c533 : Certificate 15 105 := .bad {1,2,5}
private def c534 : Certificate 15 105 := .bad {0,2,11}
private def c535 : Certificate 15 105 := .bad {1,2,12}
private def c536 : Certificate 15 105 := .leaf 80
private def c537 : Certificate 15 105 := .bad {3,4,13}
private def c538 : Certificate 15 105 := .bad {3,4,13}
private def c539 : Certificate 15 105 := .split 13 c536 c537 c538
private def c540 : Certificate 15 105 := .bad {1,2,12}
private def c541 : Certificate 15 105 := .split 12 c535 c539 c540
private def c542 : Certificate 15 105 := .bad {0,2,11}
private def c543 : Certificate 15 105 := .split 11 c534 c541 c542
private def c544 : Certificate 15 105 := .bad {1,2,5}
private def c545 : Certificate 15 105 := .split 5 c533 c543 c544
private def c546 : Certificate 15 105 := .split 4 c531 c532 c545
private def c547 : Certificate 15 105 := .bad {1,2,5}
private def c548 : Certificate 15 105 := .bad {1,2,12}
private def c549 : Certificate 15 105 := .bad {1,2,12}
private def c550 : Certificate 15 105 := .bad {3,4,13}
private def c551 : Certificate 15 105 := .leaf 74
private def c552 : Certificate 15 105 := .bad {3,4,13}
private def c553 : Certificate 15 105 := .split 13 c550 c551 c552
private def c554 : Certificate 15 105 := .bad {0,4,11}
private def c555 : Certificate 15 105 := .bad {0,4,11}
private def c556 : Certificate 15 105 := .split 11 c553 c554 c555
private def c557 : Certificate 15 105 := .bad {0,4,11}
private def c558 : Certificate 15 105 := .bad {0,4,11}
private def c559 : Certificate 15 105 := .bad {3,4,13}
private def c560 : Certificate 15 105 := .bad {3,4,13}
private def c561 : Certificate 15 105 := .leaf 101
private def c562 : Certificate 15 105 := .split 13 c559 c560 c561
private def c563 : Certificate 15 105 := .split 11 c557 c558 c562
private def c564 : Certificate 15 105 := .bad {0,4,11}
private def c565 : Certificate 15 105 := .leaf 41
private def c566 : Certificate 15 105 := .bad {3,4,13}
private def c567 : Certificate 15 105 := .bad {3,4,13}
private def c568 : Certificate 15 105 := .split 13 c565 c566 c567
private def c569 : Certificate 15 105 := .bad {0,4,11}
private def c570 : Certificate 15 105 := .split 11 c564 c568 c569
private def c571 : Certificate 15 105 := .split 4 c556 c563 c570
private def c572 : Certificate 15 105 := .split 12 c548 c549 c571
private def c573 : Certificate 15 105 := .bad {1,2,5}
private def c574 : Certificate 15 105 := .split 5 c547 c572 c573
private def c575 : Certificate 15 105 := .bad {0,2,4}
private def c576 : Certificate 15 105 := .bad {0,2,4}
private def c577 : Certificate 15 105 := .bad {0,2,11}
private def c578 : Certificate 15 105 := .leaf 47
private def c579 : Certificate 15 105 := .leaf 26
private def c580 : Certificate 15 105 := .leaf 8
private def c581 : Certificate 15 105 := .split 5 c578 c579 c580
private def c582 : Certificate 15 105 := .bad {3,4,13}
private def c583 : Certificate 15 105 := .bad {3,4,13}
private def c584 : Certificate 15 105 := .split 13 c581 c582 c583
private def c585 : Certificate 15 105 := .bad {1,2,12}
private def c586 : Certificate 15 105 := .bad {1,2,12}
private def c587 : Certificate 15 105 := .split 12 c584 c585 c586
private def c588 : Certificate 15 105 := .bad {0,2,11}
private def c589 : Certificate 15 105 := .split 11 c577 c587 c588
private def c590 : Certificate 15 105 := .split 4 c575 c576 c589
private def c591 : Certificate 15 105 := .split 2 c546 c574 c590
private def c592 : Certificate 15 105 := .bad {0,1,10}
private def c593 : Certificate 15 105 := .split 10 c530 c591 c592
private def c594 : Certificate 15 105 := .split 3 c528 c529 c593
private def c595 : Certificate 15 105 := .split 1 c310 c527 c594
private def c596 : Certificate 15 105 := .bad {0,1,3}
private def c597 : Certificate 15 105 := .bad {0,1,10}
private def c598 : Certificate 15 105 := .bad {0,2,4}
private def c599 : Certificate 15 105 := .bad {0,2,11}
private def c600 : Certificate 15 105 := .leaf 56
private def c601 : Certificate 15 105 := .leaf 83
private def c602 : Certificate 15 105 := .leaf 32
private def c603 : Certificate 15 105 := .split 12 c600 c601 c602
private def c604 : Certificate 15 105 := .bad {3,5,13}
private def c605 : Certificate 15 105 := .bad {3,5,13}
private def c606 : Certificate 15 105 := .split 13 c603 c604 c605
private def c607 : Certificate 15 105 := .bad {0,2,11}
private def c608 : Certificate 15 105 := .split 11 c599 c606 c607
private def c609 : Certificate 15 105 := .bad {1,2,5}
private def c610 : Certificate 15 105 := .bad {1,2,5}
private def c611 : Certificate 15 105 := .split 5 c608 c609 c610
private def c612 : Certificate 15 105 := .bad {0,2,4}
private def c613 : Certificate 15 105 := .split 4 c598 c611 c612
private def c614 : Certificate 15 105 := .bad {0,2,4}
private def c615 : Certificate 15 105 := .bad {1,2,5}
private def c616 : Certificate 15 105 := .bad {0,2,11}
private def c617 : Certificate 15 105 := .bad {0,2,11}
private def c618 : Certificate 15 105 := .bad {1,2,12}
private def c619 : Certificate 15 105 := .bad {1,2,12}
private def c620 : Certificate 15 105 := .bad {3,5,13}
private def c621 : Certificate 15 105 := .bad {3,5,13}
private def c622 : Certificate 15 105 := .leaf 94
private def c623 : Certificate 15 105 := .split 13 c620 c621 c622
private def c624 : Certificate 15 105 := .split 12 c618 c619 c623
private def c625 : Certificate 15 105 := .split 11 c616 c617 c624
private def c626 : Certificate 15 105 := .bad {1,2,5}
private def c627 : Certificate 15 105 := .split 5 c615 c625 c626
private def c628 : Certificate 15 105 := .bad {0,2,4}
private def c629 : Certificate 15 105 := .split 4 c614 c627 c628
private def c630 : Certificate 15 105 := .bad {1,2,5}
private def c631 : Certificate 15 105 := .bad {1,2,5}
private def c632 : Certificate 15 105 := .bad {1,2,12}
private def c633 : Certificate 15 105 := .bad {1,2,12}
private def c634 : Certificate 15 105 := .bad {3,5,13}
private def c635 : Certificate 15 105 := .leaf 60
private def c636 : Certificate 15 105 := .leaf 21
private def c637 : Certificate 15 105 := .leaf 9
private def c638 : Certificate 15 105 := .split 4 c635 c636 c637
private def c639 : Certificate 15 105 := .bad {3,5,13}
private def c640 : Certificate 15 105 := .split 13 c634 c638 c639
private def c641 : Certificate 15 105 := .split 12 c632 c633 c640
private def c642 : Certificate 15 105 := .bad {0,2,11}
private def c643 : Certificate 15 105 := .bad {0,2,11}
private def c644 : Certificate 15 105 := .split 11 c641 c642 c643
private def c645 : Certificate 15 105 := .split 5 c630 c631 c644
private def c646 : Certificate 15 105 := .split 2 c613 c629 c645
private def c647 : Certificate 15 105 := .bad {0,1,10}
private def c648 : Certificate 15 105 := .split 10 c597 c646 c647
private def c649 : Certificate 15 105 := .bad {0,1,3}
private def c650 : Certificate 15 105 := .split 3 c596 c648 c649
private def c651 : Certificate 15 105 := .bad {0,1,3}
private def c652 : Certificate 15 105 := .bad {0,1,10}
private def c653 : Certificate 15 105 := .bad {0,1,10}
private def c654 : Certificate 15 105 := .bad {0,2,4}
private def c655 : Certificate 15 105 := .bad {1,2,5}
private def c656 : Certificate 15 105 := .bad {1,2,5}
private def c657 : Certificate 15 105 := .bad {0,2,11}
private def c658 : Certificate 15 105 := .bad {1,2,12}
private def c659 : Certificate 15 105 := .bad {3,5,13}
private def c660 : Certificate 15 105 := .leaf 79
private def c661 : Certificate 15 105 := .bad {3,5,13}
private def c662 : Certificate 15 105 := .split 13 c659 c660 c661
private def c663 : Certificate 15 105 := .bad {1,2,12}
private def c664 : Certificate 15 105 := .split 12 c658 c662 c663
private def c665 : Certificate 15 105 := .bad {0,2,11}
private def c666 : Certificate 15 105 := .split 11 c657 c664 c665
private def c667 : Certificate 15 105 := .split 5 c655 c656 c666
private def c668 : Certificate 15 105 := .bad {0,2,4}
private def c669 : Certificate 15 105 := .split 4 c654 c667 c668
private def c670 : Certificate 15 105 := .bad {0,2,4}
private def c671 : Certificate 15 105 := .bad {0,2,11}
private def c672 : Certificate 15 105 := .bad {0,2,11}
private def c673 : Certificate 15 105 := .leaf 59
private def c674 : Certificate 15 105 := .bad {3,5,13}
private def c675 : Certificate 15 105 := .bad {3,5,13}
private def c676 : Certificate 15 105 := .split 13 c673 c674 c675
private def c677 : Certificate 15 105 := .bad {1,5,12}
private def c678 : Certificate 15 105 := .bad {1,5,12}
private def c679 : Certificate 15 105 := .split 12 c676 c677 c678
private def c680 : Certificate 15 105 := .bad {1,5,12}
private def c681 : Certificate 15 105 := .bad {1,5,12}
private def c682 : Certificate 15 105 := .bad {3,5,13}
private def c683 : Certificate 15 105 := .bad {3,5,13}
private def c684 : Certificate 15 105 := .leaf 98
private def c685 : Certificate 15 105 := .split 13 c682 c683 c684
private def c686 : Certificate 15 105 := .split 12 c680 c681 c685
private def c687 : Certificate 15 105 := .bad {1,5,12}
private def c688 : Certificate 15 105 := .bad {3,5,13}
private def c689 : Certificate 15 105 := .leaf 38
private def c690 : Certificate 15 105 := .bad {3,5,13}
private def c691 : Certificate 15 105 := .split 13 c688 c689 c690
private def c692 : Certificate 15 105 := .bad {1,5,12}
private def c693 : Certificate 15 105 := .split 12 c687 c691 c692
private def c694 : Certificate 15 105 := .split 5 c679 c686 c693
private def c695 : Certificate 15 105 := .split 11 c671 c672 c694
private def c696 : Certificate 15 105 := .bad {0,2,4}
private def c697 : Certificate 15 105 := .split 4 c670 c695 c696
private def c698 : Certificate 15 105 := .bad {1,2,5}
private def c699 : Certificate 15 105 := .bad {1,2,5}
private def c700 : Certificate 15 105 := .bad {1,2,12}
private def c701 : Certificate 15 105 := .bad {3,5,13}
private def c702 : Certificate 15 105 := .leaf 62
private def c703 : Certificate 15 105 := .leaf 23
private def c704 : Certificate 15 105 := .leaf 11
private def c705 : Certificate 15 105 := .split 4 c702 c703 c704
private def c706 : Certificate 15 105 := .bad {3,5,13}
private def c707 : Certificate 15 105 := .split 13 c701 c705 c706
private def c708 : Certificate 15 105 := .bad {1,2,12}
private def c709 : Certificate 15 105 := .split 12 c700 c707 c708
private def c710 : Certificate 15 105 := .bad {0,2,11}
private def c711 : Certificate 15 105 := .bad {0,2,11}
private def c712 : Certificate 15 105 := .split 11 c709 c710 c711
private def c713 : Certificate 15 105 := .split 5 c698 c699 c712
private def c714 : Certificate 15 105 := .split 2 c669 c697 c713
private def c715 : Certificate 15 105 := .split 10 c652 c653 c714
private def c716 : Certificate 15 105 := .bad {0,1,3}
private def c717 : Certificate 15 105 := .split 3 c651 c715 c716
private def c718 : Certificate 15 105 := .bad {0,2,4}
private def c719 : Certificate 15 105 := .bad {1,2,5}
private def c720 : Certificate 15 105 := .bad {0,2,11}
private def c721 : Certificate 15 105 := .bad {1,2,12}
private def c722 : Certificate 15 105 := .bad {4,5,13}
private def c723 : Certificate 15 105 := .bad {4,5,13}
private def c724 : Certificate 15 105 := .leaf 87
private def c725 : Certificate 15 105 := .leaf 88
private def c726 : Certificate 15 105 := .leaf 89
private def c727 : Certificate 15 105 := .split 3 c724 c725 c726
private def c728 : Certificate 15 105 := .split 13 c722 c723 c727
private def c729 : Certificate 15 105 := .bad {1,2,12}
private def c730 : Certificate 15 105 := .split 12 c721 c728 c729
private def c731 : Certificate 15 105 := .bad {0,2,11}
private def c732 : Certificate 15 105 := .split 11 c720 c730 c731
private def c733 : Certificate 15 105 := .bad {1,2,5}
private def c734 : Certificate 15 105 := .split 5 c719 c732 c733
private def c735 : Certificate 15 105 := .bad {0,2,4}
private def c736 : Certificate 15 105 := .split 4 c718 c734 c735
private def c737 : Certificate 15 105 := .bad {0,2,4}
private def c738 : Certificate 15 105 := .bad {1,2,5}
private def c739 : Certificate 15 105 := .bad {0,2,11}
private def c740 : Certificate 15 105 := .bad {0,2,11}
private def c741 : Certificate 15 105 := .bad {1,2,12}
private def c742 : Certificate 15 105 := .bad {1,2,12}
private def c743 : Certificate 15 105 := .bad {4,5,13}
private def c744 : Certificate 15 105 := .bad {4,5,13}
private def c745 : Certificate 15 105 := .leaf 102
private def c746 : Certificate 15 105 := .leaf 103
private def c747 : Certificate 15 105 := .leaf 104
private def c748 : Certificate 15 105 := .split 3 c745 c746 c747
private def c749 : Certificate 15 105 := .split 13 c743 c744 c748
private def c750 : Certificate 15 105 := .split 12 c741 c742 c749
private def c751 : Certificate 15 105 := .split 11 c739 c740 c750
private def c752 : Certificate 15 105 := .bad {1,2,5}
private def c753 : Certificate 15 105 := .split 5 c738 c751 c752
private def c754 : Certificate 15 105 := .bad {0,2,4}
private def c755 : Certificate 15 105 := .split 4 c737 c753 c754
private def c756 : Certificate 15 105 := .leaf 51
private def c757 : Certificate 15 105 := .leaf 66
private def c758 : Certificate 15 105 := .leaf 27
private def c759 : Certificate 15 105 := .split 13 c756 c757 c758
private def c760 : Certificate 15 105 := .bad {3,4,5}
private def c761 : Certificate 15 105 := .bad {3,4,5}
private def c762 : Certificate 15 105 := .split 5 c759 c760 c761
private def c763 : Certificate 15 105 := .bad {3,4,5}
private def c764 : Certificate 15 105 := .bad {3,4,13}
private def c765 : Certificate 15 105 := .bad {3,4,13}
private def c766 : Certificate 15 105 := .leaf 42
private def c767 : Certificate 15 105 := .split 13 c764 c765 c766
private def c768 : Certificate 15 105 := .bad {3,4,5}
private def c769 : Certificate 15 105 := .split 5 c763 c767 c768
private def c770 : Certificate 15 105 := .bad {3,4,5}
private def c771 : Certificate 15 105 := .bad {3,4,5}
private def c772 : Certificate 15 105 := .bad {3,4,13}
private def c773 : Certificate 15 105 := .bad {3,4,13}
private def c774 : Certificate 15 105 := .leaf 3
private def c775 : Certificate 15 105 := .split 13 c772 c773 c774
private def c776 : Certificate 15 105 := .split 5 c770 c771 c775
private def c777 : Certificate 15 105 := .split 4 c762 c769 c776
private def c778 : Certificate 15 105 := .bad {3,4,5}
private def c779 : Certificate 15 105 := .bad {3,4,5}
private def c780 : Certificate 15 105 := .bad {3,4,13}
private def c781 : Certificate 15 105 := .leaf 61
private def c782 : Certificate 15 105 := .bad {3,4,13}
private def c783 : Certificate 15 105 := .split 13 c780 c781 c782
private def c784 : Certificate 15 105 := .split 5 c778 c779 c783
private def c785 : Certificate 15 105 := .leaf 50
private def c786 : Certificate 15 105 := .bad {3,5,13}
private def c787 : Certificate 15 105 := .bad {3,5,13}
private def c788 : Certificate 15 105 := .split 13 c785 c786 c787
private def c789 : Certificate 15 105 := .bad {3,5,13}
private def c790 : Certificate 15 105 := .bad {3,5,13}
private def c791 : Certificate 15 105 := .leaf 43
private def c792 : Certificate 15 105 := .split 13 c789 c790 c791
private def c793 : Certificate 15 105 := .bad {3,5,13}
private def c794 : Certificate 15 105 := .leaf 22
private def c795 : Certificate 15 105 := .bad {3,5,13}
private def c796 : Certificate 15 105 := .split 13 c793 c794 c795
private def c797 : Certificate 15 105 := .split 5 c788 c792 c796
private def c798 : Certificate 15 105 := .bad {3,4,5}
private def c799 : Certificate 15 105 := .bad {3,4,5}
private def c800 : Certificate 15 105 := .bad {3,4,13}
private def c801 : Certificate 15 105 := .leaf 10
private def c802 : Certificate 15 105 := .bad {3,4,13}
private def c803 : Certificate 15 105 := .split 13 c800 c801 c802
private def c804 : Certificate 15 105 := .split 5 c798 c799 c803
private def c805 : Certificate 15 105 := .split 4 c784 c797 c804
private def c806 : Certificate 15 105 := .bad {3,4,5}
private def c807 : Certificate 15 105 := .bad {3,4,13}
private def c808 : Certificate 15 105 := .leaf 65
private def c809 : Certificate 15 105 := .bad {3,4,13}
private def c810 : Certificate 15 105 := .split 13 c807 c808 c809
private def c811 : Certificate 15 105 := .bad {3,4,5}
private def c812 : Certificate 15 105 := .split 5 c806 c810 c811
private def c813 : Certificate 15 105 := .bad {3,4,5}
private def c814 : Certificate 15 105 := .bad {3,4,13}
private def c815 : Certificate 15 105 := .bad {3,4,13}
private def c816 : Certificate 15 105 := .leaf 44
private def c817 : Certificate 15 105 := .split 13 c814 c815 c816
private def c818 : Certificate 15 105 := .bad {3,4,5}
private def c819 : Certificate 15 105 := .split 5 c813 c817 c818
private def c820 : Certificate 15 105 := .leaf 46
private def c821 : Certificate 15 105 := .leaf 25
private def c822 : Certificate 15 105 := .leaf 7
private def c823 : Certificate 15 105 := .split 5 c820 c821 c822
private def c824 : Certificate 15 105 := .bad {3,4,13}
private def c825 : Certificate 15 105 := .bad {3,4,13}
private def c826 : Certificate 15 105 := .split 13 c823 c824 c825
private def c827 : Certificate 15 105 := .split 4 c812 c819 c826
private def c828 : Certificate 15 105 := .split 3 c777 c805 c827
private def c829 : Certificate 15 105 := .bad {1,2,12}
private def c830 : Certificate 15 105 := .bad {1,2,12}
private def c831 : Certificate 15 105 := .split 12 c828 c829 c830
private def c832 : Certificate 15 105 := .bad {0,2,11}
private def c833 : Certificate 15 105 := .bad {0,2,11}
private def c834 : Certificate 15 105 := .split 11 c831 c832 c833
private def c835 : Certificate 15 105 := .split 2 c736 c755 c834
private def c836 : Certificate 15 105 := .bad {0,1,10}
private def c837 : Certificate 15 105 := .bad {0,1,10}
private def c838 : Certificate 15 105 := .split 10 c835 c836 c837
private def c839 : Certificate 15 105 := .split 1 c650 c717 c838
private def c840 : Certificate 15 105 := .split 0 c243 c595 c839

def SixAnchor1Certificate : Certificate 15 105 := c840

private def p840 : Fin 15 → Option (Fin 3) := fun _ => none
private def p243 : Fin 15 → Option (Fin 3) := Function.update p840 0 (some 0)
private def p120 : Fin 15 → Option (Fin 3) := Function.update p243 1 (some 0)
private def p117 : Fin 15 → Option (Fin 3) := Function.update p120 3 (some 0)
private def p78 : Fin 15 → Option (Fin 3) := Function.update p117 2 (some 0)
private def p75 : Fin 15 → Option (Fin 3) := Function.update p78 4 (some 0)
private def p72 : Fin 15 → Option (Fin 3) := Function.update p75 5 (some 0)
private def p21 : Fin 15 → Option (Fin 3) := Function.update p72 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkCertificateUsing sixRows domain allow p21 c21 = true := by
  decide +kernel

private def p43 : Fin 15 → Option (Fin 3) := Function.update p72 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkCertificateUsing sixRows domain allow p43 c43 = true := by
  decide +kernel

private def p71 : Fin 15 → Option (Fin 3) := Function.update p72 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked71 : checkCertificateUsing sixRows domain allow p71 c71 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked72 : checkCertificateUsing sixRows domain allow p72 c72 = true := by
  change (checkCertificateUsing sixRows domain allow p21 c21 && checkCertificateUsing sixRows domain allow p43 c43 && checkCertificateUsing sixRows domain allow p71 c71) = true
  simp only [checked21, checked43, checked71] <;> rfl

private def p73 : Fin 15 → Option (Fin 3) := Function.update p75 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked73 : checkCertificateUsing sixRows domain allow p73 c73 = true := by
  decide +kernel

private def p74 : Fin 15 → Option (Fin 3) := Function.update p75 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked74 : checkCertificateUsing sixRows domain allow p74 c74 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked75 : checkCertificateUsing sixRows domain allow p75 c75 = true := by
  change (checkCertificateUsing sixRows domain allow p72 c72 && checkCertificateUsing sixRows domain allow p73 c73 && checkCertificateUsing sixRows domain allow p74 c74) = true
  simp only [checked72, checked73, checked74] <;> rfl

private def p76 : Fin 15 → Option (Fin 3) := Function.update p78 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked76 : checkCertificateUsing sixRows domain allow p76 c76 = true := by
  decide +kernel

private def p77 : Fin 15 → Option (Fin 3) := Function.update p78 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked77 : checkCertificateUsing sixRows domain allow p77 c77 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked78 : checkCertificateUsing sixRows domain allow p78 c78 = true := by
  change (checkCertificateUsing sixRows domain allow p75 c75 && checkCertificateUsing sixRows domain allow p76 c76 && checkCertificateUsing sixRows domain allow p77 c77) = true
  simp only [checked75, checked76, checked77] <;> rfl

private def p97 : Fin 15 → Option (Fin 3) := Function.update p117 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked97 : checkCertificateUsing sixRows domain allow p97 c97 = true := by
  decide +kernel

private def p116 : Fin 15 → Option (Fin 3) := Function.update p117 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked116 : checkCertificateUsing sixRows domain allow p116 c116 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked117 : checkCertificateUsing sixRows domain allow p117 c117 = true := by
  change (checkCertificateUsing sixRows domain allow p78 c78 && checkCertificateUsing sixRows domain allow p97 c97 && checkCertificateUsing sixRows domain allow p116 c116) = true
  simp only [checked78, checked97, checked116] <;> rfl

private def p118 : Fin 15 → Option (Fin 3) := Function.update p120 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked118 : checkCertificateUsing sixRows domain allow p118 c118 = true := by
  decide +kernel

private def p119 : Fin 15 → Option (Fin 3) := Function.update p120 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked119 : checkCertificateUsing sixRows domain allow p119 c119 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked120 : checkCertificateUsing sixRows domain allow p120 c120 = true := by
  change (checkCertificateUsing sixRows domain allow p117 c117 && checkCertificateUsing sixRows domain allow p118 c118 && checkCertificateUsing sixRows domain allow p119 c119) = true
  simp only [checked117, checked118, checked119] <;> rfl

private def p187 : Fin 15 → Option (Fin 3) := Function.update p243 1 (some 1)
private def p121 : Fin 15 → Option (Fin 3) := Function.update p187 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked121 : checkCertificateUsing sixRows domain allow p121 c121 = true := by
  decide +kernel

private def p185 : Fin 15 → Option (Fin 3) := Function.update p187 3 (some 1)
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
private def p139 : Fin 15 → Option (Fin 3) := Function.update p184 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked139 : checkCertificateUsing sixRows domain allow p139 c139 = true := by
  decide +kernel

private def p167 : Fin 15 → Option (Fin 3) := Function.update p184 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked167 : checkCertificateUsing sixRows domain allow p167 c167 = true := by
  decide +kernel

private def p183 : Fin 15 → Option (Fin 3) := Function.update p184 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked183 : checkCertificateUsing sixRows domain allow p183 c183 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked184 : checkCertificateUsing sixRows domain allow p184 c184 = true := by
  change (checkCertificateUsing sixRows domain allow p139 c139 && checkCertificateUsing sixRows domain allow p167 c167 && checkCertificateUsing sixRows domain allow p183 c183) = true
  simp only [checked139, checked167, checked183] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked185 : checkCertificateUsing sixRows domain allow p185 c185 = true := by
  change (checkCertificateUsing sixRows domain allow p122 c122 && checkCertificateUsing sixRows domain allow p123 c123 && checkCertificateUsing sixRows domain allow p184 c184) = true
  simp only [checked122, checked123, checked184] <;> rfl

private def p186 : Fin 15 → Option (Fin 3) := Function.update p187 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked186 : checkCertificateUsing sixRows domain allow p186 c186 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked187 : checkCertificateUsing sixRows domain allow p187 c187 = true := by
  change (checkCertificateUsing sixRows domain allow p121 c121 && checkCertificateUsing sixRows domain allow p185 c185 && checkCertificateUsing sixRows domain allow p186 c186) = true
  simp only [checked121, checked185, checked186] <;> rfl

private def p242 : Fin 15 → Option (Fin 3) := Function.update p243 1 (some 2)
private def p188 : Fin 15 → Option (Fin 3) := Function.update p242 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked188 : checkCertificateUsing sixRows domain allow p188 c188 = true := by
  decide +kernel

private def p189 : Fin 15 → Option (Fin 3) := Function.update p242 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked189 : checkCertificateUsing sixRows domain allow p189 c189 = true := by
  decide +kernel

private def p241 : Fin 15 → Option (Fin 3) := Function.update p242 3 (some 2)
private def p190 : Fin 15 → Option (Fin 3) := Function.update p241 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked190 : checkCertificateUsing sixRows domain allow p190 c190 = true := by
  decide +kernel

private def p191 : Fin 15 → Option (Fin 3) := Function.update p241 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked191 : checkCertificateUsing sixRows domain allow p191 c191 = true := by
  decide +kernel

private def p240 : Fin 15 → Option (Fin 3) := Function.update p241 10 (some 2)
private def p207 : Fin 15 → Option (Fin 3) := Function.update p240 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked207 : checkCertificateUsing sixRows domain allow p207 c207 = true := by
  decide +kernel

private def p223 : Fin 15 → Option (Fin 3) := Function.update p240 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked223 : checkCertificateUsing sixRows domain allow p223 c223 = true := by
  decide +kernel

private def p239 : Fin 15 → Option (Fin 3) := Function.update p240 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked239 : checkCertificateUsing sixRows domain allow p239 c239 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked240 : checkCertificateUsing sixRows domain allow p240 c240 = true := by
  change (checkCertificateUsing sixRows domain allow p207 c207 && checkCertificateUsing sixRows domain allow p223 c223 && checkCertificateUsing sixRows domain allow p239 c239) = true
  simp only [checked207, checked223, checked239] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked241 : checkCertificateUsing sixRows domain allow p241 c241 = true := by
  change (checkCertificateUsing sixRows domain allow p190 c190 && checkCertificateUsing sixRows domain allow p191 c191 && checkCertificateUsing sixRows domain allow p240 c240) = true
  simp only [checked190, checked191, checked240] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked242 : checkCertificateUsing sixRows domain allow p242 c242 = true := by
  change (checkCertificateUsing sixRows domain allow p188 c188 && checkCertificateUsing sixRows domain allow p189 c189 && checkCertificateUsing sixRows domain allow p241 c241) = true
  simp only [checked188, checked189, checked241] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked243 : checkCertificateUsing sixRows domain allow p243 c243 = true := by
  change (checkCertificateUsing sixRows domain allow p120 c120 && checkCertificateUsing sixRows domain allow p187 c187 && checkCertificateUsing sixRows domain allow p242 c242) = true
  simp only [checked120, checked187, checked242] <;> rfl

private def p595 : Fin 15 → Option (Fin 3) := Function.update p840 0 (some 1)
private def p310 : Fin 15 → Option (Fin 3) := Function.update p595 1 (some 0)
private def p244 : Fin 15 → Option (Fin 3) := Function.update p310 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked244 : checkCertificateUsing sixRows domain allow p244 c244 = true := by
  decide +kernel

private def p245 : Fin 15 → Option (Fin 3) := Function.update p310 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked245 : checkCertificateUsing sixRows domain allow p245 c245 = true := by
  decide +kernel

private def p309 : Fin 15 → Option (Fin 3) := Function.update p310 3 (some 2)
private def p246 : Fin 15 → Option (Fin 3) := Function.update p309 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked246 : checkCertificateUsing sixRows domain allow p246 c246 = true := by
  decide +kernel

private def p307 : Fin 15 → Option (Fin 3) := Function.update p309 10 (some 1)
private def p262 : Fin 15 → Option (Fin 3) := Function.update p307 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked262 : checkCertificateUsing sixRows domain allow p262 c262 = true := by
  decide +kernel

private def p290 : Fin 15 → Option (Fin 3) := Function.update p307 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked290 : checkCertificateUsing sixRows domain allow p290 c290 = true := by
  decide +kernel

private def p306 : Fin 15 → Option (Fin 3) := Function.update p307 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked306 : checkCertificateUsing sixRows domain allow p306 c306 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked307 : checkCertificateUsing sixRows domain allow p307 c307 = true := by
  change (checkCertificateUsing sixRows domain allow p262 c262 && checkCertificateUsing sixRows domain allow p290 c290 && checkCertificateUsing sixRows domain allow p306 c306) = true
  simp only [checked262, checked290, checked306] <;> rfl

private def p308 : Fin 15 → Option (Fin 3) := Function.update p309 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked308 : checkCertificateUsing sixRows domain allow p308 c308 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked309 : checkCertificateUsing sixRows domain allow p309 c309 = true := by
  change (checkCertificateUsing sixRows domain allow p246 c246 && checkCertificateUsing sixRows domain allow p307 c307 && checkCertificateUsing sixRows domain allow p308 c308) = true
  simp only [checked246, checked307, checked308] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked310 : checkCertificateUsing sixRows domain allow p310 c310 = true := by
  change (checkCertificateUsing sixRows domain allow p244 c244 && checkCertificateUsing sixRows domain allow p245 c245 && checkCertificateUsing sixRows domain allow p309 c309) = true
  simp only [checked244, checked245, checked309] <;> rfl

private def p527 : Fin 15 → Option (Fin 3) := Function.update p595 1 (some 1)
private def p344 : Fin 15 → Option (Fin 3) := Function.update p527 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked344 : checkCertificateUsing sixRows domain allow p344 c344 = true := by
  decide +kernel

private def p492 : Fin 15 → Option (Fin 3) := Function.update p527 2 (some 1)
private def p387 : Fin 15 → Option (Fin 3) := Function.update p492 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked387 : checkCertificateUsing sixRows domain allow p387 c387 = true := by
  decide +kernel

private def p442 : Fin 15 → Option (Fin 3) := Function.update p492 3 (some 1)
private def p388 : Fin 15 → Option (Fin 3) := Function.update p442 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked388 : checkCertificateUsing sixRows domain allow p388 c388 = true := by
  decide +kernel

private def p389 : Fin 15 → Option (Fin 3) := Function.update p442 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked389 : checkCertificateUsing sixRows domain allow p389 c389 = true := by
  decide +kernel

private def p441 : Fin 15 → Option (Fin 3) := Function.update p442 10 (some 2)
private def p402 : Fin 15 → Option (Fin 3) := Function.update p441 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked402 : checkCertificateUsing sixRows domain allow p402 c402 = true := by
  decide +kernel

private def p427 : Fin 15 → Option (Fin 3) := Function.update p441 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked427 : checkCertificateUsing sixRows domain allow p427 c427 = true := by
  decide +kernel

private def p440 : Fin 15 → Option (Fin 3) := Function.update p441 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked440 : checkCertificateUsing sixRows domain allow p440 c440 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked441 : checkCertificateUsing sixRows domain allow p441 c441 = true := by
  change (checkCertificateUsing sixRows domain allow p402 c402 && checkCertificateUsing sixRows domain allow p427 c427 && checkCertificateUsing sixRows domain allow p440 c440) = true
  simp only [checked402, checked427, checked440] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked442 : checkCertificateUsing sixRows domain allow p442 c442 = true := by
  change (checkCertificateUsing sixRows domain allow p388 c388 && checkCertificateUsing sixRows domain allow p389 c389 && checkCertificateUsing sixRows domain allow p441 c441) = true
  simp only [checked388, checked389, checked441] <;> rfl

private def p491 : Fin 15 → Option (Fin 3) := Function.update p492 3 (some 2)
private def p443 : Fin 15 → Option (Fin 3) := Function.update p491 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked443 : checkCertificateUsing sixRows domain allow p443 c443 = true := by
  decide +kernel

private def p489 : Fin 15 → Option (Fin 3) := Function.update p491 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked489 : checkCertificateUsing sixRows domain allow p489 c489 = true := by
  decide +kernel

private def p490 : Fin 15 → Option (Fin 3) := Function.update p491 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked490 : checkCertificateUsing sixRows domain allow p490 c490 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked491 : checkCertificateUsing sixRows domain allow p491 c491 = true := by
  change (checkCertificateUsing sixRows domain allow p443 c443 && checkCertificateUsing sixRows domain allow p489 c489 && checkCertificateUsing sixRows domain allow p490 c490) = true
  simp only [checked443, checked489, checked490] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked492 : checkCertificateUsing sixRows domain allow p492 c492 = true := by
  change (checkCertificateUsing sixRows domain allow p387 c387 && checkCertificateUsing sixRows domain allow p442 c442 && checkCertificateUsing sixRows domain allow p491 c491) = true
  simp only [checked387, checked442, checked491] <;> rfl

private def p526 : Fin 15 → Option (Fin 3) := Function.update p527 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked526 : checkCertificateUsing sixRows domain allow p526 c526 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked527 : checkCertificateUsing sixRows domain allow p527 c527 = true := by
  change (checkCertificateUsing sixRows domain allow p344 c344 && checkCertificateUsing sixRows domain allow p492 c492 && checkCertificateUsing sixRows domain allow p526 c526) = true
  simp only [checked344, checked492, checked526] <;> rfl

private def p594 : Fin 15 → Option (Fin 3) := Function.update p595 1 (some 2)
private def p528 : Fin 15 → Option (Fin 3) := Function.update p594 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked528 : checkCertificateUsing sixRows domain allow p528 c528 = true := by
  decide +kernel

private def p529 : Fin 15 → Option (Fin 3) := Function.update p594 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked529 : checkCertificateUsing sixRows domain allow p529 c529 = true := by
  decide +kernel

private def p593 : Fin 15 → Option (Fin 3) := Function.update p594 3 (some 2)
private def p530 : Fin 15 → Option (Fin 3) := Function.update p593 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked530 : checkCertificateUsing sixRows domain allow p530 c530 = true := by
  decide +kernel

private def p591 : Fin 15 → Option (Fin 3) := Function.update p593 10 (some 1)
private def p546 : Fin 15 → Option (Fin 3) := Function.update p591 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked546 : checkCertificateUsing sixRows domain allow p546 c546 = true := by
  decide +kernel

private def p574 : Fin 15 → Option (Fin 3) := Function.update p591 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked574 : checkCertificateUsing sixRows domain allow p574 c574 = true := by
  decide +kernel

private def p590 : Fin 15 → Option (Fin 3) := Function.update p591 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked590 : checkCertificateUsing sixRows domain allow p590 c590 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked591 : checkCertificateUsing sixRows domain allow p591 c591 = true := by
  change (checkCertificateUsing sixRows domain allow p546 c546 && checkCertificateUsing sixRows domain allow p574 c574 && checkCertificateUsing sixRows domain allow p590 c590) = true
  simp only [checked546, checked574, checked590] <;> rfl

private def p592 : Fin 15 → Option (Fin 3) := Function.update p593 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked592 : checkCertificateUsing sixRows domain allow p592 c592 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked593 : checkCertificateUsing sixRows domain allow p593 c593 = true := by
  change (checkCertificateUsing sixRows domain allow p530 c530 && checkCertificateUsing sixRows domain allow p591 c591 && checkCertificateUsing sixRows domain allow p592 c592) = true
  simp only [checked530, checked591, checked592] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked594 : checkCertificateUsing sixRows domain allow p594 c594 = true := by
  change (checkCertificateUsing sixRows domain allow p528 c528 && checkCertificateUsing sixRows domain allow p529 c529 && checkCertificateUsing sixRows domain allow p593 c593) = true
  simp only [checked528, checked529, checked593] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked595 : checkCertificateUsing sixRows domain allow p595 c595 = true := by
  change (checkCertificateUsing sixRows domain allow p310 c310 && checkCertificateUsing sixRows domain allow p527 c527 && checkCertificateUsing sixRows domain allow p594 c594) = true
  simp only [checked310, checked527, checked594] <;> rfl

private def p839 : Fin 15 → Option (Fin 3) := Function.update p840 0 (some 2)
private def p650 : Fin 15 → Option (Fin 3) := Function.update p839 1 (some 0)
private def p596 : Fin 15 → Option (Fin 3) := Function.update p650 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked596 : checkCertificateUsing sixRows domain allow p596 c596 = true := by
  decide +kernel

private def p648 : Fin 15 → Option (Fin 3) := Function.update p650 3 (some 1)
private def p597 : Fin 15 → Option (Fin 3) := Function.update p648 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked597 : checkCertificateUsing sixRows domain allow p597 c597 = true := by
  decide +kernel

private def p646 : Fin 15 → Option (Fin 3) := Function.update p648 10 (some 1)
private def p613 : Fin 15 → Option (Fin 3) := Function.update p646 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked613 : checkCertificateUsing sixRows domain allow p613 c613 = true := by
  decide +kernel

private def p629 : Fin 15 → Option (Fin 3) := Function.update p646 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked629 : checkCertificateUsing sixRows domain allow p629 c629 = true := by
  decide +kernel

private def p645 : Fin 15 → Option (Fin 3) := Function.update p646 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked645 : checkCertificateUsing sixRows domain allow p645 c645 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked646 : checkCertificateUsing sixRows domain allow p646 c646 = true := by
  change (checkCertificateUsing sixRows domain allow p613 c613 && checkCertificateUsing sixRows domain allow p629 c629 && checkCertificateUsing sixRows domain allow p645 c645) = true
  simp only [checked613, checked629, checked645] <;> rfl

private def p647 : Fin 15 → Option (Fin 3) := Function.update p648 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked647 : checkCertificateUsing sixRows domain allow p647 c647 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked648 : checkCertificateUsing sixRows domain allow p648 c648 = true := by
  change (checkCertificateUsing sixRows domain allow p597 c597 && checkCertificateUsing sixRows domain allow p646 c646 && checkCertificateUsing sixRows domain allow p647 c647) = true
  simp only [checked597, checked646, checked647] <;> rfl

private def p649 : Fin 15 → Option (Fin 3) := Function.update p650 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked649 : checkCertificateUsing sixRows domain allow p649 c649 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked650 : checkCertificateUsing sixRows domain allow p650 c650 = true := by
  change (checkCertificateUsing sixRows domain allow p596 c596 && checkCertificateUsing sixRows domain allow p648 c648 && checkCertificateUsing sixRows domain allow p649 c649) = true
  simp only [checked596, checked648, checked649] <;> rfl

private def p717 : Fin 15 → Option (Fin 3) := Function.update p839 1 (some 1)
private def p651 : Fin 15 → Option (Fin 3) := Function.update p717 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked651 : checkCertificateUsing sixRows domain allow p651 c651 = true := by
  decide +kernel

private def p715 : Fin 15 → Option (Fin 3) := Function.update p717 3 (some 1)
private def p652 : Fin 15 → Option (Fin 3) := Function.update p715 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked652 : checkCertificateUsing sixRows domain allow p652 c652 = true := by
  decide +kernel

private def p653 : Fin 15 → Option (Fin 3) := Function.update p715 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked653 : checkCertificateUsing sixRows domain allow p653 c653 = true := by
  decide +kernel

private def p714 : Fin 15 → Option (Fin 3) := Function.update p715 10 (some 2)
private def p669 : Fin 15 → Option (Fin 3) := Function.update p714 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked669 : checkCertificateUsing sixRows domain allow p669 c669 = true := by
  decide +kernel

private def p697 : Fin 15 → Option (Fin 3) := Function.update p714 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked697 : checkCertificateUsing sixRows domain allow p697 c697 = true := by
  decide +kernel

private def p713 : Fin 15 → Option (Fin 3) := Function.update p714 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked713 : checkCertificateUsing sixRows domain allow p713 c713 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked714 : checkCertificateUsing sixRows domain allow p714 c714 = true := by
  change (checkCertificateUsing sixRows domain allow p669 c669 && checkCertificateUsing sixRows domain allow p697 c697 && checkCertificateUsing sixRows domain allow p713 c713) = true
  simp only [checked669, checked697, checked713] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked715 : checkCertificateUsing sixRows domain allow p715 c715 = true := by
  change (checkCertificateUsing sixRows domain allow p652 c652 && checkCertificateUsing sixRows domain allow p653 c653 && checkCertificateUsing sixRows domain allow p714 c714) = true
  simp only [checked652, checked653, checked714] <;> rfl

private def p716 : Fin 15 → Option (Fin 3) := Function.update p717 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked716 : checkCertificateUsing sixRows domain allow p716 c716 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked717 : checkCertificateUsing sixRows domain allow p717 c717 = true := by
  change (checkCertificateUsing sixRows domain allow p651 c651 && checkCertificateUsing sixRows domain allow p715 c715 && checkCertificateUsing sixRows domain allow p716 c716) = true
  simp only [checked651, checked715, checked716] <;> rfl

private def p838 : Fin 15 → Option (Fin 3) := Function.update p839 1 (some 2)
private def p835 : Fin 15 → Option (Fin 3) := Function.update p838 10 (some 0)
private def p736 : Fin 15 → Option (Fin 3) := Function.update p835 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked736 : checkCertificateUsing sixRows domain allow p736 c736 = true := by
  decide +kernel

private def p755 : Fin 15 → Option (Fin 3) := Function.update p835 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked755 : checkCertificateUsing sixRows domain allow p755 c755 = true := by
  decide +kernel

private def p834 : Fin 15 → Option (Fin 3) := Function.update p835 2 (some 2)
private def p831 : Fin 15 → Option (Fin 3) := Function.update p834 11 (some 0)
private def p828 : Fin 15 → Option (Fin 3) := Function.update p831 12 (some 0)
private def p777 : Fin 15 → Option (Fin 3) := Function.update p828 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked777 : checkCertificateUsing sixRows domain allow p777 c777 = true := by
  decide +kernel

private def p805 : Fin 15 → Option (Fin 3) := Function.update p828 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked805 : checkCertificateUsing sixRows domain allow p805 c805 = true := by
  decide +kernel

private def p827 : Fin 15 → Option (Fin 3) := Function.update p828 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked827 : checkCertificateUsing sixRows domain allow p827 c827 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked828 : checkCertificateUsing sixRows domain allow p828 c828 = true := by
  change (checkCertificateUsing sixRows domain allow p777 c777 && checkCertificateUsing sixRows domain allow p805 c805 && checkCertificateUsing sixRows domain allow p827 c827) = true
  simp only [checked777, checked805, checked827] <;> rfl

private def p829 : Fin 15 → Option (Fin 3) := Function.update p831 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked829 : checkCertificateUsing sixRows domain allow p829 c829 = true := by
  decide +kernel

private def p830 : Fin 15 → Option (Fin 3) := Function.update p831 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked830 : checkCertificateUsing sixRows domain allow p830 c830 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked831 : checkCertificateUsing sixRows domain allow p831 c831 = true := by
  change (checkCertificateUsing sixRows domain allow p828 c828 && checkCertificateUsing sixRows domain allow p829 c829 && checkCertificateUsing sixRows domain allow p830 c830) = true
  simp only [checked828, checked829, checked830] <;> rfl

private def p832 : Fin 15 → Option (Fin 3) := Function.update p834 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked832 : checkCertificateUsing sixRows domain allow p832 c832 = true := by
  decide +kernel

private def p833 : Fin 15 → Option (Fin 3) := Function.update p834 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked833 : checkCertificateUsing sixRows domain allow p833 c833 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked834 : checkCertificateUsing sixRows domain allow p834 c834 = true := by
  change (checkCertificateUsing sixRows domain allow p831 c831 && checkCertificateUsing sixRows domain allow p832 c832 && checkCertificateUsing sixRows domain allow p833 c833) = true
  simp only [checked831, checked832, checked833] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked835 : checkCertificateUsing sixRows domain allow p835 c835 = true := by
  change (checkCertificateUsing sixRows domain allow p736 c736 && checkCertificateUsing sixRows domain allow p755 c755 && checkCertificateUsing sixRows domain allow p834 c834) = true
  simp only [checked736, checked755, checked834] <;> rfl

private def p836 : Fin 15 → Option (Fin 3) := Function.update p838 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked836 : checkCertificateUsing sixRows domain allow p836 c836 = true := by
  decide +kernel

private def p837 : Fin 15 → Option (Fin 3) := Function.update p838 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked837 : checkCertificateUsing sixRows domain allow p837 c837 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked838 : checkCertificateUsing sixRows domain allow p838 c838 = true := by
  change (checkCertificateUsing sixRows domain allow p835 c835 && checkCertificateUsing sixRows domain allow p836 c836 && checkCertificateUsing sixRows domain allow p837 c837) = true
  simp only [checked835, checked836, checked837] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked839 : checkCertificateUsing sixRows domain allow p839 c839 = true := by
  change (checkCertificateUsing sixRows domain allow p650 c650 && checkCertificateUsing sixRows domain allow p717 c717 && checkCertificateUsing sixRows domain allow p838 c838) = true
  simp only [checked650, checked717, checked838] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked840 : checkCertificateUsing sixRows domain allow p840 c840 = true := by
  change (checkCertificateUsing sixRows domain allow p243 c243 && checkCertificateUsing sixRows domain allow p595 c595 && checkCertificateUsing sixRows domain allow p839 c839) = true
  simp only [checked243, checked595, checked839] <;> rfl

theorem SixAnchor1_checked :
    checkCertificate sixRows {0,1,2,3,4,5,10,11,12,13} SixAnchor1Constraints
      (fun _ => none) SixAnchor1Certificate = true := by
  rw [SixAnchor1Constraints, checkCertificate_triples]
  exact checked840

end LinearQuartets
