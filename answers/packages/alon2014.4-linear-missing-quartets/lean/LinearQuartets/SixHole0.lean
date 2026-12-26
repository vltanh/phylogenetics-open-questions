module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {1,2,3,4,5,6,7,8,9,10,11,12,13,14}
@[expose] def SixHole0Constraints : Finset (Finset (Fin 15)) := triples ({1,2,3,4,5,6,7,8,9,10,11,12,13,14} : Finset (Fin 15))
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
private def c25 : Certificate 15 105 := .bad {2,7,11}
private def c26 : Certificate 15 105 := .bad {2,7,11}
private def c27 : Certificate 15 105 := .split 11 c24 c25 c26
private def c28 : Certificate 15 105 := .bad {6,7,8}
private def c29 : Certificate 15 105 := .bad {6,7,8}
private def c30 : Certificate 15 105 := .split 8 c27 c28 c29
private def c31 : Certificate 15 105 := .bad {6,7,8}
private def c32 : Certificate 15 105 := .bad {6,7,9}
private def c33 : Certificate 15 105 := .bad {6,7,9}
private def c34 : Certificate 15 105 := .bad {2,7,11}
private def c35 : Certificate 15 105 := .bad {1,8,12}
private def c36 : Certificate 15 105 := .bad {3,9,13}
private def c37 : Certificate 15 105 := .bad {3,9,13}
private def c38 : Certificate 15 105 := .bad {6,7,14}
private def c39 : Certificate 15 105 := .bad {6,7,14}
private def c40 : Certificate 15 105 := .leaf 78
private def c41 : Certificate 15 105 := .split 14 c38 c39 c40
private def c42 : Certificate 15 105 := .split 13 c36 c37 c41
private def c43 : Certificate 15 105 := .bad {1,8,12}
private def c44 : Certificate 15 105 := .split 12 c35 c42 c43
private def c45 : Certificate 15 105 := .bad {2,7,11}
private def c46 : Certificate 15 105 := .split 11 c34 c44 c45
private def c47 : Certificate 15 105 := .split 9 c32 c33 c46
private def c48 : Certificate 15 105 := .bad {6,7,8}
private def c49 : Certificate 15 105 := .split 8 c31 c47 c48
private def c50 : Certificate 15 105 := .bad {6,7,8}
private def c51 : Certificate 15 105 := .bad {6,7,8}
private def c52 : Certificate 15 105 := .bad {6,7,9}
private def c53 : Certificate 15 105 := .bad {6,7,9}
private def c54 : Certificate 15 105 := .bad {2,7,11}
private def c55 : Certificate 15 105 := .bad {2,7,11}
private def c56 : Certificate 15 105 := .bad {1,8,12}
private def c57 : Certificate 15 105 := .bad {1,8,12}
private def c58 : Certificate 15 105 := .bad {3,9,13}
private def c59 : Certificate 15 105 := .bad {3,9,13}
private def c60 : Certificate 15 105 := .bad {6,7,14}
private def c61 : Certificate 15 105 := .bad {6,7,14}
private def c62 : Certificate 15 105 := .leaf 15
private def c63 : Certificate 15 105 := .split 14 c60 c61 c62
private def c64 : Certificate 15 105 := .split 13 c58 c59 c63
private def c65 : Certificate 15 105 := .split 12 c56 c57 c64
private def c66 : Certificate 15 105 := .split 11 c54 c55 c65
private def c67 : Certificate 15 105 := .split 9 c52 c53 c66
private def c68 : Certificate 15 105 := .split 8 c50 c51 c67
private def c69 : Certificate 15 105 := .split 7 c30 c49 c68
private def c70 : Certificate 15 105 := .bad {1,6,10}
private def c71 : Certificate 15 105 := .bad {1,6,10}
private def c72 : Certificate 15 105 := .split 10 c69 c70 c71
private def c73 : Certificate 15 105 := .bad {1,6,10}
private def c74 : Certificate 15 105 := .bad {6,7,8}
private def c75 : Certificate 15 105 := .bad {6,7,8}
private def c76 : Certificate 15 105 := .bad {6,7,9}
private def c77 : Certificate 15 105 := .bad {1,8,12}
private def c78 : Certificate 15 105 := .bad {1,8,12}
private def c79 : Certificate 15 105 := .bad {3,9,13}
private def c80 : Certificate 15 105 := .bad {6,7,14}
private def c81 : Certificate 15 105 := .leaf 63
private def c82 : Certificate 15 105 := .bad {6,7,14}
private def c83 : Certificate 15 105 := .split 14 c80 c81 c82
private def c84 : Certificate 15 105 := .bad {3,9,13}
private def c85 : Certificate 15 105 := .split 13 c79 c83 c84
private def c86 : Certificate 15 105 := .split 12 c77 c78 c85
private def c87 : Certificate 15 105 := .bad {2,7,11}
private def c88 : Certificate 15 105 := .bad {2,7,11}
private def c89 : Certificate 15 105 := .split 11 c86 c87 c88
private def c90 : Certificate 15 105 := .bad {6,7,9}
private def c91 : Certificate 15 105 := .split 9 c76 c89 c90
private def c92 : Certificate 15 105 := .split 8 c74 c75 c91
private def c93 : Certificate 15 105 := .bad {2,7,11}
private def c94 : Certificate 15 105 := .leaf 55
private def c95 : Certificate 15 105 := .bad {6,8,14}
private def c96 : Certificate 15 105 := .bad {6,8,14}
private def c97 : Certificate 15 105 := .split 14 c94 c95 c96
private def c98 : Certificate 15 105 := .bad {1,8,12}
private def c99 : Certificate 15 105 := .bad {1,8,12}
private def c100 : Certificate 15 105 := .split 12 c97 c98 c99
private def c101 : Certificate 15 105 := .bad {1,8,12}
private def c102 : Certificate 15 105 := .bad {6,8,14}
private def c103 : Certificate 15 105 := .bad {6,8,14}
private def c104 : Certificate 15 105 := .leaf 82
private def c105 : Certificate 15 105 := .split 14 c102 c103 c104
private def c106 : Certificate 15 105 := .bad {1,8,12}
private def c107 : Certificate 15 105 := .split 12 c101 c105 c106
private def c108 : Certificate 15 105 := .bad {1,8,12}
private def c109 : Certificate 15 105 := .bad {1,8,12}
private def c110 : Certificate 15 105 := .bad {6,8,14}
private def c111 : Certificate 15 105 := .leaf 31
private def c112 : Certificate 15 105 := .bad {6,8,14}
private def c113 : Certificate 15 105 := .split 14 c110 c111 c112
private def c114 : Certificate 15 105 := .split 12 c108 c109 c113
private def c115 : Certificate 15 105 := .split 8 c100 c107 c114
private def c116 : Certificate 15 105 := .bad {3,9,13}
private def c117 : Certificate 15 105 := .bad {3,9,13}
private def c118 : Certificate 15 105 := .split 13 c115 c116 c117
private def c119 : Certificate 15 105 := .bad {2,7,11}
private def c120 : Certificate 15 105 := .split 11 c93 c118 c119
private def c121 : Certificate 15 105 := .bad {6,7,9}
private def c122 : Certificate 15 105 := .bad {6,7,9}
private def c123 : Certificate 15 105 := .split 9 c120 c121 c122
private def c124 : Certificate 15 105 := .bad {6,7,8}
private def c125 : Certificate 15 105 := .bad {6,7,8}
private def c126 : Certificate 15 105 := .bad {6,7,9}
private def c127 : Certificate 15 105 := .bad {6,7,9}
private def c128 : Certificate 15 105 := .bad {2,7,11}
private def c129 : Certificate 15 105 := .bad {2,7,11}
private def c130 : Certificate 15 105 := .bad {1,8,12}
private def c131 : Certificate 15 105 := .bad {1,8,12}
private def c132 : Certificate 15 105 := .bad {3,9,13}
private def c133 : Certificate 15 105 := .bad {3,9,13}
private def c134 : Certificate 15 105 := .bad {6,7,14}
private def c135 : Certificate 15 105 := .leaf 17
private def c136 : Certificate 15 105 := .bad {6,7,14}
private def c137 : Certificate 15 105 := .split 14 c134 c135 c136
private def c138 : Certificate 15 105 := .split 13 c132 c133 c137
private def c139 : Certificate 15 105 := .split 12 c130 c131 c138
private def c140 : Certificate 15 105 := .split 11 c128 c129 c139
private def c141 : Certificate 15 105 := .split 9 c126 c127 c140
private def c142 : Certificate 15 105 := .split 8 c124 c125 c141
private def c143 : Certificate 15 105 := .split 7 c92 c123 c142
private def c144 : Certificate 15 105 := .bad {1,6,10}
private def c145 : Certificate 15 105 := .split 10 c73 c143 c144
private def c146 : Certificate 15 105 := .bad {1,6,10}
private def c147 : Certificate 15 105 := .bad {1,6,10}
private def c148 : Certificate 15 105 := .bad {6,7,8}
private def c149 : Certificate 15 105 := .bad {6,7,9}
private def c150 : Certificate 15 105 := .bad {1,8,12}
private def c151 : Certificate 15 105 := .bad {3,9,13}
private def c152 : Certificate 15 105 := .bad {6,7,14}
private def c153 : Certificate 15 105 := .leaf 70
private def c154 : Certificate 15 105 := .bad {6,7,14}
private def c155 : Certificate 15 105 := .split 14 c152 c153 c154
private def c156 : Certificate 15 105 := .bad {3,9,13}
private def c157 : Certificate 15 105 := .split 13 c151 c155 c156
private def c158 : Certificate 15 105 := .bad {1,8,12}
private def c159 : Certificate 15 105 := .split 12 c150 c157 c158
private def c160 : Certificate 15 105 := .bad {2,7,11}
private def c161 : Certificate 15 105 := .bad {2,7,11}
private def c162 : Certificate 15 105 := .split 11 c159 c160 c161
private def c163 : Certificate 15 105 := .bad {6,7,9}
private def c164 : Certificate 15 105 := .split 9 c149 c162 c163
private def c165 : Certificate 15 105 := .bad {6,7,8}
private def c166 : Certificate 15 105 := .split 8 c148 c164 c165
private def c167 : Certificate 15 105 := .bad {6,7,8}
private def c168 : Certificate 15 105 := .bad {6,7,9}
private def c169 : Certificate 15 105 := .bad {2,7,11}
private def c170 : Certificate 15 105 := .bad {1,8,12}
private def c171 : Certificate 15 105 := .bad {3,9,13}
private def c172 : Certificate 15 105 := .bad {6,7,14}
private def c173 : Certificate 15 105 := .bad {6,7,14}
private def c174 : Certificate 15 105 := .leaf 85
private def c175 : Certificate 15 105 := .split 14 c172 c173 c174
private def c176 : Certificate 15 105 := .bad {3,9,13}
private def c177 : Certificate 15 105 := .split 13 c171 c175 c176
private def c178 : Certificate 15 105 := .bad {1,8,12}
private def c179 : Certificate 15 105 := .split 12 c170 c177 c178
private def c180 : Certificate 15 105 := .bad {2,7,11}
private def c181 : Certificate 15 105 := .split 11 c169 c179 c180
private def c182 : Certificate 15 105 := .bad {6,7,9}
private def c183 : Certificate 15 105 := .split 9 c168 c181 c182
private def c184 : Certificate 15 105 := .bad {6,7,8}
private def c185 : Certificate 15 105 := .split 8 c167 c183 c184
private def c186 : Certificate 15 105 := .bad {2,7,11}
private def c187 : Certificate 15 105 := .bad {2,7,11}
private def c188 : Certificate 15 105 := .leaf 48
private def c189 : Certificate 15 105 := .bad {3,9,13}
private def c190 : Certificate 15 105 := .bad {3,9,13}
private def c191 : Certificate 15 105 := .split 13 c188 c189 c190
private def c192 : Certificate 15 105 := .bad {1,8,12}
private def c193 : Certificate 15 105 := .bad {1,8,12}
private def c194 : Certificate 15 105 := .split 12 c191 c192 c193
private def c195 : Certificate 15 105 := .bad {6,8,9}
private def c196 : Certificate 15 105 := .bad {6,8,9}
private def c197 : Certificate 15 105 := .split 9 c194 c195 c196
private def c198 : Certificate 15 105 := .bad {6,8,9}
private def c199 : Certificate 15 105 := .bad {1,8,12}
private def c200 : Certificate 15 105 := .bad {3,9,13}
private def c201 : Certificate 15 105 := .leaf 34
private def c202 : Certificate 15 105 := .bad {3,9,13}
private def c203 : Certificate 15 105 := .split 13 c200 c201 c202
private def c204 : Certificate 15 105 := .bad {1,8,12}
private def c205 : Certificate 15 105 := .split 12 c199 c203 c204
private def c206 : Certificate 15 105 := .bad {6,8,9}
private def c207 : Certificate 15 105 := .split 9 c198 c205 c206
private def c208 : Certificate 15 105 := .bad {6,8,9}
private def c209 : Certificate 15 105 := .bad {6,8,9}
private def c210 : Certificate 15 105 := .bad {1,8,12}
private def c211 : Certificate 15 105 := .bad {1,8,12}
private def c212 : Certificate 15 105 := .bad {3,9,13}
private def c213 : Certificate 15 105 := .bad {3,9,13}
private def c214 : Certificate 15 105 := .leaf 16
private def c215 : Certificate 15 105 := .split 13 c212 c213 c214
private def c216 : Certificate 15 105 := .split 12 c210 c211 c215
private def c217 : Certificate 15 105 := .split 9 c208 c209 c216
private def c218 : Certificate 15 105 := .split 8 c197 c207 c217
private def c219 : Certificate 15 105 := .bad {6,7,14}
private def c220 : Certificate 15 105 := .bad {6,7,14}
private def c221 : Certificate 15 105 := .split 14 c218 c219 c220
private def c222 : Certificate 15 105 := .split 11 c186 c187 c221
private def c223 : Certificate 15 105 := .split 7 c166 c185 c222
private def c224 : Certificate 15 105 := .split 10 c146 c147 c223
private def c225 : Certificate 15 105 := .split 6 c72 c145 c224
private def c226 : Certificate 15 105 := .bad {3,4,5}
private def c227 : Certificate 15 105 := .bad {3,4,5}
private def c228 : Certificate 15 105 := .split 4 c225 c226 c227
private def c229 : Certificate 15 105 := .bad {3,4,5}
private def c230 : Certificate 15 105 := .bad {1,3,6}
private def c231 : Certificate 15 105 := .bad {2,4,7}
private def c232 : Certificate 15 105 := .bad {1,3,10}
private def c233 : Certificate 15 105 := .bad {2,4,11}
private def c234 : Certificate 15 105 := .leaf 56
private def c235 : Certificate 15 105 := .bad {6,8,14}
private def c236 : Certificate 15 105 := .bad {6,8,14}
private def c237 : Certificate 15 105 := .split 14 c234 c235 c236
private def c238 : Certificate 15 105 := .bad {1,8,12}
private def c239 : Certificate 15 105 := .bad {1,8,12}
private def c240 : Certificate 15 105 := .split 12 c237 c238 c239
private def c241 : Certificate 15 105 := .bad {1,8,12}
private def c242 : Certificate 15 105 := .bad {6,8,14}
private def c243 : Certificate 15 105 := .bad {6,8,14}
private def c244 : Certificate 15 105 := .leaf 83
private def c245 : Certificate 15 105 := .split 14 c242 c243 c244
private def c246 : Certificate 15 105 := .bad {1,8,12}
private def c247 : Certificate 15 105 := .split 12 c241 c245 c246
private def c248 : Certificate 15 105 := .bad {1,8,12}
private def c249 : Certificate 15 105 := .bad {1,8,12}
private def c250 : Certificate 15 105 := .bad {6,8,14}
private def c251 : Certificate 15 105 := .leaf 32
private def c252 : Certificate 15 105 := .bad {6,8,14}
private def c253 : Certificate 15 105 := .split 14 c250 c251 c252
private def c254 : Certificate 15 105 := .split 12 c248 c249 c253
private def c255 : Certificate 15 105 := .split 8 c240 c247 c254
private def c256 : Certificate 15 105 := .bad {3,5,13}
private def c257 : Certificate 15 105 := .bad {3,5,13}
private def c258 : Certificate 15 105 := .split 13 c255 c256 c257
private def c259 : Certificate 15 105 := .bad {2,4,11}
private def c260 : Certificate 15 105 := .split 11 c233 c258 c259
private def c261 : Certificate 15 105 := .bad {1,3,10}
private def c262 : Certificate 15 105 := .split 10 c232 c260 c261
private def c263 : Certificate 15 105 := .bad {3,4,9}
private def c264 : Certificate 15 105 := .bad {3,4,9}
private def c265 : Certificate 15 105 := .split 9 c262 c263 c264
private def c266 : Certificate 15 105 := .bad {2,4,7}
private def c267 : Certificate 15 105 := .split 7 c231 c265 c266
private def c268 : Certificate 15 105 := .bad {1,3,6}
private def c269 : Certificate 15 105 := .split 6 c230 c267 c268
private def c270 : Certificate 15 105 := .bad {3,4,5}
private def c271 : Certificate 15 105 := .split 4 c229 c269 c270
private def c272 : Certificate 15 105 := .bad {3,4,5}
private def c273 : Certificate 15 105 := .bad {3,4,5}
private def c274 : Certificate 15 105 := .bad {1,3,6}
private def c275 : Certificate 15 105 := .bad {2,4,7}
private def c276 : Certificate 15 105 := .bad {1,3,10}
private def c277 : Certificate 15 105 := .bad {2,4,11}
private def c278 : Certificate 15 105 := .leaf 54
private def c279 : Certificate 15 105 := .bad {6,8,14}
private def c280 : Certificate 15 105 := .bad {6,8,14}
private def c281 : Certificate 15 105 := .split 14 c278 c279 c280
private def c282 : Certificate 15 105 := .bad {1,8,12}
private def c283 : Certificate 15 105 := .bad {1,8,12}
private def c284 : Certificate 15 105 := .split 12 c281 c282 c283
private def c285 : Certificate 15 105 := .bad {1,8,12}
private def c286 : Certificate 15 105 := .bad {6,8,14}
private def c287 : Certificate 15 105 := .bad {6,8,14}
private def c288 : Certificate 15 105 := .leaf 81
private def c289 : Certificate 15 105 := .split 14 c286 c287 c288
private def c290 : Certificate 15 105 := .bad {1,8,12}
private def c291 : Certificate 15 105 := .split 12 c285 c289 c290
private def c292 : Certificate 15 105 := .bad {1,8,12}
private def c293 : Certificate 15 105 := .bad {1,8,12}
private def c294 : Certificate 15 105 := .bad {6,8,14}
private def c295 : Certificate 15 105 := .leaf 30
private def c296 : Certificate 15 105 := .bad {6,8,14}
private def c297 : Certificate 15 105 := .split 14 c294 c295 c296
private def c298 : Certificate 15 105 := .split 12 c292 c293 c297
private def c299 : Certificate 15 105 := .split 8 c284 c291 c298
private def c300 : Certificate 15 105 := .bad {3,4,13}
private def c301 : Certificate 15 105 := .bad {3,4,13}
private def c302 : Certificate 15 105 := .split 13 c299 c300 c301
private def c303 : Certificate 15 105 := .bad {2,4,11}
private def c304 : Certificate 15 105 := .split 11 c277 c302 c303
private def c305 : Certificate 15 105 := .bad {1,3,10}
private def c306 : Certificate 15 105 := .split 10 c276 c304 c305
private def c307 : Certificate 15 105 := .bad {3,5,9}
private def c308 : Certificate 15 105 := .bad {3,5,9}
private def c309 : Certificate 15 105 := .split 9 c306 c307 c308
private def c310 : Certificate 15 105 := .bad {2,4,7}
private def c311 : Certificate 15 105 := .split 7 c275 c309 c310
private def c312 : Certificate 15 105 := .bad {1,3,6}
private def c313 : Certificate 15 105 := .split 6 c274 c311 c312
private def c314 : Certificate 15 105 := .split 4 c272 c273 c313
private def c315 : Certificate 15 105 := .split 3 c228 c271 c314
private def c316 : Certificate 15 105 := .bad {1,2,5}
private def c317 : Certificate 15 105 := .bad {1,2,5}
private def c318 : Certificate 15 105 := .split 5 c315 c316 c317
private def c319 : Certificate 15 105 := .bad {1,2,5}
private def c320 : Certificate 15 105 := .bad {1,2,8}
private def c321 : Certificate 15 105 := .bad {1,2,8}
private def c322 : Certificate 15 105 := .bad {1,2,12}
private def c323 : Certificate 15 105 := .bad {1,2,12}
private def c324 : Certificate 15 105 := .bad {3,4,5}
private def c325 : Certificate 15 105 := .bad {3,4,9}
private def c326 : Certificate 15 105 := .bad {3,4,9}
private def c327 : Certificate 15 105 := .bad {7,8,9}
private def c328 : Certificate 15 105 := .bad {7,8,9}
private def c329 : Certificate 15 105 := .bad {2,4,11}
private def c330 : Certificate 15 105 := .bad {2,4,11}
private def c331 : Certificate 15 105 := .bad {3,4,13}
private def c332 : Certificate 15 105 := .bad {3,4,13}
private def c333 : Certificate 15 105 := .bad {6,7,14}
private def c334 : Certificate 15 105 := .bad {6,7,14}
private def c335 : Certificate 15 105 := .leaf 90
private def c336 : Certificate 15 105 := .split 14 c333 c334 c335
private def c337 : Certificate 15 105 := .bad {1,6,10}
private def c338 : Certificate 15 105 := .bad {1,6,10}
private def c339 : Certificate 15 105 := .split 10 c336 c337 c338
private def c340 : Certificate 15 105 := .bad {1,6,10}
private def c341 : Certificate 15 105 := .bad {6,7,14}
private def c342 : Certificate 15 105 := .leaf 92
private def c343 : Certificate 15 105 := .bad {6,7,14}
private def c344 : Certificate 15 105 := .split 14 c341 c342 c343
private def c345 : Certificate 15 105 := .bad {1,6,10}
private def c346 : Certificate 15 105 := .split 10 c340 c344 c345
private def c347 : Certificate 15 105 := .bad {1,6,10}
private def c348 : Certificate 15 105 := .bad {1,6,10}
private def c349 : Certificate 15 105 := .leaf 91
private def c350 : Certificate 15 105 := .bad {6,7,14}
private def c351 : Certificate 15 105 := .bad {6,7,14}
private def c352 : Certificate 15 105 := .split 14 c349 c350 c351
private def c353 : Certificate 15 105 := .split 10 c347 c348 c352
private def c354 : Certificate 15 105 := .split 6 c339 c346 c353
private def c355 : Certificate 15 105 := .split 13 c331 c332 c354
private def c356 : Certificate 15 105 := .split 11 c329 c330 c355
private def c357 : Certificate 15 105 := .split 7 c327 c328 c356
private def c358 : Certificate 15 105 := .split 9 c325 c326 c357
private def c359 : Certificate 15 105 := .bad {3,4,5}
private def c360 : Certificate 15 105 := .split 4 c324 c358 c359
private def c361 : Certificate 15 105 := .bad {3,4,5}
private def c362 : Certificate 15 105 := .bad {1,3,6}
private def c363 : Certificate 15 105 := .bad {6,7,9}
private def c364 : Certificate 15 105 := .bad {1,3,10}
private def c365 : Certificate 15 105 := .bad {2,4,11}
private def c366 : Certificate 15 105 := .bad {2,4,11}
private def c367 : Certificate 15 105 := .bad {3,5,13}
private def c368 : Certificate 15 105 := .bad {3,5,13}
private def c369 : Certificate 15 105 := .bad {6,8,14}
private def c370 : Certificate 15 105 := .leaf 94
private def c371 : Certificate 15 105 := .bad {6,8,14}
private def c372 : Certificate 15 105 := .split 14 c369 c370 c371
private def c373 : Certificate 15 105 := .split 13 c367 c368 c372
private def c374 : Certificate 15 105 := .split 11 c365 c366 c373
private def c375 : Certificate 15 105 := .bad {1,3,10}
private def c376 : Certificate 15 105 := .split 10 c364 c374 c375
private def c377 : Certificate 15 105 := .bad {6,7,9}
private def c378 : Certificate 15 105 := .split 7 c363 c376 c377
private def c379 : Certificate 15 105 := .bad {3,4,9}
private def c380 : Certificate 15 105 := .bad {3,4,9}
private def c381 : Certificate 15 105 := .split 9 c378 c379 c380
private def c382 : Certificate 15 105 := .bad {1,3,6}
private def c383 : Certificate 15 105 := .split 6 c362 c381 c382
private def c384 : Certificate 15 105 := .bad {3,4,5}
private def c385 : Certificate 15 105 := .split 4 c361 c383 c384
private def c386 : Certificate 15 105 := .bad {1,3,6}
private def c387 : Certificate 15 105 := .bad {3,5,9}
private def c388 : Certificate 15 105 := .bad {1,3,10}
private def c389 : Certificate 15 105 := .bad {6,7,14}
private def c390 : Certificate 15 105 := .bad {3,4,13}
private def c391 : Certificate 15 105 := .leaf 72
private def c392 : Certificate 15 105 := .bad {3,4,13}
private def c393 : Certificate 15 105 := .split 13 c390 c391 c392
private def c394 : Certificate 15 105 := .bad {2,4,11}
private def c395 : Certificate 15 105 := .bad {2,4,11}
private def c396 : Certificate 15 105 := .split 11 c393 c394 c395
private def c397 : Certificate 15 105 := .bad {2,4,11}
private def c398 : Certificate 15 105 := .bad {2,4,11}
private def c399 : Certificate 15 105 := .bad {3,4,13}
private def c400 : Certificate 15 105 := .bad {3,4,13}
private def c401 : Certificate 15 105 := .leaf 99
private def c402 : Certificate 15 105 := .split 13 c399 c400 c401
private def c403 : Certificate 15 105 := .split 11 c397 c398 c402
private def c404 : Certificate 15 105 := .bad {2,4,11}
private def c405 : Certificate 15 105 := .leaf 39
private def c406 : Certificate 15 105 := .bad {3,4,13}
private def c407 : Certificate 15 105 := .bad {3,4,13}
private def c408 : Certificate 15 105 := .split 13 c405 c406 c407
private def c409 : Certificate 15 105 := .bad {2,4,11}
private def c410 : Certificate 15 105 := .split 11 c404 c408 c409
private def c411 : Certificate 15 105 := .split 4 c396 c403 c410
private def c412 : Certificate 15 105 := .bad {6,7,14}
private def c413 : Certificate 15 105 := .split 14 c389 c411 c412
private def c414 : Certificate 15 105 := .bad {1,3,10}
private def c415 : Certificate 15 105 := .split 10 c388 c413 c414
private def c416 : Certificate 15 105 := .bad {6,7,9}
private def c417 : Certificate 15 105 := .bad {6,7,9}
private def c418 : Certificate 15 105 := .split 7 c415 c416 c417
private def c419 : Certificate 15 105 := .bad {3,5,9}
private def c420 : Certificate 15 105 := .split 9 c387 c418 c419
private def c421 : Certificate 15 105 := .bad {1,3,6}
private def c422 : Certificate 15 105 := .split 6 c386 c420 c421
private def c423 : Certificate 15 105 := .split 3 c360 c385 c422
private def c424 : Certificate 15 105 := .split 12 c322 c323 c423
private def c425 : Certificate 15 105 := .split 8 c320 c321 c424
private def c426 : Certificate 15 105 := .bad {1,2,5}
private def c427 : Certificate 15 105 := .split 5 c319 c425 c426
private def c428 : Certificate 15 105 := .bad {1,2,5}
private def c429 : Certificate 15 105 := .bad {1,2,5}
private def c430 : Certificate 15 105 := .bad {1,2,8}
private def c431 : Certificate 15 105 := .bad {1,2,8}
private def c432 : Certificate 15 105 := .bad {1,2,12}
private def c433 : Certificate 15 105 := .bad {1,2,12}
private def c434 : Certificate 15 105 := .bad {3,4,5}
private def c435 : Certificate 15 105 := .bad {3,4,5}
private def c436 : Certificate 15 105 := .bad {2,4,7}
private def c437 : Certificate 15 105 := .bad {2,4,7}
private def c438 : Certificate 15 105 := .bad {3,4,9}
private def c439 : Certificate 15 105 := .bad {3,4,9}
private def c440 : Certificate 15 105 := .bad {3,4,13}
private def c441 : Certificate 15 105 := .bad {3,4,13}
private def c442 : Certificate 15 105 := .bad {11,12,13}
private def c443 : Certificate 15 105 := .bad {11,12,13}
private def c444 : Certificate 15 105 := .bad {6,7,14}
private def c445 : Certificate 15 105 := .bad {6,7,14}
private def c446 : Certificate 15 105 := .leaf 0
private def c447 : Certificate 15 105 := .split 14 c444 c445 c446
private def c448 : Certificate 15 105 := .bad {1,6,10}
private def c449 : Certificate 15 105 := .bad {1,6,10}
private def c450 : Certificate 15 105 := .split 10 c447 c448 c449
private def c451 : Certificate 15 105 := .bad {1,6,10}
private def c452 : Certificate 15 105 := .bad {6,7,14}
private def c453 : Certificate 15 105 := .leaf 2
private def c454 : Certificate 15 105 := .bad {6,7,14}
private def c455 : Certificate 15 105 := .split 14 c452 c453 c454
private def c456 : Certificate 15 105 := .bad {1,6,10}
private def c457 : Certificate 15 105 := .split 10 c451 c455 c456
private def c458 : Certificate 15 105 := .bad {1,6,10}
private def c459 : Certificate 15 105 := .bad {1,6,10}
private def c460 : Certificate 15 105 := .leaf 1
private def c461 : Certificate 15 105 := .bad {6,7,14}
private def c462 : Certificate 15 105 := .bad {6,7,14}
private def c463 : Certificate 15 105 := .split 14 c460 c461 c462
private def c464 : Certificate 15 105 := .split 10 c458 c459 c463
private def c465 : Certificate 15 105 := .split 6 c450 c457 c464
private def c466 : Certificate 15 105 := .split 11 c442 c443 c465
private def c467 : Certificate 15 105 := .split 13 c440 c441 c466
private def c468 : Certificate 15 105 := .split 9 c438 c439 c467
private def c469 : Certificate 15 105 := .split 7 c436 c437 c468
private def c470 : Certificate 15 105 := .split 4 c434 c435 c469
private def c471 : Certificate 15 105 := .bad {1,3,6}
private def c472 : Certificate 15 105 := .bad {1,3,10}
private def c473 : Certificate 15 105 := .bad {3,5,13}
private def c474 : Certificate 15 105 := .bad {6,8,14}
private def c475 : Certificate 15 105 := .bad {3,4,9}
private def c476 : Certificate 15 105 := .leaf 60
private def c477 : Certificate 15 105 := .bad {3,4,9}
private def c478 : Certificate 15 105 := .split 9 c475 c476 c477
private def c479 : Certificate 15 105 := .bad {2,4,7}
private def c480 : Certificate 15 105 := .bad {2,4,7}
private def c481 : Certificate 15 105 := .split 7 c478 c479 c480
private def c482 : Certificate 15 105 := .bad {2,4,7}
private def c483 : Certificate 15 105 := .leaf 21
private def c484 : Certificate 15 105 := .bad {3,4,9}
private def c485 : Certificate 15 105 := .bad {3,4,9}
private def c486 : Certificate 15 105 := .split 9 c483 c484 c485
private def c487 : Certificate 15 105 := .bad {2,4,7}
private def c488 : Certificate 15 105 := .split 7 c482 c486 c487
private def c489 : Certificate 15 105 := .bad {2,4,7}
private def c490 : Certificate 15 105 := .bad {2,4,7}
private def c491 : Certificate 15 105 := .bad {3,4,9}
private def c492 : Certificate 15 105 := .bad {3,4,9}
private def c493 : Certificate 15 105 := .leaf 9
private def c494 : Certificate 15 105 := .split 9 c491 c492 c493
private def c495 : Certificate 15 105 := .split 7 c489 c490 c494
private def c496 : Certificate 15 105 := .split 4 c481 c488 c495
private def c497 : Certificate 15 105 := .bad {6,8,14}
private def c498 : Certificate 15 105 := .split 14 c474 c496 c497
private def c499 : Certificate 15 105 := .bad {10,11,13}
private def c500 : Certificate 15 105 := .bad {10,11,13}
private def c501 : Certificate 15 105 := .split 11 c498 c499 c500
private def c502 : Certificate 15 105 := .bad {3,5,13}
private def c503 : Certificate 15 105 := .split 13 c473 c501 c502
private def c504 : Certificate 15 105 := .bad {1,3,10}
private def c505 : Certificate 15 105 := .split 10 c472 c503 c504
private def c506 : Certificate 15 105 := .bad {1,3,6}
private def c507 : Certificate 15 105 := .split 6 c471 c505 c506
private def c508 : Certificate 15 105 := .bad {3,4,5}
private def c509 : Certificate 15 105 := .bad {3,4,5}
private def c510 : Certificate 15 105 := .bad {1,3,6}
private def c511 : Certificate 15 105 := .bad {2,4,7}
private def c512 : Certificate 15 105 := .bad {2,4,7}
private def c513 : Certificate 15 105 := .bad {3,5,9}
private def c514 : Certificate 15 105 := .bad {3,5,9}
private def c515 : Certificate 15 105 := .bad {1,3,10}
private def c516 : Certificate 15 105 := .bad {10,11,13}
private def c517 : Certificate 15 105 := .bad {6,7,14}
private def c518 : Certificate 15 105 := .leaf 4
private def c519 : Certificate 15 105 := .bad {6,7,14}
private def c520 : Certificate 15 105 := .split 14 c517 c518 c519
private def c521 : Certificate 15 105 := .bad {10,11,13}
private def c522 : Certificate 15 105 := .split 11 c516 c520 c521
private def c523 : Certificate 15 105 := .bad {3,4,13}
private def c524 : Certificate 15 105 := .bad {3,4,13}
private def c525 : Certificate 15 105 := .split 13 c522 c523 c524
private def c526 : Certificate 15 105 := .bad {1,3,10}
private def c527 : Certificate 15 105 := .split 10 c515 c525 c526
private def c528 : Certificate 15 105 := .split 9 c513 c514 c527
private def c529 : Certificate 15 105 := .split 7 c511 c512 c528
private def c530 : Certificate 15 105 := .bad {1,3,6}
private def c531 : Certificate 15 105 := .split 6 c510 c529 c530
private def c532 : Certificate 15 105 := .split 4 c508 c509 c531
private def c533 : Certificate 15 105 := .split 3 c470 c507 c532
private def c534 : Certificate 15 105 := .split 12 c432 c433 c533
private def c535 : Certificate 15 105 := .split 8 c430 c431 c534
private def c536 : Certificate 15 105 := .split 5 c428 c429 c535
private def c537 : Certificate 15 105 := .split 2 c318 c427 c536
private def c538 : Certificate 15 105 := .bad {1,2,5}
private def c539 : Certificate 15 105 := .bad {1,2,5}
private def c540 : Certificate 15 105 := .bad {1,2,8}
private def c541 : Certificate 15 105 := .bad {1,2,12}
private def c542 : Certificate 15 105 := .bad {3,4,5}
private def c543 : Certificate 15 105 := .bad {3,4,5}
private def c544 : Certificate 15 105 := .bad {2,4,7}
private def c545 : Certificate 15 105 := .bad {3,4,9}
private def c546 : Certificate 15 105 := .bad {3,4,9}
private def c547 : Certificate 15 105 := .bad {2,4,11}
private def c548 : Certificate 15 105 := .bad {3,4,13}
private def c549 : Certificate 15 105 := .bad {3,4,13}
private def c550 : Certificate 15 105 := .bad {6,7,14}
private def c551 : Certificate 15 105 := .bad {6,7,14}
private def c552 : Certificate 15 105 := .leaf 75
private def c553 : Certificate 15 105 := .split 14 c550 c551 c552
private def c554 : Certificate 15 105 := .split 13 c548 c549 c553
private def c555 : Certificate 15 105 := .bad {2,4,11}
private def c556 : Certificate 15 105 := .split 11 c547 c554 c555
private def c557 : Certificate 15 105 := .bad {1,3,10}
private def c558 : Certificate 15 105 := .bad {1,3,10}
private def c559 : Certificate 15 105 := .split 10 c556 c557 c558
private def c560 : Certificate 15 105 := .split 9 c545 c546 c559
private def c561 : Certificate 15 105 := .bad {2,4,7}
private def c562 : Certificate 15 105 := .split 7 c544 c560 c561
private def c563 : Certificate 15 105 := .bad {1,3,6}
private def c564 : Certificate 15 105 := .bad {1,3,6}
private def c565 : Certificate 15 105 := .split 6 c562 c563 c564
private def c566 : Certificate 15 105 := .split 4 c542 c543 c565
private def c567 : Certificate 15 105 := .bad {1,3,10}
private def c568 : Certificate 15 105 := .bad {1,3,10}
private def c569 : Certificate 15 105 := .bad {3,5,13}
private def c570 : Certificate 15 105 := .bad {3,4,9}
private def c571 : Certificate 15 105 := .bad {6,8,9}
private def c572 : Certificate 15 105 := .bad {6,8,9}
private def c573 : Certificate 15 105 := .bad {6,7,14}
private def c574 : Certificate 15 105 := .leaf 69
private def c575 : Certificate 15 105 := .bad {6,7,14}
private def c576 : Certificate 15 105 := .split 14 c573 c574 c575
private def c577 : Certificate 15 105 := .bad {2,7,11}
private def c578 : Certificate 15 105 := .bad {2,7,11}
private def c579 : Certificate 15 105 := .split 11 c576 c577 c578
private def c580 : Certificate 15 105 := .bad {2,7,11}
private def c581 : Certificate 15 105 := .bad {6,7,14}
private def c582 : Certificate 15 105 := .bad {6,7,14}
private def c583 : Certificate 15 105 := .leaf 84
private def c584 : Certificate 15 105 := .split 14 c581 c582 c583
private def c585 : Certificate 15 105 := .bad {2,7,11}
private def c586 : Certificate 15 105 := .split 11 c580 c584 c585
private def c587 : Certificate 15 105 := .bad {2,7,11}
private def c588 : Certificate 15 105 := .bad {2,7,11}
private def c589 : Certificate 15 105 := .leaf 33
private def c590 : Certificate 15 105 := .bad {6,7,14}
private def c591 : Certificate 15 105 := .bad {6,7,14}
private def c592 : Certificate 15 105 := .split 14 c589 c590 c591
private def c593 : Certificate 15 105 := .split 11 c587 c588 c592
private def c594 : Certificate 15 105 := .split 7 c579 c586 c593
private def c595 : Certificate 15 105 := .split 6 c571 c572 c594
private def c596 : Certificate 15 105 := .bad {3,4,9}
private def c597 : Certificate 15 105 := .split 9 c570 c595 c596
private def c598 : Certificate 15 105 := .bad {2,4,7}
private def c599 : Certificate 15 105 := .bad {6,7,9}
private def c600 : Certificate 15 105 := .bad {2,4,11}
private def c601 : Certificate 15 105 := .bad {6,8,14}
private def c602 : Certificate 15 105 := .bad {6,8,14}
private def c603 : Certificate 15 105 := .leaf 79
private def c604 : Certificate 15 105 := .split 14 c601 c602 c603
private def c605 : Certificate 15 105 := .bad {2,4,11}
private def c606 : Certificate 15 105 := .split 11 c600 c604 c605
private def c607 : Certificate 15 105 := .bad {6,7,9}
private def c608 : Certificate 15 105 := .split 6 c599 c606 c607
private def c609 : Certificate 15 105 := .bad {3,4,9}
private def c610 : Certificate 15 105 := .bad {3,4,9}
private def c611 : Certificate 15 105 := .split 9 c608 c609 c610
private def c612 : Certificate 15 105 := .bad {2,4,7}
private def c613 : Certificate 15 105 := .split 7 c598 c611 c612
private def c614 : Certificate 15 105 := .bad {2,4,7}
private def c615 : Certificate 15 105 := .bad {3,4,9}
private def c616 : Certificate 15 105 := .bad {3,4,9}
private def c617 : Certificate 15 105 := .bad {2,4,11}
private def c618 : Certificate 15 105 := .bad {6,7,14}
private def c619 : Certificate 15 105 := .bad {6,7,14}
private def c620 : Certificate 15 105 := .leaf 77
private def c621 : Certificate 15 105 := .split 14 c618 c619 c620
private def c622 : Certificate 15 105 := .bad {2,4,11}
private def c623 : Certificate 15 105 := .split 11 c617 c621 c622
private def c624 : Certificate 15 105 := .bad {6,7,9}
private def c625 : Certificate 15 105 := .bad {6,7,9}
private def c626 : Certificate 15 105 := .split 6 c623 c624 c625
private def c627 : Certificate 15 105 := .split 9 c615 c616 c626
private def c628 : Certificate 15 105 := .bad {2,4,7}
private def c629 : Certificate 15 105 := .split 7 c614 c627 c628
private def c630 : Certificate 15 105 := .split 4 c597 c613 c629
private def c631 : Certificate 15 105 := .bad {3,5,13}
private def c632 : Certificate 15 105 := .split 13 c569 c630 c631
private def c633 : Certificate 15 105 := .split 10 c567 c568 c632
private def c634 : Certificate 15 105 := .bad {3,4,5}
private def c635 : Certificate 15 105 := .bad {3,4,5}
private def c636 : Certificate 15 105 := .bad {2,4,7}
private def c637 : Certificate 15 105 := .bad {3,5,9}
private def c638 : Certificate 15 105 := .bad {3,5,9}
private def c639 : Certificate 15 105 := .bad {1,3,10}
private def c640 : Certificate 15 105 := .bad {2,4,11}
private def c641 : Certificate 15 105 := .bad {6,7,14}
private def c642 : Certificate 15 105 := .bad {6,7,14}
private def c643 : Certificate 15 105 := .leaf 76
private def c644 : Certificate 15 105 := .split 14 c641 c642 c643
private def c645 : Certificate 15 105 := .bad {3,4,13}
private def c646 : Certificate 15 105 := .bad {3,4,13}
private def c647 : Certificate 15 105 := .split 13 c644 c645 c646
private def c648 : Certificate 15 105 := .bad {2,4,11}
private def c649 : Certificate 15 105 := .split 11 c640 c647 c648
private def c650 : Certificate 15 105 := .bad {1,3,10}
private def c651 : Certificate 15 105 := .split 10 c639 c649 c650
private def c652 : Certificate 15 105 := .split 9 c637 c638 c651
private def c653 : Certificate 15 105 := .bad {2,4,7}
private def c654 : Certificate 15 105 := .split 7 c636 c652 c653
private def c655 : Certificate 15 105 := .bad {1,3,6}
private def c656 : Certificate 15 105 := .bad {1,3,6}
private def c657 : Certificate 15 105 := .split 6 c654 c655 c656
private def c658 : Certificate 15 105 := .split 4 c634 c635 c657
private def c659 : Certificate 15 105 := .split 3 c566 c633 c658
private def c660 : Certificate 15 105 := .bad {1,2,12}
private def c661 : Certificate 15 105 := .split 12 c541 c659 c660
private def c662 : Certificate 15 105 := .bad {1,2,8}
private def c663 : Certificate 15 105 := .split 8 c540 c661 c662
private def c664 : Certificate 15 105 := .split 5 c538 c539 c663
private def c665 : Certificate 15 105 := .leaf 53
private def c666 : Certificate 15 105 := .bad {6,9,14}
private def c667 : Certificate 15 105 := .bad {6,9,14}
private def c668 : Certificate 15 105 := .split 14 c665 c666 c667
private def c669 : Certificate 15 105 := .bad {3,9,13}
private def c670 : Certificate 15 105 := .bad {3,9,13}
private def c671 : Certificate 15 105 := .split 13 c668 c669 c670
private def c672 : Certificate 15 105 := .bad {3,9,13}
private def c673 : Certificate 15 105 := .bad {6,9,14}
private def c674 : Certificate 15 105 := .leaf 68
private def c675 : Certificate 15 105 := .bad {6,9,14}
private def c676 : Certificate 15 105 := .split 14 c673 c674 c675
private def c677 : Certificate 15 105 := .bad {3,9,13}
private def c678 : Certificate 15 105 := .split 13 c672 c676 c677
private def c679 : Certificate 15 105 := .bad {3,9,13}
private def c680 : Certificate 15 105 := .bad {3,9,13}
private def c681 : Certificate 15 105 := .bad {6,9,14}
private def c682 : Certificate 15 105 := .bad {6,9,14}
private def c683 : Certificate 15 105 := .leaf 29
private def c684 : Certificate 15 105 := .split 14 c681 c682 c683
private def c685 : Certificate 15 105 := .split 13 c679 c680 c684
private def c686 : Certificate 15 105 := .split 9 c671 c678 c685
private def c687 : Certificate 15 105 := .bad {1,5,12}
private def c688 : Certificate 15 105 := .bad {1,5,12}
private def c689 : Certificate 15 105 := .split 12 c686 c687 c688
private def c690 : Certificate 15 105 := .bad {2,4,11}
private def c691 : Certificate 15 105 := .bad {2,4,11}
private def c692 : Certificate 15 105 := .split 11 c689 c690 c691
private def c693 : Certificate 15 105 := .bad {3,4,5}
private def c694 : Certificate 15 105 := .bad {3,4,5}
private def c695 : Certificate 15 105 := .split 5 c692 c693 c694
private def c696 : Certificate 15 105 := .bad {3,4,5}
private def c697 : Certificate 15 105 := .bad {3,4,9}
private def c698 : Certificate 15 105 := .bad {3,4,9}
private def c699 : Certificate 15 105 := .bad {2,4,11}
private def c700 : Certificate 15 105 := .bad {2,4,11}
private def c701 : Certificate 15 105 := .bad {1,5,12}
private def c702 : Certificate 15 105 := .bad {1,5,12}
private def c703 : Certificate 15 105 := .bad {3,4,13}
private def c704 : Certificate 15 105 := .bad {3,4,13}
private def c705 : Certificate 15 105 := .bad {6,9,14}
private def c706 : Certificate 15 105 := .bad {6,9,14}
private def c707 : Certificate 15 105 := .leaf 93
private def c708 : Certificate 15 105 := .split 14 c705 c706 c707
private def c709 : Certificate 15 105 := .split 13 c703 c704 c708
private def c710 : Certificate 15 105 := .split 12 c701 c702 c709
private def c711 : Certificate 15 105 := .split 11 c699 c700 c710
private def c712 : Certificate 15 105 := .split 9 c697 c698 c711
private def c713 : Certificate 15 105 := .bad {3,4,5}
private def c714 : Certificate 15 105 := .split 5 c696 c712 c713
private def c715 : Certificate 15 105 := .bad {3,4,5}
private def c716 : Certificate 15 105 := .bad {3,4,5}
private def c717 : Certificate 15 105 := .bad {3,4,9}
private def c718 : Certificate 15 105 := .bad {3,4,9}
private def c719 : Certificate 15 105 := .bad {2,4,11}
private def c720 : Certificate 15 105 := .bad {1,5,12}
private def c721 : Certificate 15 105 := .bad {3,4,13}
private def c722 : Certificate 15 105 := .bad {3,4,13}
private def c723 : Certificate 15 105 := .bad {6,9,14}
private def c724 : Certificate 15 105 := .bad {6,9,14}
private def c725 : Certificate 15 105 := .leaf 18
private def c726 : Certificate 15 105 := .split 14 c723 c724 c725
private def c727 : Certificate 15 105 := .split 13 c721 c722 c726
private def c728 : Certificate 15 105 := .bad {1,5,12}
private def c729 : Certificate 15 105 := .split 12 c720 c727 c728
private def c730 : Certificate 15 105 := .bad {2,4,11}
private def c731 : Certificate 15 105 := .split 11 c719 c729 c730
private def c732 : Certificate 15 105 := .split 9 c717 c718 c731
private def c733 : Certificate 15 105 := .split 5 c715 c716 c732
private def c734 : Certificate 15 105 := .split 4 c695 c714 c733
private def c735 : Certificate 15 105 := .bad {1,3,10}
private def c736 : Certificate 15 105 := .bad {1,3,10}
private def c737 : Certificate 15 105 := .split 10 c734 c735 c736
private def c738 : Certificate 15 105 := .bad {6,7,8}
private def c739 : Certificate 15 105 := .bad {6,7,8}
private def c740 : Certificate 15 105 := .split 7 c737 c738 c739
private def c741 : Certificate 15 105 := .bad {1,3,6}
private def c742 : Certificate 15 105 := .bad {1,3,6}
private def c743 : Certificate 15 105 := .split 6 c740 c741 c742
private def c744 : Certificate 15 105 := .bad {1,3,10}
private def c745 : Certificate 15 105 := .bad {1,3,10}
private def c746 : Certificate 15 105 := .bad {3,4,5}
private def c747 : Certificate 15 105 := .bad {3,4,5}
private def c748 : Certificate 15 105 := .bad {3,4,9}
private def c749 : Certificate 15 105 := .bad {1,5,12}
private def c750 : Certificate 15 105 := .bad {3,4,13}
private def c751 : Certificate 15 105 := .bad {6,9,14}
private def c752 : Certificate 15 105 := .leaf 64
private def c753 : Certificate 15 105 := .bad {6,9,14}
private def c754 : Certificate 15 105 := .split 14 c751 c752 c753
private def c755 : Certificate 15 105 := .bad {3,4,13}
private def c756 : Certificate 15 105 := .split 13 c750 c754 c755
private def c757 : Certificate 15 105 := .bad {1,5,12}
private def c758 : Certificate 15 105 := .split 12 c749 c756 c757
private def c759 : Certificate 15 105 := .bad {2,4,11}
private def c760 : Certificate 15 105 := .bad {2,4,11}
private def c761 : Certificate 15 105 := .split 11 c758 c759 c760
private def c762 : Certificate 15 105 := .bad {3,4,9}
private def c763 : Certificate 15 105 := .split 9 c748 c761 c762
private def c764 : Certificate 15 105 := .bad {6,7,8}
private def c765 : Certificate 15 105 := .bad {6,7,8}
private def c766 : Certificate 15 105 := .split 6 c763 c764 c765
private def c767 : Certificate 15 105 := .bad {2,4,7}
private def c768 : Certificate 15 105 := .bad {2,4,7}
private def c769 : Certificate 15 105 := .split 7 c766 c767 c768
private def c770 : Certificate 15 105 := .split 5 c746 c747 c769
private def c771 : Certificate 15 105 := .bad {2,4,11}
private def c772 : Certificate 15 105 := .bad {2,4,11}
private def c773 : Certificate 15 105 := .leaf 58
private def c774 : Certificate 15 105 := .bad {6,7,8}
private def c775 : Certificate 15 105 := .bad {6,7,8}
private def c776 : Certificate 15 105 := .split 7 c773 c774 c775
private def c777 : Certificate 15 105 := .bad {6,7,8}
private def c778 : Certificate 15 105 := .leaf 59
private def c779 : Certificate 15 105 := .bad {6,7,8}
private def c780 : Certificate 15 105 := .split 7 c777 c778 c779
private def c781 : Certificate 15 105 := .bad {6,7,8}
private def c782 : Certificate 15 105 := .bad {6,7,8}
private def c783 : Certificate 15 105 := .leaf 57
private def c784 : Certificate 15 105 := .split 7 c781 c782 c783
private def c785 : Certificate 15 105 := .split 6 c776 c780 c784
private def c786 : Certificate 15 105 := .bad {3,5,13}
private def c787 : Certificate 15 105 := .bad {3,5,13}
private def c788 : Certificate 15 105 := .split 13 c785 c786 c787
private def c789 : Certificate 15 105 := .bad {1,5,12}
private def c790 : Certificate 15 105 := .bad {1,5,12}
private def c791 : Certificate 15 105 := .split 12 c788 c789 c790
private def c792 : Certificate 15 105 := .bad {1,5,12}
private def c793 : Certificate 15 105 := .bad {1,5,12}
private def c794 : Certificate 15 105 := .bad {3,5,13}
private def c795 : Certificate 15 105 := .bad {3,5,13}
private def c796 : Certificate 15 105 := .leaf 97
private def c797 : Certificate 15 105 := .bad {6,7,8}
private def c798 : Certificate 15 105 := .bad {6,7,8}
private def c799 : Certificate 15 105 := .split 7 c796 c797 c798
private def c800 : Certificate 15 105 := .bad {6,7,8}
private def c801 : Certificate 15 105 := .leaf 98
private def c802 : Certificate 15 105 := .bad {6,7,8}
private def c803 : Certificate 15 105 := .split 7 c800 c801 c802
private def c804 : Certificate 15 105 := .bad {6,7,8}
private def c805 : Certificate 15 105 := .bad {6,7,8}
private def c806 : Certificate 15 105 := .leaf 96
private def c807 : Certificate 15 105 := .split 7 c804 c805 c806
private def c808 : Certificate 15 105 := .split 6 c799 c803 c807
private def c809 : Certificate 15 105 := .split 13 c794 c795 c808
private def c810 : Certificate 15 105 := .split 12 c792 c793 c809
private def c811 : Certificate 15 105 := .bad {1,5,12}
private def c812 : Certificate 15 105 := .bad {3,5,13}
private def c813 : Certificate 15 105 := .leaf 37
private def c814 : Certificate 15 105 := .bad {6,7,8}
private def c815 : Certificate 15 105 := .bad {6,7,8}
private def c816 : Certificate 15 105 := .split 7 c813 c814 c815
private def c817 : Certificate 15 105 := .bad {6,7,8}
private def c818 : Certificate 15 105 := .leaf 38
private def c819 : Certificate 15 105 := .bad {6,7,8}
private def c820 : Certificate 15 105 := .split 7 c817 c818 c819
private def c821 : Certificate 15 105 := .bad {6,7,8}
private def c822 : Certificate 15 105 := .bad {6,7,8}
private def c823 : Certificate 15 105 := .leaf 36
private def c824 : Certificate 15 105 := .split 7 c821 c822 c823
private def c825 : Certificate 15 105 := .split 6 c816 c820 c824
private def c826 : Certificate 15 105 := .bad {3,5,13}
private def c827 : Certificate 15 105 := .split 13 c812 c825 c826
private def c828 : Certificate 15 105 := .bad {1,5,12}
private def c829 : Certificate 15 105 := .split 12 c811 c827 c828
private def c830 : Certificate 15 105 := .split 5 c791 c810 c829
private def c831 : Certificate 15 105 := .bad {8,9,14}
private def c832 : Certificate 15 105 := .bad {8,9,14}
private def c833 : Certificate 15 105 := .split 14 c830 c831 c832
private def c834 : Certificate 15 105 := .split 11 c771 c772 c833
private def c835 : Certificate 15 105 := .bad {3,4,9}
private def c836 : Certificate 15 105 := .bad {3,4,9}
private def c837 : Certificate 15 105 := .split 9 c834 c835 c836
private def c838 : Certificate 15 105 := .bad {3,4,5}
private def c839 : Certificate 15 105 := .bad {3,4,5}
private def c840 : Certificate 15 105 := .bad {3,4,9}
private def c841 : Certificate 15 105 := .bad {3,4,9}
private def c842 : Certificate 15 105 := .bad {2,4,11}
private def c843 : Certificate 15 105 := .bad {1,5,12}
private def c844 : Certificate 15 105 := .bad {3,4,13}
private def c845 : Certificate 15 105 := .bad {6,9,14}
private def c846 : Certificate 15 105 := .bad {6,9,14}
private def c847 : Certificate 15 105 := .leaf 20
private def c848 : Certificate 15 105 := .split 14 c845 c846 c847
private def c849 : Certificate 15 105 := .bad {3,4,13}
private def c850 : Certificate 15 105 := .split 13 c844 c848 c849
private def c851 : Certificate 15 105 := .bad {1,5,12}
private def c852 : Certificate 15 105 := .split 12 c843 c850 c851
private def c853 : Certificate 15 105 := .bad {2,4,11}
private def c854 : Certificate 15 105 := .split 11 c842 c852 c853
private def c855 : Certificate 15 105 := .split 9 c840 c841 c854
private def c856 : Certificate 15 105 := .bad {6,7,8}
private def c857 : Certificate 15 105 := .bad {6,7,8}
private def c858 : Certificate 15 105 := .split 6 c855 c856 c857
private def c859 : Certificate 15 105 := .bad {2,4,7}
private def c860 : Certificate 15 105 := .bad {2,4,7}
private def c861 : Certificate 15 105 := .split 7 c858 c859 c860
private def c862 : Certificate 15 105 := .split 5 c838 c839 c861
private def c863 : Certificate 15 105 := .split 4 c770 c837 c862
private def c864 : Certificate 15 105 := .split 10 c744 c745 c863
private def c865 : Certificate 15 105 := .bad {1,3,10}
private def c866 : Certificate 15 105 := .bad {3,4,5}
private def c867 : Certificate 15 105 := .bad {3,4,9}
private def c868 : Certificate 15 105 := .bad {1,5,12}
private def c869 : Certificate 15 105 := .bad {1,5,12}
private def c870 : Certificate 15 105 := .bad {3,4,13}
private def c871 : Certificate 15 105 := .bad {6,9,14}
private def c872 : Certificate 15 105 := .leaf 73
private def c873 : Certificate 15 105 := .bad {6,9,14}
private def c874 : Certificate 15 105 := .split 14 c871 c872 c873
private def c875 : Certificate 15 105 := .bad {3,4,13}
private def c876 : Certificate 15 105 := .split 13 c870 c874 c875
private def c877 : Certificate 15 105 := .split 12 c868 c869 c876
private def c878 : Certificate 15 105 := .bad {2,4,11}
private def c879 : Certificate 15 105 := .bad {2,4,11}
private def c880 : Certificate 15 105 := .split 11 c877 c878 c879
private def c881 : Certificate 15 105 := .bad {3,4,9}
private def c882 : Certificate 15 105 := .split 9 c867 c880 c881
private def c883 : Certificate 15 105 := .bad {3,4,5}
private def c884 : Certificate 15 105 := .split 5 c866 c882 c883
private def c885 : Certificate 15 105 := .bad {3,4,5}
private def c886 : Certificate 15 105 := .bad {3,4,9}
private def c887 : Certificate 15 105 := .bad {2,4,11}
private def c888 : Certificate 15 105 := .bad {2,4,11}
private def c889 : Certificate 15 105 := .bad {1,5,12}
private def c890 : Certificate 15 105 := .bad {1,5,12}
private def c891 : Certificate 15 105 := .bad {3,4,13}
private def c892 : Certificate 15 105 := .bad {3,4,13}
private def c893 : Certificate 15 105 := .bad {6,9,14}
private def c894 : Certificate 15 105 := .leaf 100
private def c895 : Certificate 15 105 := .bad {6,9,14}
private def c896 : Certificate 15 105 := .split 14 c893 c894 c895
private def c897 : Certificate 15 105 := .split 13 c891 c892 c896
private def c898 : Certificate 15 105 := .split 12 c889 c890 c897
private def c899 : Certificate 15 105 := .split 11 c887 c888 c898
private def c900 : Certificate 15 105 := .bad {3,4,9}
private def c901 : Certificate 15 105 := .split 9 c886 c899 c900
private def c902 : Certificate 15 105 := .bad {3,4,5}
private def c903 : Certificate 15 105 := .split 5 c885 c901 c902
private def c904 : Certificate 15 105 := .bad {2,4,11}
private def c905 : Certificate 15 105 := .leaf 49
private def c906 : Certificate 15 105 := .bad {6,9,14}
private def c907 : Certificate 15 105 := .bad {6,9,14}
private def c908 : Certificate 15 105 := .split 14 c905 c906 c907
private def c909 : Certificate 15 105 := .bad {1,5,12}
private def c910 : Certificate 15 105 := .bad {1,5,12}
private def c911 : Certificate 15 105 := .split 12 c908 c909 c910
private def c912 : Certificate 15 105 := .bad {3,5,9}
private def c913 : Certificate 15 105 := .bad {3,5,9}
private def c914 : Certificate 15 105 := .split 9 c911 c912 c913
private def c915 : Certificate 15 105 := .bad {3,5,9}
private def c916 : Certificate 15 105 := .bad {1,5,12}
private def c917 : Certificate 15 105 := .bad {1,5,12}
private def c918 : Certificate 15 105 := .bad {6,9,14}
private def c919 : Certificate 15 105 := .leaf 40
private def c920 : Certificate 15 105 := .bad {6,9,14}
private def c921 : Certificate 15 105 := .split 14 c918 c919 c920
private def c922 : Certificate 15 105 := .split 12 c916 c917 c921
private def c923 : Certificate 15 105 := .bad {3,5,9}
private def c924 : Certificate 15 105 := .split 9 c915 c922 c923
private def c925 : Certificate 15 105 := .bad {3,5,9}
private def c926 : Certificate 15 105 := .bad {3,5,9}
private def c927 : Certificate 15 105 := .bad {1,5,12}
private def c928 : Certificate 15 105 := .bad {6,9,14}
private def c929 : Certificate 15 105 := .bad {6,9,14}
private def c930 : Certificate 15 105 := .leaf 19
private def c931 : Certificate 15 105 := .split 14 c928 c929 c930
private def c932 : Certificate 15 105 := .bad {1,5,12}
private def c933 : Certificate 15 105 := .split 12 c927 c931 c932
private def c934 : Certificate 15 105 := .split 9 c925 c926 c933
private def c935 : Certificate 15 105 := .split 5 c914 c924 c934
private def c936 : Certificate 15 105 := .bad {3,4,13}
private def c937 : Certificate 15 105 := .bad {3,4,13}
private def c938 : Certificate 15 105 := .split 13 c935 c936 c937
private def c939 : Certificate 15 105 := .bad {2,4,11}
private def c940 : Certificate 15 105 := .split 11 c904 c938 c939
private def c941 : Certificate 15 105 := .split 4 c884 c903 c940
private def c942 : Certificate 15 105 := .bad {1,3,10}
private def c943 : Certificate 15 105 := .split 10 c865 c941 c942
private def c944 : Certificate 15 105 := .bad {6,7,8}
private def c945 : Certificate 15 105 := .bad {6,7,8}
private def c946 : Certificate 15 105 := .split 7 c943 c944 c945
private def c947 : Certificate 15 105 := .bad {1,3,6}
private def c948 : Certificate 15 105 := .bad {1,3,6}
private def c949 : Certificate 15 105 := .split 6 c946 c947 c948
private def c950 : Certificate 15 105 := .split 3 c743 c864 c949
private def c951 : Certificate 15 105 := .bad {1,2,8}
private def c952 : Certificate 15 105 := .bad {1,2,8}
private def c953 : Certificate 15 105 := .split 8 c950 c951 c952
private def c954 : Certificate 15 105 := .bad {1,2,5}
private def c955 : Certificate 15 105 := .bad {1,2,5}
private def c956 : Certificate 15 105 := .bad {1,2,8}
private def c957 : Certificate 15 105 := .bad {1,2,8}
private def c958 : Certificate 15 105 := .bad {1,2,12}
private def c959 : Certificate 15 105 := .bad {3,4,5}
private def c960 : Certificate 15 105 := .bad {3,4,5}
private def c961 : Certificate 15 105 := .bad {2,4,7}
private def c962 : Certificate 15 105 := .bad {2,4,7}
private def c963 : Certificate 15 105 := .bad {3,4,9}
private def c964 : Certificate 15 105 := .bad {3,4,9}
private def c965 : Certificate 15 105 := .bad {10,11,12}
private def c966 : Certificate 15 105 := .bad {3,4,13}
private def c967 : Certificate 15 105 := .bad {3,4,13}
private def c968 : Certificate 15 105 := .bad {6,7,14}
private def c969 : Certificate 15 105 := .bad {6,7,14}
private def c970 : Certificate 15 105 := .leaf 12
private def c971 : Certificate 15 105 := .split 14 c968 c969 c970
private def c972 : Certificate 15 105 := .split 13 c966 c967 c971
private def c973 : Certificate 15 105 := .bad {10,11,12}
private def c974 : Certificate 15 105 := .split 11 c965 c972 c973
private def c975 : Certificate 15 105 := .bad {1,3,10}
private def c976 : Certificate 15 105 := .bad {1,3,10}
private def c977 : Certificate 15 105 := .split 10 c974 c975 c976
private def c978 : Certificate 15 105 := .split 9 c963 c964 c977
private def c979 : Certificate 15 105 := .split 7 c961 c962 c978
private def c980 : Certificate 15 105 := .bad {1,3,6}
private def c981 : Certificate 15 105 := .bad {1,3,6}
private def c982 : Certificate 15 105 := .split 6 c979 c980 c981
private def c983 : Certificate 15 105 := .split 4 c959 c960 c982
private def c984 : Certificate 15 105 := .bad {1,3,10}
private def c985 : Certificate 15 105 := .bad {1,3,10}
private def c986 : Certificate 15 105 := .bad {3,5,13}
private def c987 : Certificate 15 105 := .bad {6,7,8}
private def c988 : Certificate 15 105 := .bad {3,4,9}
private def c989 : Certificate 15 105 := .bad {6,7,14}
private def c990 : Certificate 15 105 := .leaf 62
private def c991 : Certificate 15 105 := .bad {6,7,14}
private def c992 : Certificate 15 105 := .split 14 c989 c990 c991
private def c993 : Certificate 15 105 := .bad {2,4,11}
private def c994 : Certificate 15 105 := .bad {2,4,11}
private def c995 : Certificate 15 105 := .split 11 c992 c993 c994
private def c996 : Certificate 15 105 := .bad {3,4,9}
private def c997 : Certificate 15 105 := .split 9 c988 c995 c996
private def c998 : Certificate 15 105 := .bad {6,7,8}
private def c999 : Certificate 15 105 := .split 6 c987 c997 c998
private def c1000 : Certificate 15 105 := .bad {2,4,7}
private def c1001 : Certificate 15 105 := .bad {2,4,7}
private def c1002 : Certificate 15 105 := .split 7 c999 c1000 c1001
private def c1003 : Certificate 15 105 := .bad {2,4,7}
private def c1004 : Certificate 15 105 := .bad {6,7,8}
private def c1005 : Certificate 15 105 := .bad {6,8,14}
private def c1006 : Certificate 15 105 := .leaf 23
private def c1007 : Certificate 15 105 := .bad {6,8,14}
private def c1008 : Certificate 15 105 := .split 14 c1005 c1006 c1007
private def c1009 : Certificate 15 105 := .bad {2,4,11}
private def c1010 : Certificate 15 105 := .bad {2,4,11}
private def c1011 : Certificate 15 105 := .split 11 c1008 c1009 c1010
private def c1012 : Certificate 15 105 := .bad {3,4,9}
private def c1013 : Certificate 15 105 := .bad {3,4,9}
private def c1014 : Certificate 15 105 := .split 9 c1011 c1012 c1013
private def c1015 : Certificate 15 105 := .bad {6,7,8}
private def c1016 : Certificate 15 105 := .split 6 c1004 c1014 c1015
private def c1017 : Certificate 15 105 := .bad {2,4,7}
private def c1018 : Certificate 15 105 := .split 7 c1003 c1016 c1017
private def c1019 : Certificate 15 105 := .bad {2,4,7}
private def c1020 : Certificate 15 105 := .bad {2,4,7}
private def c1021 : Certificate 15 105 := .bad {3,4,9}
private def c1022 : Certificate 15 105 := .bad {3,4,9}
private def c1023 : Certificate 15 105 := .bad {6,7,14}
private def c1024 : Certificate 15 105 := .bad {6,7,14}
private def c1025 : Certificate 15 105 := .bad {10,11,14}
private def c1026 : Certificate 15 105 := .leaf 14
private def c1027 : Certificate 15 105 := .bad {10,11,14}
private def c1028 : Certificate 15 105 := .split 11 c1025 c1026 c1027
private def c1029 : Certificate 15 105 := .split 14 c1023 c1024 c1028
private def c1030 : Certificate 15 105 := .bad {6,7,14}
private def c1031 : Certificate 15 105 := .leaf 11
private def c1032 : Certificate 15 105 := .bad {10,11,14}
private def c1033 : Certificate 15 105 := .bad {10,11,14}
private def c1034 : Certificate 15 105 := .split 11 c1031 c1032 c1033
private def c1035 : Certificate 15 105 := .bad {6,7,14}
private def c1036 : Certificate 15 105 := .split 14 c1030 c1034 c1035
private def c1037 : Certificate 15 105 := .bad {10,11,14}
private def c1038 : Certificate 15 105 := .bad {10,11,14}
private def c1039 : Certificate 15 105 := .leaf 5
private def c1040 : Certificate 15 105 := .split 11 c1037 c1038 c1039
private def c1041 : Certificate 15 105 := .bad {6,7,14}
private def c1042 : Certificate 15 105 := .bad {6,7,14}
private def c1043 : Certificate 15 105 := .split 14 c1040 c1041 c1042
private def c1044 : Certificate 15 105 := .split 6 c1029 c1036 c1043
private def c1045 : Certificate 15 105 := .split 9 c1021 c1022 c1044
private def c1046 : Certificate 15 105 := .split 7 c1019 c1020 c1045
private def c1047 : Certificate 15 105 := .split 4 c1002 c1018 c1046
private def c1048 : Certificate 15 105 := .bad {3,5,13}
private def c1049 : Certificate 15 105 := .split 13 c986 c1047 c1048
private def c1050 : Certificate 15 105 := .split 10 c984 c985 c1049
private def c1051 : Certificate 15 105 := .bad {3,4,5}
private def c1052 : Certificate 15 105 := .bad {3,4,5}
private def c1053 : Certificate 15 105 := .bad {2,4,7}
private def c1054 : Certificate 15 105 := .bad {2,4,7}
private def c1055 : Certificate 15 105 := .bad {3,5,9}
private def c1056 : Certificate 15 105 := .bad {3,5,9}
private def c1057 : Certificate 15 105 := .bad {1,3,10}
private def c1058 : Certificate 15 105 := .bad {10,11,12}
private def c1059 : Certificate 15 105 := .bad {6,7,14}
private def c1060 : Certificate 15 105 := .bad {6,7,14}
private def c1061 : Certificate 15 105 := .leaf 13
private def c1062 : Certificate 15 105 := .split 14 c1059 c1060 c1061
private def c1063 : Certificate 15 105 := .bad {3,4,13}
private def c1064 : Certificate 15 105 := .bad {3,4,13}
private def c1065 : Certificate 15 105 := .split 13 c1062 c1063 c1064
private def c1066 : Certificate 15 105 := .bad {10,11,12}
private def c1067 : Certificate 15 105 := .split 11 c1058 c1065 c1066
private def c1068 : Certificate 15 105 := .bad {1,3,10}
private def c1069 : Certificate 15 105 := .split 10 c1057 c1067 c1068
private def c1070 : Certificate 15 105 := .split 9 c1055 c1056 c1069
private def c1071 : Certificate 15 105 := .split 7 c1053 c1054 c1070
private def c1072 : Certificate 15 105 := .bad {1,3,6}
private def c1073 : Certificate 15 105 := .bad {1,3,6}
private def c1074 : Certificate 15 105 := .split 6 c1071 c1072 c1073
private def c1075 : Certificate 15 105 := .split 4 c1051 c1052 c1074
private def c1076 : Certificate 15 105 := .split 3 c983 c1050 c1075
private def c1077 : Certificate 15 105 := .bad {1,2,12}
private def c1078 : Certificate 15 105 := .split 12 c958 c1076 c1077
private def c1079 : Certificate 15 105 := .split 8 c956 c957 c1078
private def c1080 : Certificate 15 105 := .split 5 c954 c955 c1079
private def c1081 : Certificate 15 105 := .split 2 c664 c953 c1080
private def c1082 : Certificate 15 105 := .bad {1,2,5}
private def c1083 : Certificate 15 105 := .bad {1,2,8}
private def c1084 : Certificate 15 105 := .bad {1,2,12}
private def c1085 : Certificate 15 105 := .bad {3,4,5}
private def c1086 : Certificate 15 105 := .bad {2,4,7}
private def c1087 : Certificate 15 105 := .bad {3,4,9}
private def c1088 : Certificate 15 105 := .bad {3,4,9}
private def c1089 : Certificate 15 105 := .bad {2,4,11}
private def c1090 : Certificate 15 105 := .bad {3,4,13}
private def c1091 : Certificate 15 105 := .bad {3,4,13}
private def c1092 : Certificate 15 105 := .bad {6,7,14}
private def c1093 : Certificate 15 105 := .bad {6,7,14}
private def c1094 : Certificate 15 105 := .leaf 87
private def c1095 : Certificate 15 105 := .split 14 c1092 c1093 c1094
private def c1096 : Certificate 15 105 := .split 13 c1090 c1091 c1095
private def c1097 : Certificate 15 105 := .bad {2,4,11}
private def c1098 : Certificate 15 105 := .split 11 c1089 c1096 c1097
private def c1099 : Certificate 15 105 := .bad {1,3,10}
private def c1100 : Certificate 15 105 := .bad {1,3,10}
private def c1101 : Certificate 15 105 := .split 10 c1098 c1099 c1100
private def c1102 : Certificate 15 105 := .split 9 c1087 c1088 c1101
private def c1103 : Certificate 15 105 := .bad {2,4,7}
private def c1104 : Certificate 15 105 := .split 7 c1086 c1102 c1103
private def c1105 : Certificate 15 105 := .bad {1,3,6}
private def c1106 : Certificate 15 105 := .bad {1,3,6}
private def c1107 : Certificate 15 105 := .split 6 c1104 c1105 c1106
private def c1108 : Certificate 15 105 := .bad {3,4,5}
private def c1109 : Certificate 15 105 := .split 4 c1085 c1107 c1108
private def c1110 : Certificate 15 105 := .bad {3,4,5}
private def c1111 : Certificate 15 105 := .bad {1,3,6}
private def c1112 : Certificate 15 105 := .bad {2,4,7}
private def c1113 : Certificate 15 105 := .bad {2,4,11}
private def c1114 : Certificate 15 105 := .bad {3,5,13}
private def c1115 : Certificate 15 105 := .bad {3,5,13}
private def c1116 : Certificate 15 105 := .bad {6,8,14}
private def c1117 : Certificate 15 105 := .bad {6,8,14}
private def c1118 : Certificate 15 105 := .leaf 88
private def c1119 : Certificate 15 105 := .split 14 c1116 c1117 c1118
private def c1120 : Certificate 15 105 := .split 13 c1114 c1115 c1119
private def c1121 : Certificate 15 105 := .bad {2,4,11}
private def c1122 : Certificate 15 105 := .split 11 c1113 c1120 c1121
private def c1123 : Certificate 15 105 := .bad {1,3,10}
private def c1124 : Certificate 15 105 := .bad {1,3,10}
private def c1125 : Certificate 15 105 := .split 10 c1122 c1123 c1124
private def c1126 : Certificate 15 105 := .bad {3,4,9}
private def c1127 : Certificate 15 105 := .bad {3,4,9}
private def c1128 : Certificate 15 105 := .split 9 c1125 c1126 c1127
private def c1129 : Certificate 15 105 := .bad {2,4,7}
private def c1130 : Certificate 15 105 := .split 7 c1112 c1128 c1129
private def c1131 : Certificate 15 105 := .bad {1,3,6}
private def c1132 : Certificate 15 105 := .split 6 c1111 c1130 c1131
private def c1133 : Certificate 15 105 := .bad {3,4,5}
private def c1134 : Certificate 15 105 := .split 4 c1110 c1132 c1133
private def c1135 : Certificate 15 105 := .bad {1,3,6}
private def c1136 : Certificate 15 105 := .bad {1,3,6}
private def c1137 : Certificate 15 105 := .bad {3,5,9}
private def c1138 : Certificate 15 105 := .bad {3,4,13}
private def c1139 : Certificate 15 105 := .bad {10,12,13}
private def c1140 : Certificate 15 105 := .bad {10,12,13}
private def c1141 : Certificate 15 105 := .bad {6,7,14}
private def c1142 : Certificate 15 105 := .leaf 71
private def c1143 : Certificate 15 105 := .bad {6,7,14}
private def c1144 : Certificate 15 105 := .split 14 c1141 c1142 c1143
private def c1145 : Certificate 15 105 := .bad {2,7,11}
private def c1146 : Certificate 15 105 := .bad {2,7,11}
private def c1147 : Certificate 15 105 := .split 11 c1144 c1145 c1146
private def c1148 : Certificate 15 105 := .bad {2,7,11}
private def c1149 : Certificate 15 105 := .bad {6,7,14}
private def c1150 : Certificate 15 105 := .bad {6,7,14}
private def c1151 : Certificate 15 105 := .leaf 86
private def c1152 : Certificate 15 105 := .split 14 c1149 c1150 c1151
private def c1153 : Certificate 15 105 := .bad {2,7,11}
private def c1154 : Certificate 15 105 := .split 11 c1148 c1152 c1153
private def c1155 : Certificate 15 105 := .bad {2,7,11}
private def c1156 : Certificate 15 105 := .bad {2,7,11}
private def c1157 : Certificate 15 105 := .leaf 35
private def c1158 : Certificate 15 105 := .bad {6,7,14}
private def c1159 : Certificate 15 105 := .bad {6,7,14}
private def c1160 : Certificate 15 105 := .split 14 c1157 c1158 c1159
private def c1161 : Certificate 15 105 := .split 11 c1155 c1156 c1160
private def c1162 : Certificate 15 105 := .split 7 c1147 c1154 c1161
private def c1163 : Certificate 15 105 := .split 10 c1139 c1140 c1162
private def c1164 : Certificate 15 105 := .bad {3,4,13}
private def c1165 : Certificate 15 105 := .split 13 c1138 c1163 c1164
private def c1166 : Certificate 15 105 := .bad {2,4,7}
private def c1167 : Certificate 15 105 := .bad {2,4,11}
private def c1168 : Certificate 15 105 := .bad {3,4,13}
private def c1169 : Certificate 15 105 := .bad {3,4,13}
private def c1170 : Certificate 15 105 := .bad {6,7,14}
private def c1171 : Certificate 15 105 := .bad {6,7,14}
private def c1172 : Certificate 15 105 := .leaf 89
private def c1173 : Certificate 15 105 := .split 14 c1170 c1171 c1172
private def c1174 : Certificate 15 105 := .bad {10,11,13}
private def c1175 : Certificate 15 105 := .bad {10,11,13}
private def c1176 : Certificate 15 105 := .split 10 c1173 c1174 c1175
private def c1177 : Certificate 15 105 := .split 13 c1168 c1169 c1176
private def c1178 : Certificate 15 105 := .bad {2,4,11}
private def c1179 : Certificate 15 105 := .split 11 c1167 c1177 c1178
private def c1180 : Certificate 15 105 := .bad {2,4,7}
private def c1181 : Certificate 15 105 := .split 7 c1166 c1179 c1180
private def c1182 : Certificate 15 105 := .bad {2,4,7}
private def c1183 : Certificate 15 105 := .bad {2,4,11}
private def c1184 : Certificate 15 105 := .bad {10,11,13}
private def c1185 : Certificate 15 105 := .bad {6,7,14}
private def c1186 : Certificate 15 105 := .bad {6,7,14}
private def c1187 : Certificate 15 105 := .leaf 80
private def c1188 : Certificate 15 105 := .split 14 c1185 c1186 c1187
private def c1189 : Certificate 15 105 := .bad {10,11,13}
private def c1190 : Certificate 15 105 := .split 10 c1184 c1188 c1189
private def c1191 : Certificate 15 105 := .bad {3,4,13}
private def c1192 : Certificate 15 105 := .bad {3,4,13}
private def c1193 : Certificate 15 105 := .split 13 c1190 c1191 c1192
private def c1194 : Certificate 15 105 := .bad {2,4,11}
private def c1195 : Certificate 15 105 := .split 11 c1183 c1193 c1194
private def c1196 : Certificate 15 105 := .bad {2,4,7}
private def c1197 : Certificate 15 105 := .split 7 c1182 c1195 c1196
private def c1198 : Certificate 15 105 := .split 4 c1165 c1181 c1197
private def c1199 : Certificate 15 105 := .bad {3,5,9}
private def c1200 : Certificate 15 105 := .split 9 c1137 c1198 c1199
private def c1201 : Certificate 15 105 := .split 6 c1135 c1136 c1200
private def c1202 : Certificate 15 105 := .split 3 c1109 c1134 c1201
private def c1203 : Certificate 15 105 := .bad {1,2,12}
private def c1204 : Certificate 15 105 := .split 12 c1084 c1202 c1203
private def c1205 : Certificate 15 105 := .bad {1,2,8}
private def c1206 : Certificate 15 105 := .split 8 c1083 c1204 c1205
private def c1207 : Certificate 15 105 := .bad {1,2,5}
private def c1208 : Certificate 15 105 := .split 5 c1082 c1206 c1207
private def c1209 : Certificate 15 105 := .bad {1,2,5}
private def c1210 : Certificate 15 105 := .bad {1,2,8}
private def c1211 : Certificate 15 105 := .bad {1,2,12}
private def c1212 : Certificate 15 105 := .bad {1,2,12}
private def c1213 : Certificate 15 105 := .bad {3,4,5}
private def c1214 : Certificate 15 105 := .bad {6,7,8}
private def c1215 : Certificate 15 105 := .bad {3,4,9}
private def c1216 : Certificate 15 105 := .bad {3,4,9}
private def c1217 : Certificate 15 105 := .bad {2,4,11}
private def c1218 : Certificate 15 105 := .bad {2,4,11}
private def c1219 : Certificate 15 105 := .bad {3,4,13}
private def c1220 : Certificate 15 105 := .bad {3,4,13}
private def c1221 : Certificate 15 105 := .bad {6,7,14}
private def c1222 : Certificate 15 105 := .bad {6,7,14}
private def c1223 : Certificate 15 105 := .leaf 102
private def c1224 : Certificate 15 105 := .split 14 c1221 c1222 c1223
private def c1225 : Certificate 15 105 := .split 13 c1219 c1220 c1224
private def c1226 : Certificate 15 105 := .split 11 c1217 c1218 c1225
private def c1227 : Certificate 15 105 := .bad {1,3,10}
private def c1228 : Certificate 15 105 := .bad {1,3,10}
private def c1229 : Certificate 15 105 := .split 10 c1226 c1227 c1228
private def c1230 : Certificate 15 105 := .split 9 c1215 c1216 c1229
private def c1231 : Certificate 15 105 := .bad {6,7,8}
private def c1232 : Certificate 15 105 := .split 7 c1214 c1230 c1231
private def c1233 : Certificate 15 105 := .bad {1,3,6}
private def c1234 : Certificate 15 105 := .bad {1,3,6}
private def c1235 : Certificate 15 105 := .split 6 c1232 c1233 c1234
private def c1236 : Certificate 15 105 := .bad {3,4,5}
private def c1237 : Certificate 15 105 := .split 4 c1213 c1235 c1236
private def c1238 : Certificate 15 105 := .bad {3,4,5}
private def c1239 : Certificate 15 105 := .bad {1,3,6}
private def c1240 : Certificate 15 105 := .bad {6,7,8}
private def c1241 : Certificate 15 105 := .bad {2,4,11}
private def c1242 : Certificate 15 105 := .bad {2,4,11}
private def c1243 : Certificate 15 105 := .bad {3,5,13}
private def c1244 : Certificate 15 105 := .bad {3,5,13}
private def c1245 : Certificate 15 105 := .bad {6,8,14}
private def c1246 : Certificate 15 105 := .bad {6,8,14}
private def c1247 : Certificate 15 105 := .leaf 103
private def c1248 : Certificate 15 105 := .split 14 c1245 c1246 c1247
private def c1249 : Certificate 15 105 := .split 13 c1243 c1244 c1248
private def c1250 : Certificate 15 105 := .split 11 c1241 c1242 c1249
private def c1251 : Certificate 15 105 := .bad {1,3,10}
private def c1252 : Certificate 15 105 := .bad {1,3,10}
private def c1253 : Certificate 15 105 := .split 10 c1250 c1251 c1252
private def c1254 : Certificate 15 105 := .bad {3,4,9}
private def c1255 : Certificate 15 105 := .bad {3,4,9}
private def c1256 : Certificate 15 105 := .split 9 c1253 c1254 c1255
private def c1257 : Certificate 15 105 := .bad {6,7,8}
private def c1258 : Certificate 15 105 := .split 7 c1240 c1256 c1257
private def c1259 : Certificate 15 105 := .bad {1,3,6}
private def c1260 : Certificate 15 105 := .split 6 c1239 c1258 c1259
private def c1261 : Certificate 15 105 := .bad {3,4,5}
private def c1262 : Certificate 15 105 := .split 4 c1238 c1260 c1261
private def c1263 : Certificate 15 105 := .bad {1,3,6}
private def c1264 : Certificate 15 105 := .bad {1,3,6}
private def c1265 : Certificate 15 105 := .bad {3,5,9}
private def c1266 : Certificate 15 105 := .bad {10,11,12}
private def c1267 : Certificate 15 105 := .bad {3,4,13}
private def c1268 : Certificate 15 105 := .bad {6,7,14}
private def c1269 : Certificate 15 105 := .leaf 74
private def c1270 : Certificate 15 105 := .bad {6,7,14}
private def c1271 : Certificate 15 105 := .split 14 c1268 c1269 c1270
private def c1272 : Certificate 15 105 := .bad {3,4,13}
private def c1273 : Certificate 15 105 := .split 13 c1267 c1271 c1272
private def c1274 : Certificate 15 105 := .bad {10,11,12}
private def c1275 : Certificate 15 105 := .split 10 c1266 c1273 c1274
private def c1276 : Certificate 15 105 := .bad {2,4,11}
private def c1277 : Certificate 15 105 := .bad {2,4,11}
private def c1278 : Certificate 15 105 := .split 11 c1275 c1276 c1277
private def c1279 : Certificate 15 105 := .bad {2,4,7}
private def c1280 : Certificate 15 105 := .bad {2,4,7}
private def c1281 : Certificate 15 105 := .split 7 c1278 c1279 c1280
private def c1282 : Certificate 15 105 := .bad {2,4,11}
private def c1283 : Certificate 15 105 := .bad {2,4,11}
private def c1284 : Certificate 15 105 := .bad {3,4,13}
private def c1285 : Certificate 15 105 := .bad {3,4,13}
private def c1286 : Certificate 15 105 := .bad {6,7,14}
private def c1287 : Certificate 15 105 := .bad {10,11,14}
private def c1288 : Certificate 15 105 := .leaf 101
private def c1289 : Certificate 15 105 := .bad {10,11,14}
private def c1290 : Certificate 15 105 := .split 10 c1287 c1288 c1289
private def c1291 : Certificate 15 105 := .bad {6,7,14}
private def c1292 : Certificate 15 105 := .split 14 c1286 c1290 c1291
private def c1293 : Certificate 15 105 := .bad {6,7,14}
private def c1294 : Certificate 15 105 := .bad {6,7,14}
private def c1295 : Certificate 15 105 := .leaf 104
private def c1296 : Certificate 15 105 := .bad {10,11,14}
private def c1297 : Certificate 15 105 := .bad {10,11,14}
private def c1298 : Certificate 15 105 := .split 10 c1295 c1296 c1297
private def c1299 : Certificate 15 105 := .split 14 c1293 c1294 c1298
private def c1300 : Certificate 15 105 := .bad {10,11,14}
private def c1301 : Certificate 15 105 := .bad {10,11,14}
private def c1302 : Certificate 15 105 := .leaf 95
private def c1303 : Certificate 15 105 := .split 10 c1300 c1301 c1302
private def c1304 : Certificate 15 105 := .bad {6,7,14}
private def c1305 : Certificate 15 105 := .bad {6,7,14}
private def c1306 : Certificate 15 105 := .split 14 c1303 c1304 c1305
private def c1307 : Certificate 15 105 := .split 7 c1292 c1299 c1306
private def c1308 : Certificate 15 105 := .split 13 c1284 c1285 c1307
private def c1309 : Certificate 15 105 := .split 11 c1282 c1283 c1308
private def c1310 : Certificate 15 105 := .bad {2,4,11}
private def c1311 : Certificate 15 105 := .bad {10,11,12}
private def c1312 : Certificate 15 105 := .bad {6,7,14}
private def c1313 : Certificate 15 105 := .leaf 41
private def c1314 : Certificate 15 105 := .bad {6,7,14}
private def c1315 : Certificate 15 105 := .split 14 c1312 c1313 c1314
private def c1316 : Certificate 15 105 := .bad {3,4,13}
private def c1317 : Certificate 15 105 := .bad {3,4,13}
private def c1318 : Certificate 15 105 := .split 13 c1315 c1316 c1317
private def c1319 : Certificate 15 105 := .bad {10,11,12}
private def c1320 : Certificate 15 105 := .split 10 c1311 c1318 c1319
private def c1321 : Certificate 15 105 := .bad {2,4,11}
private def c1322 : Certificate 15 105 := .split 11 c1310 c1320 c1321
private def c1323 : Certificate 15 105 := .bad {2,4,7}
private def c1324 : Certificate 15 105 := .bad {2,4,7}
private def c1325 : Certificate 15 105 := .split 7 c1322 c1323 c1324
private def c1326 : Certificate 15 105 := .split 4 c1281 c1309 c1325
private def c1327 : Certificate 15 105 := .bad {3,5,9}
private def c1328 : Certificate 15 105 := .split 9 c1265 c1326 c1327
private def c1329 : Certificate 15 105 := .split 6 c1263 c1264 c1328
private def c1330 : Certificate 15 105 := .split 3 c1237 c1262 c1329
private def c1331 : Certificate 15 105 := .split 12 c1211 c1212 c1330
private def c1332 : Certificate 15 105 := .bad {1,2,8}
private def c1333 : Certificate 15 105 := .split 8 c1210 c1331 c1332
private def c1334 : Certificate 15 105 := .bad {1,2,5}
private def c1335 : Certificate 15 105 := .split 5 c1209 c1333 c1334
private def c1336 : Certificate 15 105 := .leaf 51
private def c1337 : Certificate 15 105 := .bad {6,9,14}
private def c1338 : Certificate 15 105 := .bad {6,9,14}
private def c1339 : Certificate 15 105 := .split 14 c1336 c1337 c1338
private def c1340 : Certificate 15 105 := .bad {3,9,13}
private def c1341 : Certificate 15 105 := .bad {3,9,13}
private def c1342 : Certificate 15 105 := .split 13 c1339 c1340 c1341
private def c1343 : Certificate 15 105 := .bad {3,9,13}
private def c1344 : Certificate 15 105 := .bad {6,9,14}
private def c1345 : Certificate 15 105 := .leaf 66
private def c1346 : Certificate 15 105 := .bad {6,9,14}
private def c1347 : Certificate 15 105 := .split 14 c1344 c1345 c1346
private def c1348 : Certificate 15 105 := .bad {3,9,13}
private def c1349 : Certificate 15 105 := .split 13 c1343 c1347 c1348
private def c1350 : Certificate 15 105 := .bad {3,9,13}
private def c1351 : Certificate 15 105 := .bad {3,9,13}
private def c1352 : Certificate 15 105 := .bad {6,9,14}
private def c1353 : Certificate 15 105 := .bad {6,9,14}
private def c1354 : Certificate 15 105 := .leaf 27
private def c1355 : Certificate 15 105 := .split 14 c1352 c1353 c1354
private def c1356 : Certificate 15 105 := .split 13 c1350 c1351 c1355
private def c1357 : Certificate 15 105 := .split 9 c1342 c1349 c1356
private def c1358 : Certificate 15 105 := .bad {1,5,8}
private def c1359 : Certificate 15 105 := .bad {1,5,8}
private def c1360 : Certificate 15 105 := .split 8 c1357 c1358 c1359
private def c1361 : Certificate 15 105 := .bad {2,4,7}
private def c1362 : Certificate 15 105 := .bad {2,4,7}
private def c1363 : Certificate 15 105 := .split 7 c1360 c1361 c1362
private def c1364 : Certificate 15 105 := .bad {3,4,5}
private def c1365 : Certificate 15 105 := .bad {3,4,5}
private def c1366 : Certificate 15 105 := .split 5 c1363 c1364 c1365
private def c1367 : Certificate 15 105 := .bad {3,4,5}
private def c1368 : Certificate 15 105 := .bad {2,4,7}
private def c1369 : Certificate 15 105 := .bad {1,5,8}
private def c1370 : Certificate 15 105 := .bad {3,4,9}
private def c1371 : Certificate 15 105 := .bad {3,4,9}
private def c1372 : Certificate 15 105 := .bad {3,4,13}
private def c1373 : Certificate 15 105 := .bad {3,4,13}
private def c1374 : Certificate 15 105 := .bad {6,7,14}
private def c1375 : Certificate 15 105 := .bad {6,7,14}
private def c1376 : Certificate 15 105 := .leaf 42
private def c1377 : Certificate 15 105 := .split 14 c1374 c1375 c1376
private def c1378 : Certificate 15 105 := .split 13 c1372 c1373 c1377
private def c1379 : Certificate 15 105 := .split 9 c1370 c1371 c1378
private def c1380 : Certificate 15 105 := .bad {1,5,8}
private def c1381 : Certificate 15 105 := .split 8 c1369 c1379 c1380
private def c1382 : Certificate 15 105 := .bad {2,4,7}
private def c1383 : Certificate 15 105 := .split 7 c1368 c1381 c1382
private def c1384 : Certificate 15 105 := .bad {3,4,5}
private def c1385 : Certificate 15 105 := .split 5 c1367 c1383 c1384
private def c1386 : Certificate 15 105 := .bad {3,4,5}
private def c1387 : Certificate 15 105 := .bad {3,4,5}
private def c1388 : Certificate 15 105 := .bad {2,4,7}
private def c1389 : Certificate 15 105 := .bad {2,4,7}
private def c1390 : Certificate 15 105 := .bad {1,5,8}
private def c1391 : Certificate 15 105 := .bad {1,5,8}
private def c1392 : Certificate 15 105 := .bad {3,4,9}
private def c1393 : Certificate 15 105 := .bad {3,4,9}
private def c1394 : Certificate 15 105 := .bad {3,4,13}
private def c1395 : Certificate 15 105 := .bad {3,4,13}
private def c1396 : Certificate 15 105 := .bad {6,7,14}
private def c1397 : Certificate 15 105 := .bad {6,7,14}
private def c1398 : Certificate 15 105 := .leaf 3
private def c1399 : Certificate 15 105 := .split 14 c1396 c1397 c1398
private def c1400 : Certificate 15 105 := .split 13 c1394 c1395 c1399
private def c1401 : Certificate 15 105 := .split 9 c1392 c1393 c1400
private def c1402 : Certificate 15 105 := .split 8 c1390 c1391 c1401
private def c1403 : Certificate 15 105 := .split 7 c1388 c1389 c1402
private def c1404 : Certificate 15 105 := .split 5 c1386 c1387 c1403
private def c1405 : Certificate 15 105 := .split 4 c1366 c1385 c1404
private def c1406 : Certificate 15 105 := .bad {10,11,12}
private def c1407 : Certificate 15 105 := .bad {10,11,12}
private def c1408 : Certificate 15 105 := .split 11 c1405 c1406 c1407
private def c1409 : Certificate 15 105 := .bad {1,3,10}
private def c1410 : Certificate 15 105 := .bad {1,3,10}
private def c1411 : Certificate 15 105 := .split 10 c1408 c1409 c1410
private def c1412 : Certificate 15 105 := .bad {1,3,6}
private def c1413 : Certificate 15 105 := .bad {1,3,6}
private def c1414 : Certificate 15 105 := .split 6 c1411 c1412 c1413
private def c1415 : Certificate 15 105 := .bad {1,3,6}
private def c1416 : Certificate 15 105 := .bad {3,4,5}
private def c1417 : Certificate 15 105 := .bad {3,4,5}
private def c1418 : Certificate 15 105 := .bad {1,5,8}
private def c1419 : Certificate 15 105 := .bad {1,5,8}
private def c1420 : Certificate 15 105 := .bad {3,4,9}
private def c1421 : Certificate 15 105 := .bad {3,4,13}
private def c1422 : Certificate 15 105 := .bad {6,7,14}
private def c1423 : Certificate 15 105 := .leaf 61
private def c1424 : Certificate 15 105 := .bad {6,7,14}
private def c1425 : Certificate 15 105 := .split 14 c1422 c1423 c1424
private def c1426 : Certificate 15 105 := .bad {3,4,13}
private def c1427 : Certificate 15 105 := .split 13 c1421 c1425 c1426
private def c1428 : Certificate 15 105 := .bad {3,4,9}
private def c1429 : Certificate 15 105 := .split 9 c1420 c1427 c1428
private def c1430 : Certificate 15 105 := .split 8 c1418 c1419 c1429
private def c1431 : Certificate 15 105 := .bad {2,4,7}
private def c1432 : Certificate 15 105 := .bad {2,4,7}
private def c1433 : Certificate 15 105 := .split 7 c1430 c1431 c1432
private def c1434 : Certificate 15 105 := .split 5 c1416 c1417 c1433
private def c1435 : Certificate 15 105 := .bad {2,4,7}
private def c1436 : Certificate 15 105 := .leaf 50
private def c1437 : Certificate 15 105 := .bad {6,8,14}
private def c1438 : Certificate 15 105 := .bad {6,8,14}
private def c1439 : Certificate 15 105 := .split 14 c1436 c1437 c1438
private def c1440 : Certificate 15 105 := .bad {3,5,13}
private def c1441 : Certificate 15 105 := .bad {3,5,13}
private def c1442 : Certificate 15 105 := .split 13 c1439 c1440 c1441
private def c1443 : Certificate 15 105 := .bad {1,5,8}
private def c1444 : Certificate 15 105 := .bad {1,5,8}
private def c1445 : Certificate 15 105 := .split 8 c1442 c1443 c1444
private def c1446 : Certificate 15 105 := .bad {1,5,8}
private def c1447 : Certificate 15 105 := .bad {3,5,13}
private def c1448 : Certificate 15 105 := .bad {3,5,13}
private def c1449 : Certificate 15 105 := .bad {6,8,14}
private def c1450 : Certificate 15 105 := .bad {6,8,14}
private def c1451 : Certificate 15 105 := .leaf 43
private def c1452 : Certificate 15 105 := .split 14 c1449 c1450 c1451
private def c1453 : Certificate 15 105 := .split 13 c1447 c1448 c1452
private def c1454 : Certificate 15 105 := .bad {1,5,8}
private def c1455 : Certificate 15 105 := .split 8 c1446 c1453 c1454
private def c1456 : Certificate 15 105 := .bad {1,5,8}
private def c1457 : Certificate 15 105 := .bad {1,5,8}
private def c1458 : Certificate 15 105 := .bad {3,5,13}
private def c1459 : Certificate 15 105 := .bad {6,8,14}
private def c1460 : Certificate 15 105 := .leaf 22
private def c1461 : Certificate 15 105 := .bad {6,8,14}
private def c1462 : Certificate 15 105 := .split 14 c1459 c1460 c1461
private def c1463 : Certificate 15 105 := .bad {3,5,13}
private def c1464 : Certificate 15 105 := .split 13 c1458 c1462 c1463
private def c1465 : Certificate 15 105 := .split 8 c1456 c1457 c1464
private def c1466 : Certificate 15 105 := .split 5 c1445 c1455 c1465
private def c1467 : Certificate 15 105 := .bad {3,4,9}
private def c1468 : Certificate 15 105 := .bad {3,4,9}
private def c1469 : Certificate 15 105 := .split 9 c1466 c1467 c1468
private def c1470 : Certificate 15 105 := .bad {2,4,7}
private def c1471 : Certificate 15 105 := .split 7 c1435 c1469 c1470
private def c1472 : Certificate 15 105 := .bad {3,4,5}
private def c1473 : Certificate 15 105 := .bad {3,4,5}
private def c1474 : Certificate 15 105 := .bad {2,4,7}
private def c1475 : Certificate 15 105 := .bad {2,4,7}
private def c1476 : Certificate 15 105 := .bad {1,5,8}
private def c1477 : Certificate 15 105 := .bad {1,5,8}
private def c1478 : Certificate 15 105 := .bad {3,4,9}
private def c1479 : Certificate 15 105 := .bad {3,4,9}
private def c1480 : Certificate 15 105 := .bad {3,4,13}
private def c1481 : Certificate 15 105 := .bad {6,7,14}
private def c1482 : Certificate 15 105 := .leaf 10
private def c1483 : Certificate 15 105 := .bad {6,7,14}
private def c1484 : Certificate 15 105 := .split 14 c1481 c1482 c1483
private def c1485 : Certificate 15 105 := .bad {3,4,13}
private def c1486 : Certificate 15 105 := .split 13 c1480 c1484 c1485
private def c1487 : Certificate 15 105 := .split 9 c1478 c1479 c1486
private def c1488 : Certificate 15 105 := .split 8 c1476 c1477 c1487
private def c1489 : Certificate 15 105 := .split 7 c1474 c1475 c1488
private def c1490 : Certificate 15 105 := .split 5 c1472 c1473 c1489
private def c1491 : Certificate 15 105 := .split 4 c1434 c1471 c1490
private def c1492 : Certificate 15 105 := .bad {10,11,12}
private def c1493 : Certificate 15 105 := .bad {10,11,12}
private def c1494 : Certificate 15 105 := .split 11 c1491 c1492 c1493
private def c1495 : Certificate 15 105 := .bad {1,3,10}
private def c1496 : Certificate 15 105 := .bad {1,3,10}
private def c1497 : Certificate 15 105 := .split 10 c1494 c1495 c1496
private def c1498 : Certificate 15 105 := .bad {1,3,6}
private def c1499 : Certificate 15 105 := .split 6 c1415 c1497 c1498
private def c1500 : Certificate 15 105 := .bad {1,3,6}
private def c1501 : Certificate 15 105 := .bad {1,3,6}
private def c1502 : Certificate 15 105 := .bad {3,4,5}
private def c1503 : Certificate 15 105 := .bad {1,5,8}
private def c1504 : Certificate 15 105 := .bad {3,4,9}
private def c1505 : Certificate 15 105 := .bad {3,4,13}
private def c1506 : Certificate 15 105 := .bad {6,7,14}
private def c1507 : Certificate 15 105 := .leaf 65
private def c1508 : Certificate 15 105 := .bad {6,7,14}
private def c1509 : Certificate 15 105 := .split 14 c1506 c1507 c1508
private def c1510 : Certificate 15 105 := .bad {3,4,13}
private def c1511 : Certificate 15 105 := .split 13 c1505 c1509 c1510
private def c1512 : Certificate 15 105 := .bad {10,11,12}
private def c1513 : Certificate 15 105 := .bad {10,11,12}
private def c1514 : Certificate 15 105 := .split 10 c1511 c1512 c1513
private def c1515 : Certificate 15 105 := .bad {2,4,11}
private def c1516 : Certificate 15 105 := .bad {2,4,11}
private def c1517 : Certificate 15 105 := .split 11 c1514 c1515 c1516
private def c1518 : Certificate 15 105 := .bad {3,4,9}
private def c1519 : Certificate 15 105 := .split 9 c1504 c1517 c1518
private def c1520 : Certificate 15 105 := .bad {1,5,8}
private def c1521 : Certificate 15 105 := .split 8 c1503 c1519 c1520
private def c1522 : Certificate 15 105 := .bad {2,4,7}
private def c1523 : Certificate 15 105 := .bad {2,4,7}
private def c1524 : Certificate 15 105 := .split 7 c1521 c1522 c1523
private def c1525 : Certificate 15 105 := .bad {3,4,5}
private def c1526 : Certificate 15 105 := .split 5 c1502 c1524 c1525
private def c1527 : Certificate 15 105 := .bad {3,4,5}
private def c1528 : Certificate 15 105 := .bad {2,4,7}
private def c1529 : Certificate 15 105 := .bad {1,5,8}
private def c1530 : Certificate 15 105 := .bad {3,4,9}
private def c1531 : Certificate 15 105 := .bad {3,4,13}
private def c1532 : Certificate 15 105 := .bad {3,4,13}
private def c1533 : Certificate 15 105 := .bad {6,7,14}
private def c1534 : Certificate 15 105 := .bad {6,7,14}
private def c1535 : Certificate 15 105 := .leaf 44
private def c1536 : Certificate 15 105 := .split 14 c1533 c1534 c1535
private def c1537 : Certificate 15 105 := .split 13 c1531 c1532 c1536
private def c1538 : Certificate 15 105 := .bad {10,11,12}
private def c1539 : Certificate 15 105 := .bad {10,11,12}
private def c1540 : Certificate 15 105 := .split 10 c1537 c1538 c1539
private def c1541 : Certificate 15 105 := .bad {2,4,11}
private def c1542 : Certificate 15 105 := .bad {2,4,11}
private def c1543 : Certificate 15 105 := .split 11 c1540 c1541 c1542
private def c1544 : Certificate 15 105 := .bad {3,4,9}
private def c1545 : Certificate 15 105 := .split 9 c1530 c1543 c1544
private def c1546 : Certificate 15 105 := .bad {1,5,8}
private def c1547 : Certificate 15 105 := .split 8 c1529 c1545 c1546
private def c1548 : Certificate 15 105 := .bad {2,4,7}
private def c1549 : Certificate 15 105 := .split 7 c1528 c1547 c1548
private def c1550 : Certificate 15 105 := .bad {3,4,5}
private def c1551 : Certificate 15 105 := .split 5 c1527 c1549 c1550
private def c1552 : Certificate 15 105 := .bad {2,4,7}
private def c1553 : Certificate 15 105 := .bad {2,4,7}
private def c1554 : Certificate 15 105 := .leaf 46
private def c1555 : Certificate 15 105 := .bad {10,11,12}
private def c1556 : Certificate 15 105 := .bad {10,11,12}
private def c1557 : Certificate 15 105 := .split 11 c1554 c1555 c1556
private def c1558 : Certificate 15 105 := .bad {10,11,12}
private def c1559 : Certificate 15 105 := .leaf 47
private def c1560 : Certificate 15 105 := .bad {10,11,12}
private def c1561 : Certificate 15 105 := .split 11 c1558 c1559 c1560
private def c1562 : Certificate 15 105 := .bad {10,11,12}
private def c1563 : Certificate 15 105 := .bad {10,11,12}
private def c1564 : Certificate 15 105 := .leaf 45
private def c1565 : Certificate 15 105 := .split 11 c1562 c1563 c1564
private def c1566 : Certificate 15 105 := .split 10 c1557 c1561 c1565
private def c1567 : Certificate 15 105 := .bad {3,5,9}
private def c1568 : Certificate 15 105 := .bad {3,5,9}
private def c1569 : Certificate 15 105 := .split 9 c1566 c1567 c1568
private def c1570 : Certificate 15 105 := .bad {1,5,8}
private def c1571 : Certificate 15 105 := .bad {1,5,8}
private def c1572 : Certificate 15 105 := .split 8 c1569 c1570 c1571
private def c1573 : Certificate 15 105 := .bad {1,5,8}
private def c1574 : Certificate 15 105 := .bad {3,5,9}
private def c1575 : Certificate 15 105 := .leaf 25
private def c1576 : Certificate 15 105 := .bad {10,11,12}
private def c1577 : Certificate 15 105 := .bad {10,11,12}
private def c1578 : Certificate 15 105 := .split 11 c1575 c1576 c1577
private def c1579 : Certificate 15 105 := .bad {10,11,12}
private def c1580 : Certificate 15 105 := .leaf 26
private def c1581 : Certificate 15 105 := .bad {10,11,12}
private def c1582 : Certificate 15 105 := .split 11 c1579 c1580 c1581
private def c1583 : Certificate 15 105 := .bad {10,11,12}
private def c1584 : Certificate 15 105 := .bad {10,11,12}
private def c1585 : Certificate 15 105 := .leaf 24
private def c1586 : Certificate 15 105 := .split 11 c1583 c1584 c1585
private def c1587 : Certificate 15 105 := .split 10 c1578 c1582 c1586
private def c1588 : Certificate 15 105 := .bad {3,5,9}
private def c1589 : Certificate 15 105 := .split 9 c1574 c1587 c1588
private def c1590 : Certificate 15 105 := .bad {1,5,8}
private def c1591 : Certificate 15 105 := .split 8 c1573 c1589 c1590
private def c1592 : Certificate 15 105 := .bad {1,5,8}
private def c1593 : Certificate 15 105 := .bad {1,5,8}
private def c1594 : Certificate 15 105 := .bad {3,5,9}
private def c1595 : Certificate 15 105 := .bad {3,5,9}
private def c1596 : Certificate 15 105 := .leaf 7
private def c1597 : Certificate 15 105 := .bad {10,11,12}
private def c1598 : Certificate 15 105 := .bad {10,11,12}
private def c1599 : Certificate 15 105 := .split 11 c1596 c1597 c1598
private def c1600 : Certificate 15 105 := .bad {10,11,12}
private def c1601 : Certificate 15 105 := .leaf 8
private def c1602 : Certificate 15 105 := .bad {10,11,12}
private def c1603 : Certificate 15 105 := .split 11 c1600 c1601 c1602
private def c1604 : Certificate 15 105 := .bad {10,11,12}
private def c1605 : Certificate 15 105 := .bad {10,11,12}
private def c1606 : Certificate 15 105 := .leaf 6
private def c1607 : Certificate 15 105 := .split 11 c1604 c1605 c1606
private def c1608 : Certificate 15 105 := .split 10 c1599 c1603 c1607
private def c1609 : Certificate 15 105 := .split 9 c1594 c1595 c1608
private def c1610 : Certificate 15 105 := .split 8 c1592 c1593 c1609
private def c1611 : Certificate 15 105 := .split 5 c1572 c1591 c1610
private def c1612 : Certificate 15 105 := .bad {6,7,14}
private def c1613 : Certificate 15 105 := .bad {6,7,14}
private def c1614 : Certificate 15 105 := .split 14 c1611 c1612 c1613
private def c1615 : Certificate 15 105 := .bad {3,4,13}
private def c1616 : Certificate 15 105 := .bad {3,4,13}
private def c1617 : Certificate 15 105 := .split 13 c1614 c1615 c1616
private def c1618 : Certificate 15 105 := .split 7 c1552 c1553 c1617
private def c1619 : Certificate 15 105 := .split 4 c1526 c1551 c1618
private def c1620 : Certificate 15 105 := .split 6 c1500 c1501 c1619
private def c1621 : Certificate 15 105 := .split 3 c1414 c1499 c1620
private def c1622 : Certificate 15 105 := .bad {1,2,12}
private def c1623 : Certificate 15 105 := .bad {1,2,12}
private def c1624 : Certificate 15 105 := .split 12 c1621 c1622 c1623
private def c1625 : Certificate 15 105 := .split 2 c1208 c1335 c1624
private def c1626 : Certificate 15 105 := .split 1 c537 c1081 c1625

def SixHole0Certificate : Certificate 15 105 := c1626

private def p1626 : Fin 15 → Option (Fin 3) := fun _ => none
private def p537 : Fin 15 → Option (Fin 3) := Function.update p1626 1 (some 0)
private def p318 : Fin 15 → Option (Fin 3) := Function.update p537 2 (some 0)
private def p315 : Fin 15 → Option (Fin 3) := Function.update p318 5 (some 0)
private def p228 : Fin 15 → Option (Fin 3) := Function.update p315 3 (some 0)
private def p225 : Fin 15 → Option (Fin 3) := Function.update p228 4 (some 0)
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

private def p226 : Fin 15 → Option (Fin 3) := Function.update p228 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked226 : checkCertificateUsing sixRows domain allow p226 c226 = true := by
  decide +kernel

private def p227 : Fin 15 → Option (Fin 3) := Function.update p228 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked227 : checkCertificateUsing sixRows domain allow p227 c227 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked228 : checkCertificateUsing sixRows domain allow p228 c228 = true := by
  change (checkCertificateUsing sixRows domain allow p225 c225 && checkCertificateUsing sixRows domain allow p226 c226 && checkCertificateUsing sixRows domain allow p227 c227) = true
  simp only [checked225, checked226, checked227] <;> rfl

private def p271 : Fin 15 → Option (Fin 3) := Function.update p315 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked271 : checkCertificateUsing sixRows domain allow p271 c271 = true := by
  decide +kernel

private def p314 : Fin 15 → Option (Fin 3) := Function.update p315 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked314 : checkCertificateUsing sixRows domain allow p314 c314 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked315 : checkCertificateUsing sixRows domain allow p315 c315 = true := by
  change (checkCertificateUsing sixRows domain allow p228 c228 && checkCertificateUsing sixRows domain allow p271 c271 && checkCertificateUsing sixRows domain allow p314 c314) = true
  simp only [checked228, checked271, checked314] <;> rfl

private def p316 : Fin 15 → Option (Fin 3) := Function.update p318 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked316 : checkCertificateUsing sixRows domain allow p316 c316 = true := by
  decide +kernel

private def p317 : Fin 15 → Option (Fin 3) := Function.update p318 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked317 : checkCertificateUsing sixRows domain allow p317 c317 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked318 : checkCertificateUsing sixRows domain allow p318 c318 = true := by
  change (checkCertificateUsing sixRows domain allow p315 c315 && checkCertificateUsing sixRows domain allow p316 c316 && checkCertificateUsing sixRows domain allow p317 c317) = true
  simp only [checked315, checked316, checked317] <;> rfl

private def p427 : Fin 15 → Option (Fin 3) := Function.update p537 2 (some 1)
private def p319 : Fin 15 → Option (Fin 3) := Function.update p427 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked319 : checkCertificateUsing sixRows domain allow p319 c319 = true := by
  decide +kernel

private def p425 : Fin 15 → Option (Fin 3) := Function.update p427 5 (some 1)
private def p320 : Fin 15 → Option (Fin 3) := Function.update p425 8 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked320 : checkCertificateUsing sixRows domain allow p320 c320 = true := by
  decide +kernel

private def p321 : Fin 15 → Option (Fin 3) := Function.update p425 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked321 : checkCertificateUsing sixRows domain allow p321 c321 = true := by
  decide +kernel

private def p424 : Fin 15 → Option (Fin 3) := Function.update p425 8 (some 2)
private def p322 : Fin 15 → Option (Fin 3) := Function.update p424 12 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked322 : checkCertificateUsing sixRows domain allow p322 c322 = true := by
  decide +kernel

private def p323 : Fin 15 → Option (Fin 3) := Function.update p424 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked323 : checkCertificateUsing sixRows domain allow p323 c323 = true := by
  decide +kernel

private def p423 : Fin 15 → Option (Fin 3) := Function.update p424 12 (some 2)
private def p360 : Fin 15 → Option (Fin 3) := Function.update p423 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked360 : checkCertificateUsing sixRows domain allow p360 c360 = true := by
  decide +kernel

private def p385 : Fin 15 → Option (Fin 3) := Function.update p423 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked385 : checkCertificateUsing sixRows domain allow p385 c385 = true := by
  decide +kernel

private def p422 : Fin 15 → Option (Fin 3) := Function.update p423 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked422 : checkCertificateUsing sixRows domain allow p422 c422 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked423 : checkCertificateUsing sixRows domain allow p423 c423 = true := by
  change (checkCertificateUsing sixRows domain allow p360 c360 && checkCertificateUsing sixRows domain allow p385 c385 && checkCertificateUsing sixRows domain allow p422 c422) = true
  simp only [checked360, checked385, checked422] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked424 : checkCertificateUsing sixRows domain allow p424 c424 = true := by
  change (checkCertificateUsing sixRows domain allow p322 c322 && checkCertificateUsing sixRows domain allow p323 c323 && checkCertificateUsing sixRows domain allow p423 c423) = true
  simp only [checked322, checked323, checked423] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked425 : checkCertificateUsing sixRows domain allow p425 c425 = true := by
  change (checkCertificateUsing sixRows domain allow p320 c320 && checkCertificateUsing sixRows domain allow p321 c321 && checkCertificateUsing sixRows domain allow p424 c424) = true
  simp only [checked320, checked321, checked424] <;> rfl

private def p426 : Fin 15 → Option (Fin 3) := Function.update p427 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked426 : checkCertificateUsing sixRows domain allow p426 c426 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked427 : checkCertificateUsing sixRows domain allow p427 c427 = true := by
  change (checkCertificateUsing sixRows domain allow p319 c319 && checkCertificateUsing sixRows domain allow p425 c425 && checkCertificateUsing sixRows domain allow p426 c426) = true
  simp only [checked319, checked425, checked426] <;> rfl

private def p536 : Fin 15 → Option (Fin 3) := Function.update p537 2 (some 2)
private def p428 : Fin 15 → Option (Fin 3) := Function.update p536 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked428 : checkCertificateUsing sixRows domain allow p428 c428 = true := by
  decide +kernel

private def p429 : Fin 15 → Option (Fin 3) := Function.update p536 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked429 : checkCertificateUsing sixRows domain allow p429 c429 = true := by
  decide +kernel

private def p535 : Fin 15 → Option (Fin 3) := Function.update p536 5 (some 2)
private def p430 : Fin 15 → Option (Fin 3) := Function.update p535 8 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked430 : checkCertificateUsing sixRows domain allow p430 c430 = true := by
  decide +kernel

private def p431 : Fin 15 → Option (Fin 3) := Function.update p535 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked431 : checkCertificateUsing sixRows domain allow p431 c431 = true := by
  decide +kernel

private def p534 : Fin 15 → Option (Fin 3) := Function.update p535 8 (some 2)
private def p432 : Fin 15 → Option (Fin 3) := Function.update p534 12 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked432 : checkCertificateUsing sixRows domain allow p432 c432 = true := by
  decide +kernel

private def p433 : Fin 15 → Option (Fin 3) := Function.update p534 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked433 : checkCertificateUsing sixRows domain allow p433 c433 = true := by
  decide +kernel

private def p533 : Fin 15 → Option (Fin 3) := Function.update p534 12 (some 2)
private def p470 : Fin 15 → Option (Fin 3) := Function.update p533 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked470 : checkCertificateUsing sixRows domain allow p470 c470 = true := by
  decide +kernel

private def p507 : Fin 15 → Option (Fin 3) := Function.update p533 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked507 : checkCertificateUsing sixRows domain allow p507 c507 = true := by
  decide +kernel

private def p532 : Fin 15 → Option (Fin 3) := Function.update p533 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked532 : checkCertificateUsing sixRows domain allow p532 c532 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked533 : checkCertificateUsing sixRows domain allow p533 c533 = true := by
  change (checkCertificateUsing sixRows domain allow p470 c470 && checkCertificateUsing sixRows domain allow p507 c507 && checkCertificateUsing sixRows domain allow p532 c532) = true
  simp only [checked470, checked507, checked532] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked534 : checkCertificateUsing sixRows domain allow p534 c534 = true := by
  change (checkCertificateUsing sixRows domain allow p432 c432 && checkCertificateUsing sixRows domain allow p433 c433 && checkCertificateUsing sixRows domain allow p533 c533) = true
  simp only [checked432, checked433, checked533] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked535 : checkCertificateUsing sixRows domain allow p535 c535 = true := by
  change (checkCertificateUsing sixRows domain allow p430 c430 && checkCertificateUsing sixRows domain allow p431 c431 && checkCertificateUsing sixRows domain allow p534 c534) = true
  simp only [checked430, checked431, checked534] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked536 : checkCertificateUsing sixRows domain allow p536 c536 = true := by
  change (checkCertificateUsing sixRows domain allow p428 c428 && checkCertificateUsing sixRows domain allow p429 c429 && checkCertificateUsing sixRows domain allow p535 c535) = true
  simp only [checked428, checked429, checked535] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked537 : checkCertificateUsing sixRows domain allow p537 c537 = true := by
  change (checkCertificateUsing sixRows domain allow p318 c318 && checkCertificateUsing sixRows domain allow p427 c427 && checkCertificateUsing sixRows domain allow p536 c536) = true
  simp only [checked318, checked427, checked536] <;> rfl

private def p1081 : Fin 15 → Option (Fin 3) := Function.update p1626 1 (some 1)
private def p664 : Fin 15 → Option (Fin 3) := Function.update p1081 2 (some 0)
private def p538 : Fin 15 → Option (Fin 3) := Function.update p664 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked538 : checkCertificateUsing sixRows domain allow p538 c538 = true := by
  decide +kernel

private def p539 : Fin 15 → Option (Fin 3) := Function.update p664 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked539 : checkCertificateUsing sixRows domain allow p539 c539 = true := by
  decide +kernel

private def p663 : Fin 15 → Option (Fin 3) := Function.update p664 5 (some 2)
private def p540 : Fin 15 → Option (Fin 3) := Function.update p663 8 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked540 : checkCertificateUsing sixRows domain allow p540 c540 = true := by
  decide +kernel

private def p661 : Fin 15 → Option (Fin 3) := Function.update p663 8 (some 1)
private def p541 : Fin 15 → Option (Fin 3) := Function.update p661 12 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked541 : checkCertificateUsing sixRows domain allow p541 c541 = true := by
  decide +kernel

private def p659 : Fin 15 → Option (Fin 3) := Function.update p661 12 (some 1)
private def p566 : Fin 15 → Option (Fin 3) := Function.update p659 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked566 : checkCertificateUsing sixRows domain allow p566 c566 = true := by
  decide +kernel

private def p633 : Fin 15 → Option (Fin 3) := Function.update p659 3 (some 1)
private def p567 : Fin 15 → Option (Fin 3) := Function.update p633 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked567 : checkCertificateUsing sixRows domain allow p567 c567 = true := by
  decide +kernel

private def p568 : Fin 15 → Option (Fin 3) := Function.update p633 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked568 : checkCertificateUsing sixRows domain allow p568 c568 = true := by
  decide +kernel

private def p632 : Fin 15 → Option (Fin 3) := Function.update p633 10 (some 2)
private def p569 : Fin 15 → Option (Fin 3) := Function.update p632 13 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked569 : checkCertificateUsing sixRows domain allow p569 c569 = true := by
  decide +kernel

private def p630 : Fin 15 → Option (Fin 3) := Function.update p632 13 (some 1)
private def p597 : Fin 15 → Option (Fin 3) := Function.update p630 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked597 : checkCertificateUsing sixRows domain allow p597 c597 = true := by
  decide +kernel

private def p613 : Fin 15 → Option (Fin 3) := Function.update p630 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked613 : checkCertificateUsing sixRows domain allow p613 c613 = true := by
  decide +kernel

private def p629 : Fin 15 → Option (Fin 3) := Function.update p630 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked629 : checkCertificateUsing sixRows domain allow p629 c629 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked630 : checkCertificateUsing sixRows domain allow p630 c630 = true := by
  change (checkCertificateUsing sixRows domain allow p597 c597 && checkCertificateUsing sixRows domain allow p613 c613 && checkCertificateUsing sixRows domain allow p629 c629) = true
  simp only [checked597, checked613, checked629] <;> rfl

private def p631 : Fin 15 → Option (Fin 3) := Function.update p632 13 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked631 : checkCertificateUsing sixRows domain allow p631 c631 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked632 : checkCertificateUsing sixRows domain allow p632 c632 = true := by
  change (checkCertificateUsing sixRows domain allow p569 c569 && checkCertificateUsing sixRows domain allow p630 c630 && checkCertificateUsing sixRows domain allow p631 c631) = true
  simp only [checked569, checked630, checked631] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked633 : checkCertificateUsing sixRows domain allow p633 c633 = true := by
  change (checkCertificateUsing sixRows domain allow p567 c567 && checkCertificateUsing sixRows domain allow p568 c568 && checkCertificateUsing sixRows domain allow p632 c632) = true
  simp only [checked567, checked568, checked632] <;> rfl

private def p658 : Fin 15 → Option (Fin 3) := Function.update p659 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked658 : checkCertificateUsing sixRows domain allow p658 c658 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked659 : checkCertificateUsing sixRows domain allow p659 c659 = true := by
  change (checkCertificateUsing sixRows domain allow p566 c566 && checkCertificateUsing sixRows domain allow p633 c633 && checkCertificateUsing sixRows domain allow p658 c658) = true
  simp only [checked566, checked633, checked658] <;> rfl

private def p660 : Fin 15 → Option (Fin 3) := Function.update p661 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked660 : checkCertificateUsing sixRows domain allow p660 c660 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked661 : checkCertificateUsing sixRows domain allow p661 c661 = true := by
  change (checkCertificateUsing sixRows domain allow p541 c541 && checkCertificateUsing sixRows domain allow p659 c659 && checkCertificateUsing sixRows domain allow p660 c660) = true
  simp only [checked541, checked659, checked660] <;> rfl

private def p662 : Fin 15 → Option (Fin 3) := Function.update p663 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked662 : checkCertificateUsing sixRows domain allow p662 c662 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked663 : checkCertificateUsing sixRows domain allow p663 c663 = true := by
  change (checkCertificateUsing sixRows domain allow p540 c540 && checkCertificateUsing sixRows domain allow p661 c661 && checkCertificateUsing sixRows domain allow p662 c662) = true
  simp only [checked540, checked661, checked662] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked664 : checkCertificateUsing sixRows domain allow p664 c664 = true := by
  change (checkCertificateUsing sixRows domain allow p538 c538 && checkCertificateUsing sixRows domain allow p539 c539 && checkCertificateUsing sixRows domain allow p663 c663) = true
  simp only [checked538, checked539, checked663] <;> rfl

private def p953 : Fin 15 → Option (Fin 3) := Function.update p1081 2 (some 1)
private def p950 : Fin 15 → Option (Fin 3) := Function.update p953 8 (some 0)
private def p743 : Fin 15 → Option (Fin 3) := Function.update p950 3 (some 0)
private def p740 : Fin 15 → Option (Fin 3) := Function.update p743 6 (some 0)
private def p737 : Fin 15 → Option (Fin 3) := Function.update p740 7 (some 0)
private def p734 : Fin 15 → Option (Fin 3) := Function.update p737 10 (some 0)
private def p695 : Fin 15 → Option (Fin 3) := Function.update p734 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked695 : checkCertificateUsing sixRows domain allow p695 c695 = true := by
  decide +kernel

private def p714 : Fin 15 → Option (Fin 3) := Function.update p734 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked714 : checkCertificateUsing sixRows domain allow p714 c714 = true := by
  decide +kernel

private def p733 : Fin 15 → Option (Fin 3) := Function.update p734 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked733 : checkCertificateUsing sixRows domain allow p733 c733 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked734 : checkCertificateUsing sixRows domain allow p734 c734 = true := by
  change (checkCertificateUsing sixRows domain allow p695 c695 && checkCertificateUsing sixRows domain allow p714 c714 && checkCertificateUsing sixRows domain allow p733 c733) = true
  simp only [checked695, checked714, checked733] <;> rfl

private def p735 : Fin 15 → Option (Fin 3) := Function.update p737 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked735 : checkCertificateUsing sixRows domain allow p735 c735 = true := by
  decide +kernel

private def p736 : Fin 15 → Option (Fin 3) := Function.update p737 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked736 : checkCertificateUsing sixRows domain allow p736 c736 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked737 : checkCertificateUsing sixRows domain allow p737 c737 = true := by
  change (checkCertificateUsing sixRows domain allow p734 c734 && checkCertificateUsing sixRows domain allow p735 c735 && checkCertificateUsing sixRows domain allow p736 c736) = true
  simp only [checked734, checked735, checked736] <;> rfl

private def p738 : Fin 15 → Option (Fin 3) := Function.update p740 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked738 : checkCertificateUsing sixRows domain allow p738 c738 = true := by
  decide +kernel

private def p739 : Fin 15 → Option (Fin 3) := Function.update p740 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked739 : checkCertificateUsing sixRows domain allow p739 c739 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked740 : checkCertificateUsing sixRows domain allow p740 c740 = true := by
  change (checkCertificateUsing sixRows domain allow p737 c737 && checkCertificateUsing sixRows domain allow p738 c738 && checkCertificateUsing sixRows domain allow p739 c739) = true
  simp only [checked737, checked738, checked739] <;> rfl

private def p741 : Fin 15 → Option (Fin 3) := Function.update p743 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked741 : checkCertificateUsing sixRows domain allow p741 c741 = true := by
  decide +kernel

private def p742 : Fin 15 → Option (Fin 3) := Function.update p743 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked742 : checkCertificateUsing sixRows domain allow p742 c742 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked743 : checkCertificateUsing sixRows domain allow p743 c743 = true := by
  change (checkCertificateUsing sixRows domain allow p740 c740 && checkCertificateUsing sixRows domain allow p741 c741 && checkCertificateUsing sixRows domain allow p742 c742) = true
  simp only [checked740, checked741, checked742] <;> rfl

private def p864 : Fin 15 → Option (Fin 3) := Function.update p950 3 (some 1)
private def p744 : Fin 15 → Option (Fin 3) := Function.update p864 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked744 : checkCertificateUsing sixRows domain allow p744 c744 = true := by
  decide +kernel

private def p745 : Fin 15 → Option (Fin 3) := Function.update p864 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked745 : checkCertificateUsing sixRows domain allow p745 c745 = true := by
  decide +kernel

private def p863 : Fin 15 → Option (Fin 3) := Function.update p864 10 (some 2)
private def p770 : Fin 15 → Option (Fin 3) := Function.update p863 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked770 : checkCertificateUsing sixRows domain allow p770 c770 = true := by
  decide +kernel

private def p837 : Fin 15 → Option (Fin 3) := Function.update p863 4 (some 1)
private def p834 : Fin 15 → Option (Fin 3) := Function.update p837 9 (some 0)
private def p771 : Fin 15 → Option (Fin 3) := Function.update p834 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked771 : checkCertificateUsing sixRows domain allow p771 c771 = true := by
  decide +kernel

private def p772 : Fin 15 → Option (Fin 3) := Function.update p834 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked772 : checkCertificateUsing sixRows domain allow p772 c772 = true := by
  decide +kernel

private def p833 : Fin 15 → Option (Fin 3) := Function.update p834 11 (some 2)
private def p830 : Fin 15 → Option (Fin 3) := Function.update p833 14 (some 0)
private def p791 : Fin 15 → Option (Fin 3) := Function.update p830 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked791 : checkCertificateUsing sixRows domain allow p791 c791 = true := by
  decide +kernel

private def p810 : Fin 15 → Option (Fin 3) := Function.update p830 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked810 : checkCertificateUsing sixRows domain allow p810 c810 = true := by
  decide +kernel

private def p829 : Fin 15 → Option (Fin 3) := Function.update p830 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked829 : checkCertificateUsing sixRows domain allow p829 c829 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked830 : checkCertificateUsing sixRows domain allow p830 c830 = true := by
  change (checkCertificateUsing sixRows domain allow p791 c791 && checkCertificateUsing sixRows domain allow p810 c810 && checkCertificateUsing sixRows domain allow p829 c829) = true
  simp only [checked791, checked810, checked829] <;> rfl

private def p831 : Fin 15 → Option (Fin 3) := Function.update p833 14 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked831 : checkCertificateUsing sixRows domain allow p831 c831 = true := by
  decide +kernel

private def p832 : Fin 15 → Option (Fin 3) := Function.update p833 14 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked832 : checkCertificateUsing sixRows domain allow p832 c832 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked833 : checkCertificateUsing sixRows domain allow p833 c833 = true := by
  change (checkCertificateUsing sixRows domain allow p830 c830 && checkCertificateUsing sixRows domain allow p831 c831 && checkCertificateUsing sixRows domain allow p832 c832) = true
  simp only [checked830, checked831, checked832] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked834 : checkCertificateUsing sixRows domain allow p834 c834 = true := by
  change (checkCertificateUsing sixRows domain allow p771 c771 && checkCertificateUsing sixRows domain allow p772 c772 && checkCertificateUsing sixRows domain allow p833 c833) = true
  simp only [checked771, checked772, checked833] <;> rfl

private def p835 : Fin 15 → Option (Fin 3) := Function.update p837 9 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked835 : checkCertificateUsing sixRows domain allow p835 c835 = true := by
  decide +kernel

private def p836 : Fin 15 → Option (Fin 3) := Function.update p837 9 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked836 : checkCertificateUsing sixRows domain allow p836 c836 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked837 : checkCertificateUsing sixRows domain allow p837 c837 = true := by
  change (checkCertificateUsing sixRows domain allow p834 c834 && checkCertificateUsing sixRows domain allow p835 c835 && checkCertificateUsing sixRows domain allow p836 c836) = true
  simp only [checked834, checked835, checked836] <;> rfl

private def p862 : Fin 15 → Option (Fin 3) := Function.update p863 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked862 : checkCertificateUsing sixRows domain allow p862 c862 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked863 : checkCertificateUsing sixRows domain allow p863 c863 = true := by
  change (checkCertificateUsing sixRows domain allow p770 c770 && checkCertificateUsing sixRows domain allow p837 c837 && checkCertificateUsing sixRows domain allow p862 c862) = true
  simp only [checked770, checked837, checked862] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked864 : checkCertificateUsing sixRows domain allow p864 c864 = true := by
  change (checkCertificateUsing sixRows domain allow p744 c744 && checkCertificateUsing sixRows domain allow p745 c745 && checkCertificateUsing sixRows domain allow p863 c863) = true
  simp only [checked744, checked745, checked863] <;> rfl

private def p949 : Fin 15 → Option (Fin 3) := Function.update p950 3 (some 2)
private def p946 : Fin 15 → Option (Fin 3) := Function.update p949 6 (some 0)
private def p943 : Fin 15 → Option (Fin 3) := Function.update p946 7 (some 0)
private def p865 : Fin 15 → Option (Fin 3) := Function.update p943 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked865 : checkCertificateUsing sixRows domain allow p865 c865 = true := by
  decide +kernel

private def p941 : Fin 15 → Option (Fin 3) := Function.update p943 10 (some 1)
private def p884 : Fin 15 → Option (Fin 3) := Function.update p941 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked884 : checkCertificateUsing sixRows domain allow p884 c884 = true := by
  decide +kernel

private def p903 : Fin 15 → Option (Fin 3) := Function.update p941 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked903 : checkCertificateUsing sixRows domain allow p903 c903 = true := by
  decide +kernel

private def p940 : Fin 15 → Option (Fin 3) := Function.update p941 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked940 : checkCertificateUsing sixRows domain allow p940 c940 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked941 : checkCertificateUsing sixRows domain allow p941 c941 = true := by
  change (checkCertificateUsing sixRows domain allow p884 c884 && checkCertificateUsing sixRows domain allow p903 c903 && checkCertificateUsing sixRows domain allow p940 c940) = true
  simp only [checked884, checked903, checked940] <;> rfl

private def p942 : Fin 15 → Option (Fin 3) := Function.update p943 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked942 : checkCertificateUsing sixRows domain allow p942 c942 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked943 : checkCertificateUsing sixRows domain allow p943 c943 = true := by
  change (checkCertificateUsing sixRows domain allow p865 c865 && checkCertificateUsing sixRows domain allow p941 c941 && checkCertificateUsing sixRows domain allow p942 c942) = true
  simp only [checked865, checked941, checked942] <;> rfl

private def p944 : Fin 15 → Option (Fin 3) := Function.update p946 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked944 : checkCertificateUsing sixRows domain allow p944 c944 = true := by
  decide +kernel

private def p945 : Fin 15 → Option (Fin 3) := Function.update p946 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked945 : checkCertificateUsing sixRows domain allow p945 c945 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked946 : checkCertificateUsing sixRows domain allow p946 c946 = true := by
  change (checkCertificateUsing sixRows domain allow p943 c943 && checkCertificateUsing sixRows domain allow p944 c944 && checkCertificateUsing sixRows domain allow p945 c945) = true
  simp only [checked943, checked944, checked945] <;> rfl

private def p947 : Fin 15 → Option (Fin 3) := Function.update p949 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked947 : checkCertificateUsing sixRows domain allow p947 c947 = true := by
  decide +kernel

private def p948 : Fin 15 → Option (Fin 3) := Function.update p949 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked948 : checkCertificateUsing sixRows domain allow p948 c948 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked949 : checkCertificateUsing sixRows domain allow p949 c949 = true := by
  change (checkCertificateUsing sixRows domain allow p946 c946 && checkCertificateUsing sixRows domain allow p947 c947 && checkCertificateUsing sixRows domain allow p948 c948) = true
  simp only [checked946, checked947, checked948] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked950 : checkCertificateUsing sixRows domain allow p950 c950 = true := by
  change (checkCertificateUsing sixRows domain allow p743 c743 && checkCertificateUsing sixRows domain allow p864 c864 && checkCertificateUsing sixRows domain allow p949 c949) = true
  simp only [checked743, checked864, checked949] <;> rfl

private def p951 : Fin 15 → Option (Fin 3) := Function.update p953 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked951 : checkCertificateUsing sixRows domain allow p951 c951 = true := by
  decide +kernel

private def p952 : Fin 15 → Option (Fin 3) := Function.update p953 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked952 : checkCertificateUsing sixRows domain allow p952 c952 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked953 : checkCertificateUsing sixRows domain allow p953 c953 = true := by
  change (checkCertificateUsing sixRows domain allow p950 c950 && checkCertificateUsing sixRows domain allow p951 c951 && checkCertificateUsing sixRows domain allow p952 c952) = true
  simp only [checked950, checked951, checked952] <;> rfl

private def p1080 : Fin 15 → Option (Fin 3) := Function.update p1081 2 (some 2)
private def p954 : Fin 15 → Option (Fin 3) := Function.update p1080 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked954 : checkCertificateUsing sixRows domain allow p954 c954 = true := by
  decide +kernel

private def p955 : Fin 15 → Option (Fin 3) := Function.update p1080 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked955 : checkCertificateUsing sixRows domain allow p955 c955 = true := by
  decide +kernel

private def p1079 : Fin 15 → Option (Fin 3) := Function.update p1080 5 (some 2)
private def p956 : Fin 15 → Option (Fin 3) := Function.update p1079 8 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked956 : checkCertificateUsing sixRows domain allow p956 c956 = true := by
  decide +kernel

private def p957 : Fin 15 → Option (Fin 3) := Function.update p1079 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked957 : checkCertificateUsing sixRows domain allow p957 c957 = true := by
  decide +kernel

private def p1078 : Fin 15 → Option (Fin 3) := Function.update p1079 8 (some 2)
private def p958 : Fin 15 → Option (Fin 3) := Function.update p1078 12 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked958 : checkCertificateUsing sixRows domain allow p958 c958 = true := by
  decide +kernel

private def p1076 : Fin 15 → Option (Fin 3) := Function.update p1078 12 (some 1)
private def p983 : Fin 15 → Option (Fin 3) := Function.update p1076 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked983 : checkCertificateUsing sixRows domain allow p983 c983 = true := by
  decide +kernel

private def p1050 : Fin 15 → Option (Fin 3) := Function.update p1076 3 (some 1)
private def p984 : Fin 15 → Option (Fin 3) := Function.update p1050 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked984 : checkCertificateUsing sixRows domain allow p984 c984 = true := by
  decide +kernel

private def p985 : Fin 15 → Option (Fin 3) := Function.update p1050 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked985 : checkCertificateUsing sixRows domain allow p985 c985 = true := by
  decide +kernel

private def p1049 : Fin 15 → Option (Fin 3) := Function.update p1050 10 (some 2)
private def p986 : Fin 15 → Option (Fin 3) := Function.update p1049 13 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked986 : checkCertificateUsing sixRows domain allow p986 c986 = true := by
  decide +kernel

private def p1047 : Fin 15 → Option (Fin 3) := Function.update p1049 13 (some 1)
private def p1002 : Fin 15 → Option (Fin 3) := Function.update p1047 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1002 : checkCertificateUsing sixRows domain allow p1002 c1002 = true := by
  decide +kernel

private def p1018 : Fin 15 → Option (Fin 3) := Function.update p1047 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1018 : checkCertificateUsing sixRows domain allow p1018 c1018 = true := by
  decide +kernel

private def p1046 : Fin 15 → Option (Fin 3) := Function.update p1047 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1046 : checkCertificateUsing sixRows domain allow p1046 c1046 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1047 : checkCertificateUsing sixRows domain allow p1047 c1047 = true := by
  change (checkCertificateUsing sixRows domain allow p1002 c1002 && checkCertificateUsing sixRows domain allow p1018 c1018 && checkCertificateUsing sixRows domain allow p1046 c1046) = true
  simp only [checked1002, checked1018, checked1046] <;> rfl

private def p1048 : Fin 15 → Option (Fin 3) := Function.update p1049 13 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1048 : checkCertificateUsing sixRows domain allow p1048 c1048 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1049 : checkCertificateUsing sixRows domain allow p1049 c1049 = true := by
  change (checkCertificateUsing sixRows domain allow p986 c986 && checkCertificateUsing sixRows domain allow p1047 c1047 && checkCertificateUsing sixRows domain allow p1048 c1048) = true
  simp only [checked986, checked1047, checked1048] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1050 : checkCertificateUsing sixRows domain allow p1050 c1050 = true := by
  change (checkCertificateUsing sixRows domain allow p984 c984 && checkCertificateUsing sixRows domain allow p985 c985 && checkCertificateUsing sixRows domain allow p1049 c1049) = true
  simp only [checked984, checked985, checked1049] <;> rfl

private def p1075 : Fin 15 → Option (Fin 3) := Function.update p1076 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1075 : checkCertificateUsing sixRows domain allow p1075 c1075 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1076 : checkCertificateUsing sixRows domain allow p1076 c1076 = true := by
  change (checkCertificateUsing sixRows domain allow p983 c983 && checkCertificateUsing sixRows domain allow p1050 c1050 && checkCertificateUsing sixRows domain allow p1075 c1075) = true
  simp only [checked983, checked1050, checked1075] <;> rfl

private def p1077 : Fin 15 → Option (Fin 3) := Function.update p1078 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1077 : checkCertificateUsing sixRows domain allow p1077 c1077 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1078 : checkCertificateUsing sixRows domain allow p1078 c1078 = true := by
  change (checkCertificateUsing sixRows domain allow p958 c958 && checkCertificateUsing sixRows domain allow p1076 c1076 && checkCertificateUsing sixRows domain allow p1077 c1077) = true
  simp only [checked958, checked1076, checked1077] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1079 : checkCertificateUsing sixRows domain allow p1079 c1079 = true := by
  change (checkCertificateUsing sixRows domain allow p956 c956 && checkCertificateUsing sixRows domain allow p957 c957 && checkCertificateUsing sixRows domain allow p1078 c1078) = true
  simp only [checked956, checked957, checked1078] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1080 : checkCertificateUsing sixRows domain allow p1080 c1080 = true := by
  change (checkCertificateUsing sixRows domain allow p954 c954 && checkCertificateUsing sixRows domain allow p955 c955 && checkCertificateUsing sixRows domain allow p1079 c1079) = true
  simp only [checked954, checked955, checked1079] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1081 : checkCertificateUsing sixRows domain allow p1081 c1081 = true := by
  change (checkCertificateUsing sixRows domain allow p664 c664 && checkCertificateUsing sixRows domain allow p953 c953 && checkCertificateUsing sixRows domain allow p1080 c1080) = true
  simp only [checked664, checked953, checked1080] <;> rfl

private def p1625 : Fin 15 → Option (Fin 3) := Function.update p1626 1 (some 2)
private def p1208 : Fin 15 → Option (Fin 3) := Function.update p1625 2 (some 0)
private def p1082 : Fin 15 → Option (Fin 3) := Function.update p1208 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1082 : checkCertificateUsing sixRows domain allow p1082 c1082 = true := by
  decide +kernel

private def p1206 : Fin 15 → Option (Fin 3) := Function.update p1208 5 (some 1)
private def p1083 : Fin 15 → Option (Fin 3) := Function.update p1206 8 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1083 : checkCertificateUsing sixRows domain allow p1083 c1083 = true := by
  decide +kernel

private def p1204 : Fin 15 → Option (Fin 3) := Function.update p1206 8 (some 1)
private def p1084 : Fin 15 → Option (Fin 3) := Function.update p1204 12 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1084 : checkCertificateUsing sixRows domain allow p1084 c1084 = true := by
  decide +kernel

private def p1202 : Fin 15 → Option (Fin 3) := Function.update p1204 12 (some 1)
private def p1109 : Fin 15 → Option (Fin 3) := Function.update p1202 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1109 : checkCertificateUsing sixRows domain allow p1109 c1109 = true := by
  decide +kernel

private def p1134 : Fin 15 → Option (Fin 3) := Function.update p1202 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1134 : checkCertificateUsing sixRows domain allow p1134 c1134 = true := by
  decide +kernel

private def p1201 : Fin 15 → Option (Fin 3) := Function.update p1202 3 (some 2)
private def p1135 : Fin 15 → Option (Fin 3) := Function.update p1201 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1135 : checkCertificateUsing sixRows domain allow p1135 c1135 = true := by
  decide +kernel

private def p1136 : Fin 15 → Option (Fin 3) := Function.update p1201 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1136 : checkCertificateUsing sixRows domain allow p1136 c1136 = true := by
  decide +kernel

private def p1200 : Fin 15 → Option (Fin 3) := Function.update p1201 6 (some 2)
private def p1137 : Fin 15 → Option (Fin 3) := Function.update p1200 9 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1137 : checkCertificateUsing sixRows domain allow p1137 c1137 = true := by
  decide +kernel

private def p1198 : Fin 15 → Option (Fin 3) := Function.update p1200 9 (some 1)
private def p1165 : Fin 15 → Option (Fin 3) := Function.update p1198 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1165 : checkCertificateUsing sixRows domain allow p1165 c1165 = true := by
  decide +kernel

private def p1181 : Fin 15 → Option (Fin 3) := Function.update p1198 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1181 : checkCertificateUsing sixRows domain allow p1181 c1181 = true := by
  decide +kernel

private def p1197 : Fin 15 → Option (Fin 3) := Function.update p1198 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1197 : checkCertificateUsing sixRows domain allow p1197 c1197 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1198 : checkCertificateUsing sixRows domain allow p1198 c1198 = true := by
  change (checkCertificateUsing sixRows domain allow p1165 c1165 && checkCertificateUsing sixRows domain allow p1181 c1181 && checkCertificateUsing sixRows domain allow p1197 c1197) = true
  simp only [checked1165, checked1181, checked1197] <;> rfl

private def p1199 : Fin 15 → Option (Fin 3) := Function.update p1200 9 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1199 : checkCertificateUsing sixRows domain allow p1199 c1199 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1200 : checkCertificateUsing sixRows domain allow p1200 c1200 = true := by
  change (checkCertificateUsing sixRows domain allow p1137 c1137 && checkCertificateUsing sixRows domain allow p1198 c1198 && checkCertificateUsing sixRows domain allow p1199 c1199) = true
  simp only [checked1137, checked1198, checked1199] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1201 : checkCertificateUsing sixRows domain allow p1201 c1201 = true := by
  change (checkCertificateUsing sixRows domain allow p1135 c1135 && checkCertificateUsing sixRows domain allow p1136 c1136 && checkCertificateUsing sixRows domain allow p1200 c1200) = true
  simp only [checked1135, checked1136, checked1200] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1202 : checkCertificateUsing sixRows domain allow p1202 c1202 = true := by
  change (checkCertificateUsing sixRows domain allow p1109 c1109 && checkCertificateUsing sixRows domain allow p1134 c1134 && checkCertificateUsing sixRows domain allow p1201 c1201) = true
  simp only [checked1109, checked1134, checked1201] <;> rfl

private def p1203 : Fin 15 → Option (Fin 3) := Function.update p1204 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1203 : checkCertificateUsing sixRows domain allow p1203 c1203 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1204 : checkCertificateUsing sixRows domain allow p1204 c1204 = true := by
  change (checkCertificateUsing sixRows domain allow p1084 c1084 && checkCertificateUsing sixRows domain allow p1202 c1202 && checkCertificateUsing sixRows domain allow p1203 c1203) = true
  simp only [checked1084, checked1202, checked1203] <;> rfl

private def p1205 : Fin 15 → Option (Fin 3) := Function.update p1206 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1205 : checkCertificateUsing sixRows domain allow p1205 c1205 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1206 : checkCertificateUsing sixRows domain allow p1206 c1206 = true := by
  change (checkCertificateUsing sixRows domain allow p1083 c1083 && checkCertificateUsing sixRows domain allow p1204 c1204 && checkCertificateUsing sixRows domain allow p1205 c1205) = true
  simp only [checked1083, checked1204, checked1205] <;> rfl

private def p1207 : Fin 15 → Option (Fin 3) := Function.update p1208 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1207 : checkCertificateUsing sixRows domain allow p1207 c1207 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1208 : checkCertificateUsing sixRows domain allow p1208 c1208 = true := by
  change (checkCertificateUsing sixRows domain allow p1082 c1082 && checkCertificateUsing sixRows domain allow p1206 c1206 && checkCertificateUsing sixRows domain allow p1207 c1207) = true
  simp only [checked1082, checked1206, checked1207] <;> rfl

private def p1335 : Fin 15 → Option (Fin 3) := Function.update p1625 2 (some 1)
private def p1209 : Fin 15 → Option (Fin 3) := Function.update p1335 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1209 : checkCertificateUsing sixRows domain allow p1209 c1209 = true := by
  decide +kernel

private def p1333 : Fin 15 → Option (Fin 3) := Function.update p1335 5 (some 1)
private def p1210 : Fin 15 → Option (Fin 3) := Function.update p1333 8 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1210 : checkCertificateUsing sixRows domain allow p1210 c1210 = true := by
  decide +kernel

private def p1331 : Fin 15 → Option (Fin 3) := Function.update p1333 8 (some 1)
private def p1211 : Fin 15 → Option (Fin 3) := Function.update p1331 12 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1211 : checkCertificateUsing sixRows domain allow p1211 c1211 = true := by
  decide +kernel

private def p1212 : Fin 15 → Option (Fin 3) := Function.update p1331 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1212 : checkCertificateUsing sixRows domain allow p1212 c1212 = true := by
  decide +kernel

private def p1330 : Fin 15 → Option (Fin 3) := Function.update p1331 12 (some 2)
private def p1237 : Fin 15 → Option (Fin 3) := Function.update p1330 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1237 : checkCertificateUsing sixRows domain allow p1237 c1237 = true := by
  decide +kernel

private def p1262 : Fin 15 → Option (Fin 3) := Function.update p1330 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1262 : checkCertificateUsing sixRows domain allow p1262 c1262 = true := by
  decide +kernel

private def p1329 : Fin 15 → Option (Fin 3) := Function.update p1330 3 (some 2)
private def p1263 : Fin 15 → Option (Fin 3) := Function.update p1329 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1263 : checkCertificateUsing sixRows domain allow p1263 c1263 = true := by
  decide +kernel

private def p1264 : Fin 15 → Option (Fin 3) := Function.update p1329 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1264 : checkCertificateUsing sixRows domain allow p1264 c1264 = true := by
  decide +kernel

private def p1328 : Fin 15 → Option (Fin 3) := Function.update p1329 6 (some 2)
private def p1265 : Fin 15 → Option (Fin 3) := Function.update p1328 9 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1265 : checkCertificateUsing sixRows domain allow p1265 c1265 = true := by
  decide +kernel

private def p1326 : Fin 15 → Option (Fin 3) := Function.update p1328 9 (some 1)
private def p1281 : Fin 15 → Option (Fin 3) := Function.update p1326 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1281 : checkCertificateUsing sixRows domain allow p1281 c1281 = true := by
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
  change (checkCertificateUsing sixRows domain allow p1281 c1281 && checkCertificateUsing sixRows domain allow p1309 c1309 && checkCertificateUsing sixRows domain allow p1325 c1325) = true
  simp only [checked1281, checked1309, checked1325] <;> rfl

private def p1327 : Fin 15 → Option (Fin 3) := Function.update p1328 9 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1327 : checkCertificateUsing sixRows domain allow p1327 c1327 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1328 : checkCertificateUsing sixRows domain allow p1328 c1328 = true := by
  change (checkCertificateUsing sixRows domain allow p1265 c1265 && checkCertificateUsing sixRows domain allow p1326 c1326 && checkCertificateUsing sixRows domain allow p1327 c1327) = true
  simp only [checked1265, checked1326, checked1327] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1329 : checkCertificateUsing sixRows domain allow p1329 c1329 = true := by
  change (checkCertificateUsing sixRows domain allow p1263 c1263 && checkCertificateUsing sixRows domain allow p1264 c1264 && checkCertificateUsing sixRows domain allow p1328 c1328) = true
  simp only [checked1263, checked1264, checked1328] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1330 : checkCertificateUsing sixRows domain allow p1330 c1330 = true := by
  change (checkCertificateUsing sixRows domain allow p1237 c1237 && checkCertificateUsing sixRows domain allow p1262 c1262 && checkCertificateUsing sixRows domain allow p1329 c1329) = true
  simp only [checked1237, checked1262, checked1329] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1331 : checkCertificateUsing sixRows domain allow p1331 c1331 = true := by
  change (checkCertificateUsing sixRows domain allow p1211 c1211 && checkCertificateUsing sixRows domain allow p1212 c1212 && checkCertificateUsing sixRows domain allow p1330 c1330) = true
  simp only [checked1211, checked1212, checked1330] <;> rfl

private def p1332 : Fin 15 → Option (Fin 3) := Function.update p1333 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1332 : checkCertificateUsing sixRows domain allow p1332 c1332 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1333 : checkCertificateUsing sixRows domain allow p1333 c1333 = true := by
  change (checkCertificateUsing sixRows domain allow p1210 c1210 && checkCertificateUsing sixRows domain allow p1331 c1331 && checkCertificateUsing sixRows domain allow p1332 c1332) = true
  simp only [checked1210, checked1331, checked1332] <;> rfl

private def p1334 : Fin 15 → Option (Fin 3) := Function.update p1335 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1334 : checkCertificateUsing sixRows domain allow p1334 c1334 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1335 : checkCertificateUsing sixRows domain allow p1335 c1335 = true := by
  change (checkCertificateUsing sixRows domain allow p1209 c1209 && checkCertificateUsing sixRows domain allow p1333 c1333 && checkCertificateUsing sixRows domain allow p1334 c1334) = true
  simp only [checked1209, checked1333, checked1334] <;> rfl

private def p1624 : Fin 15 → Option (Fin 3) := Function.update p1625 2 (some 2)
private def p1621 : Fin 15 → Option (Fin 3) := Function.update p1624 12 (some 0)
private def p1414 : Fin 15 → Option (Fin 3) := Function.update p1621 3 (some 0)
private def p1411 : Fin 15 → Option (Fin 3) := Function.update p1414 6 (some 0)
private def p1408 : Fin 15 → Option (Fin 3) := Function.update p1411 10 (some 0)
private def p1405 : Fin 15 → Option (Fin 3) := Function.update p1408 11 (some 0)
private def p1366 : Fin 15 → Option (Fin 3) := Function.update p1405 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1366 : checkCertificateUsing sixRows domain allow p1366 c1366 = true := by
  decide +kernel

private def p1385 : Fin 15 → Option (Fin 3) := Function.update p1405 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1385 : checkCertificateUsing sixRows domain allow p1385 c1385 = true := by
  decide +kernel

private def p1404 : Fin 15 → Option (Fin 3) := Function.update p1405 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1404 : checkCertificateUsing sixRows domain allow p1404 c1404 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1405 : checkCertificateUsing sixRows domain allow p1405 c1405 = true := by
  change (checkCertificateUsing sixRows domain allow p1366 c1366 && checkCertificateUsing sixRows domain allow p1385 c1385 && checkCertificateUsing sixRows domain allow p1404 c1404) = true
  simp only [checked1366, checked1385, checked1404] <;> rfl

private def p1406 : Fin 15 → Option (Fin 3) := Function.update p1408 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1406 : checkCertificateUsing sixRows domain allow p1406 c1406 = true := by
  decide +kernel

private def p1407 : Fin 15 → Option (Fin 3) := Function.update p1408 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1407 : checkCertificateUsing sixRows domain allow p1407 c1407 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1408 : checkCertificateUsing sixRows domain allow p1408 c1408 = true := by
  change (checkCertificateUsing sixRows domain allow p1405 c1405 && checkCertificateUsing sixRows domain allow p1406 c1406 && checkCertificateUsing sixRows domain allow p1407 c1407) = true
  simp only [checked1405, checked1406, checked1407] <;> rfl

private def p1409 : Fin 15 → Option (Fin 3) := Function.update p1411 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1409 : checkCertificateUsing sixRows domain allow p1409 c1409 = true := by
  decide +kernel

private def p1410 : Fin 15 → Option (Fin 3) := Function.update p1411 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1410 : checkCertificateUsing sixRows domain allow p1410 c1410 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1411 : checkCertificateUsing sixRows domain allow p1411 c1411 = true := by
  change (checkCertificateUsing sixRows domain allow p1408 c1408 && checkCertificateUsing sixRows domain allow p1409 c1409 && checkCertificateUsing sixRows domain allow p1410 c1410) = true
  simp only [checked1408, checked1409, checked1410] <;> rfl

private def p1412 : Fin 15 → Option (Fin 3) := Function.update p1414 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1412 : checkCertificateUsing sixRows domain allow p1412 c1412 = true := by
  decide +kernel

private def p1413 : Fin 15 → Option (Fin 3) := Function.update p1414 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1413 : checkCertificateUsing sixRows domain allow p1413 c1413 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1414 : checkCertificateUsing sixRows domain allow p1414 c1414 = true := by
  change (checkCertificateUsing sixRows domain allow p1411 c1411 && checkCertificateUsing sixRows domain allow p1412 c1412 && checkCertificateUsing sixRows domain allow p1413 c1413) = true
  simp only [checked1411, checked1412, checked1413] <;> rfl

private def p1499 : Fin 15 → Option (Fin 3) := Function.update p1621 3 (some 1)
private def p1415 : Fin 15 → Option (Fin 3) := Function.update p1499 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1415 : checkCertificateUsing sixRows domain allow p1415 c1415 = true := by
  decide +kernel

private def p1497 : Fin 15 → Option (Fin 3) := Function.update p1499 6 (some 1)
private def p1494 : Fin 15 → Option (Fin 3) := Function.update p1497 10 (some 0)
private def p1491 : Fin 15 → Option (Fin 3) := Function.update p1494 11 (some 0)
private def p1434 : Fin 15 → Option (Fin 3) := Function.update p1491 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1434 : checkCertificateUsing sixRows domain allow p1434 c1434 = true := by
  decide +kernel

private def p1471 : Fin 15 → Option (Fin 3) := Function.update p1491 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1471 : checkCertificateUsing sixRows domain allow p1471 c1471 = true := by
  decide +kernel

private def p1490 : Fin 15 → Option (Fin 3) := Function.update p1491 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1490 : checkCertificateUsing sixRows domain allow p1490 c1490 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1491 : checkCertificateUsing sixRows domain allow p1491 c1491 = true := by
  change (checkCertificateUsing sixRows domain allow p1434 c1434 && checkCertificateUsing sixRows domain allow p1471 c1471 && checkCertificateUsing sixRows domain allow p1490 c1490) = true
  simp only [checked1434, checked1471, checked1490] <;> rfl

private def p1492 : Fin 15 → Option (Fin 3) := Function.update p1494 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1492 : checkCertificateUsing sixRows domain allow p1492 c1492 = true := by
  decide +kernel

private def p1493 : Fin 15 → Option (Fin 3) := Function.update p1494 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1493 : checkCertificateUsing sixRows domain allow p1493 c1493 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1494 : checkCertificateUsing sixRows domain allow p1494 c1494 = true := by
  change (checkCertificateUsing sixRows domain allow p1491 c1491 && checkCertificateUsing sixRows domain allow p1492 c1492 && checkCertificateUsing sixRows domain allow p1493 c1493) = true
  simp only [checked1491, checked1492, checked1493] <;> rfl

private def p1495 : Fin 15 → Option (Fin 3) := Function.update p1497 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1495 : checkCertificateUsing sixRows domain allow p1495 c1495 = true := by
  decide +kernel

private def p1496 : Fin 15 → Option (Fin 3) := Function.update p1497 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1496 : checkCertificateUsing sixRows domain allow p1496 c1496 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1497 : checkCertificateUsing sixRows domain allow p1497 c1497 = true := by
  change (checkCertificateUsing sixRows domain allow p1494 c1494 && checkCertificateUsing sixRows domain allow p1495 c1495 && checkCertificateUsing sixRows domain allow p1496 c1496) = true
  simp only [checked1494, checked1495, checked1496] <;> rfl

private def p1498 : Fin 15 → Option (Fin 3) := Function.update p1499 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1498 : checkCertificateUsing sixRows domain allow p1498 c1498 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1499 : checkCertificateUsing sixRows domain allow p1499 c1499 = true := by
  change (checkCertificateUsing sixRows domain allow p1415 c1415 && checkCertificateUsing sixRows domain allow p1497 c1497 && checkCertificateUsing sixRows domain allow p1498 c1498) = true
  simp only [checked1415, checked1497, checked1498] <;> rfl

private def p1620 : Fin 15 → Option (Fin 3) := Function.update p1621 3 (some 2)
private def p1500 : Fin 15 → Option (Fin 3) := Function.update p1620 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1500 : checkCertificateUsing sixRows domain allow p1500 c1500 = true := by
  decide +kernel

private def p1501 : Fin 15 → Option (Fin 3) := Function.update p1620 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1501 : checkCertificateUsing sixRows domain allow p1501 c1501 = true := by
  decide +kernel

private def p1619 : Fin 15 → Option (Fin 3) := Function.update p1620 6 (some 2)
private def p1526 : Fin 15 → Option (Fin 3) := Function.update p1619 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1526 : checkCertificateUsing sixRows domain allow p1526 c1526 = true := by
  decide +kernel

private def p1551 : Fin 15 → Option (Fin 3) := Function.update p1619 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1551 : checkCertificateUsing sixRows domain allow p1551 c1551 = true := by
  decide +kernel

private def p1618 : Fin 15 → Option (Fin 3) := Function.update p1619 4 (some 2)
private def p1552 : Fin 15 → Option (Fin 3) := Function.update p1618 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1552 : checkCertificateUsing sixRows domain allow p1552 c1552 = true := by
  decide +kernel

private def p1553 : Fin 15 → Option (Fin 3) := Function.update p1618 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1553 : checkCertificateUsing sixRows domain allow p1553 c1553 = true := by
  decide +kernel

private def p1617 : Fin 15 → Option (Fin 3) := Function.update p1618 7 (some 2)
private def p1614 : Fin 15 → Option (Fin 3) := Function.update p1617 13 (some 0)
private def p1611 : Fin 15 → Option (Fin 3) := Function.update p1614 14 (some 0)
private def p1572 : Fin 15 → Option (Fin 3) := Function.update p1611 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1572 : checkCertificateUsing sixRows domain allow p1572 c1572 = true := by
  decide +kernel

private def p1591 : Fin 15 → Option (Fin 3) := Function.update p1611 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1591 : checkCertificateUsing sixRows domain allow p1591 c1591 = true := by
  decide +kernel

private def p1610 : Fin 15 → Option (Fin 3) := Function.update p1611 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1610 : checkCertificateUsing sixRows domain allow p1610 c1610 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1611 : checkCertificateUsing sixRows domain allow p1611 c1611 = true := by
  change (checkCertificateUsing sixRows domain allow p1572 c1572 && checkCertificateUsing sixRows domain allow p1591 c1591 && checkCertificateUsing sixRows domain allow p1610 c1610) = true
  simp only [checked1572, checked1591, checked1610] <;> rfl

private def p1612 : Fin 15 → Option (Fin 3) := Function.update p1614 14 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1612 : checkCertificateUsing sixRows domain allow p1612 c1612 = true := by
  decide +kernel

private def p1613 : Fin 15 → Option (Fin 3) := Function.update p1614 14 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1613 : checkCertificateUsing sixRows domain allow p1613 c1613 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1614 : checkCertificateUsing sixRows domain allow p1614 c1614 = true := by
  change (checkCertificateUsing sixRows domain allow p1611 c1611 && checkCertificateUsing sixRows domain allow p1612 c1612 && checkCertificateUsing sixRows domain allow p1613 c1613) = true
  simp only [checked1611, checked1612, checked1613] <;> rfl

private def p1615 : Fin 15 → Option (Fin 3) := Function.update p1617 13 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1615 : checkCertificateUsing sixRows domain allow p1615 c1615 = true := by
  decide +kernel

private def p1616 : Fin 15 → Option (Fin 3) := Function.update p1617 13 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1616 : checkCertificateUsing sixRows domain allow p1616 c1616 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1617 : checkCertificateUsing sixRows domain allow p1617 c1617 = true := by
  change (checkCertificateUsing sixRows domain allow p1614 c1614 && checkCertificateUsing sixRows domain allow p1615 c1615 && checkCertificateUsing sixRows domain allow p1616 c1616) = true
  simp only [checked1614, checked1615, checked1616] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1618 : checkCertificateUsing sixRows domain allow p1618 c1618 = true := by
  change (checkCertificateUsing sixRows domain allow p1552 c1552 && checkCertificateUsing sixRows domain allow p1553 c1553 && checkCertificateUsing sixRows domain allow p1617 c1617) = true
  simp only [checked1552, checked1553, checked1617] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1619 : checkCertificateUsing sixRows domain allow p1619 c1619 = true := by
  change (checkCertificateUsing sixRows domain allow p1526 c1526 && checkCertificateUsing sixRows domain allow p1551 c1551 && checkCertificateUsing sixRows domain allow p1618 c1618) = true
  simp only [checked1526, checked1551, checked1618] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1620 : checkCertificateUsing sixRows domain allow p1620 c1620 = true := by
  change (checkCertificateUsing sixRows domain allow p1500 c1500 && checkCertificateUsing sixRows domain allow p1501 c1501 && checkCertificateUsing sixRows domain allow p1619 c1619) = true
  simp only [checked1500, checked1501, checked1619] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1621 : checkCertificateUsing sixRows domain allow p1621 c1621 = true := by
  change (checkCertificateUsing sixRows domain allow p1414 c1414 && checkCertificateUsing sixRows domain allow p1499 c1499 && checkCertificateUsing sixRows domain allow p1620 c1620) = true
  simp only [checked1414, checked1499, checked1620] <;> rfl

private def p1622 : Fin 15 → Option (Fin 3) := Function.update p1624 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1622 : checkCertificateUsing sixRows domain allow p1622 c1622 = true := by
  decide +kernel

private def p1623 : Fin 15 → Option (Fin 3) := Function.update p1624 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1623 : checkCertificateUsing sixRows domain allow p1623 c1623 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1624 : checkCertificateUsing sixRows domain allow p1624 c1624 = true := by
  change (checkCertificateUsing sixRows domain allow p1621 c1621 && checkCertificateUsing sixRows domain allow p1622 c1622 && checkCertificateUsing sixRows domain allow p1623 c1623) = true
  simp only [checked1621, checked1622, checked1623] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1625 : checkCertificateUsing sixRows domain allow p1625 c1625 = true := by
  change (checkCertificateUsing sixRows domain allow p1208 c1208 && checkCertificateUsing sixRows domain allow p1335 c1335 && checkCertificateUsing sixRows domain allow p1624 c1624) = true
  simp only [checked1208, checked1335, checked1624] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1626 : checkCertificateUsing sixRows domain allow p1626 c1626 = true := by
  change (checkCertificateUsing sixRows domain allow p537 c537 && checkCertificateUsing sixRows domain allow p1081 c1081 && checkCertificateUsing sixRows domain allow p1625 c1625) = true
  simp only [checked537, checked1081, checked1625] <;> rfl

theorem SixHole0_checked :
    checkCertificate sixRows {1,2,3,4,5,6,7,8,9,10,11,12,13,14} SixHole0Constraints
      (fun _ => none) SixHole0Certificate = true := by
  rw [SixHole0Constraints, checkCertificate_triples]
  exact checked1626

end LinearQuartets
