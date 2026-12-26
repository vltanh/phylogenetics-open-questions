module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,2,3,5,6,7,8,9,10,11,12,13,14}
@[expose] def SixHole4Constraints : Finset (Finset (Fin 15)) := triples ({0,1,2,3,5,6,7,8,9,10,11,12,13,14} : Finset (Fin 15))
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
private def c25 : Certificate 15 105 := .bad {0,7,11}
private def c26 : Certificate 15 105 := .bad {0,7,11}
private def c27 : Certificate 15 105 := .split 11 c24 c25 c26
private def c28 : Certificate 15 105 := .bad {6,7,8}
private def c29 : Certificate 15 105 := .bad {6,7,8}
private def c30 : Certificate 15 105 := .split 8 c27 c28 c29
private def c31 : Certificate 15 105 := .bad {6,7,8}
private def c32 : Certificate 15 105 := .bad {6,7,9}
private def c33 : Certificate 15 105 := .bad {6,7,9}
private def c34 : Certificate 15 105 := .bad {0,7,11}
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
private def c45 : Certificate 15 105 := .bad {0,7,11}
private def c46 : Certificate 15 105 := .split 11 c34 c44 c45
private def c47 : Certificate 15 105 := .split 9 c32 c33 c46
private def c48 : Certificate 15 105 := .bad {6,7,8}
private def c49 : Certificate 15 105 := .split 8 c31 c47 c48
private def c50 : Certificate 15 105 := .bad {6,7,8}
private def c51 : Certificate 15 105 := .bad {6,7,8}
private def c52 : Certificate 15 105 := .bad {6,7,9}
private def c53 : Certificate 15 105 := .bad {6,7,9}
private def c54 : Certificate 15 105 := .bad {0,7,11}
private def c55 : Certificate 15 105 := .bad {0,7,11}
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
private def c70 : Certificate 15 105 := .bad {0,6,10}
private def c71 : Certificate 15 105 := .bad {0,6,10}
private def c72 : Certificate 15 105 := .split 10 c69 c70 c71
private def c73 : Certificate 15 105 := .bad {0,6,10}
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
private def c87 : Certificate 15 105 := .bad {0,7,11}
private def c88 : Certificate 15 105 := .bad {0,7,11}
private def c89 : Certificate 15 105 := .split 11 c86 c87 c88
private def c90 : Certificate 15 105 := .bad {6,7,9}
private def c91 : Certificate 15 105 := .split 9 c76 c89 c90
private def c92 : Certificate 15 105 := .split 8 c74 c75 c91
private def c93 : Certificate 15 105 := .bad {0,7,11}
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
private def c119 : Certificate 15 105 := .bad {0,7,11}
private def c120 : Certificate 15 105 := .split 11 c93 c118 c119
private def c121 : Certificate 15 105 := .bad {6,7,9}
private def c122 : Certificate 15 105 := .bad {6,7,9}
private def c123 : Certificate 15 105 := .split 9 c120 c121 c122
private def c124 : Certificate 15 105 := .bad {6,7,8}
private def c125 : Certificate 15 105 := .bad {6,7,8}
private def c126 : Certificate 15 105 := .bad {6,7,9}
private def c127 : Certificate 15 105 := .bad {6,7,9}
private def c128 : Certificate 15 105 := .bad {0,7,11}
private def c129 : Certificate 15 105 := .bad {0,7,11}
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
private def c144 : Certificate 15 105 := .bad {0,6,10}
private def c145 : Certificate 15 105 := .split 10 c73 c143 c144
private def c146 : Certificate 15 105 := .bad {0,6,10}
private def c147 : Certificate 15 105 := .bad {0,6,10}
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
private def c160 : Certificate 15 105 := .bad {0,7,11}
private def c161 : Certificate 15 105 := .bad {0,7,11}
private def c162 : Certificate 15 105 := .split 11 c159 c160 c161
private def c163 : Certificate 15 105 := .bad {6,7,9}
private def c164 : Certificate 15 105 := .split 9 c149 c162 c163
private def c165 : Certificate 15 105 := .bad {6,7,8}
private def c166 : Certificate 15 105 := .split 8 c148 c164 c165
private def c167 : Certificate 15 105 := .bad {6,7,8}
private def c168 : Certificate 15 105 := .bad {6,7,9}
private def c169 : Certificate 15 105 := .bad {0,7,11}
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
private def c180 : Certificate 15 105 := .bad {0,7,11}
private def c181 : Certificate 15 105 := .split 11 c169 c179 c180
private def c182 : Certificate 15 105 := .bad {6,7,9}
private def c183 : Certificate 15 105 := .split 9 c168 c181 c182
private def c184 : Certificate 15 105 := .bad {6,7,8}
private def c185 : Certificate 15 105 := .split 8 c167 c183 c184
private def c186 : Certificate 15 105 := .bad {0,7,11}
private def c187 : Certificate 15 105 := .bad {0,7,11}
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
private def c226 : Certificate 15 105 := .bad {1,2,5}
private def c227 : Certificate 15 105 := .bad {1,2,5}
private def c228 : Certificate 15 105 := .split 5 c225 c226 c227
private def c229 : Certificate 15 105 := .bad {1,2,5}
private def c230 : Certificate 15 105 := .bad {0,2,7}
private def c231 : Certificate 15 105 := .bad {0,2,7}
private def c232 : Certificate 15 105 := .bad {1,2,8}
private def c233 : Certificate 15 105 := .bad {1,2,8}
private def c234 : Certificate 15 105 := .bad {3,5,9}
private def c235 : Certificate 15 105 := .bad {3,5,9}
private def c236 : Certificate 15 105 := .bad {0,2,11}
private def c237 : Certificate 15 105 := .bad {0,2,11}
private def c238 : Certificate 15 105 := .bad {1,2,12}
private def c239 : Certificate 15 105 := .bad {1,2,12}
private def c240 : Certificate 15 105 := .bad {3,5,13}
private def c241 : Certificate 15 105 := .bad {3,5,13}
private def c242 : Certificate 15 105 := .bad {6,7,14}
private def c243 : Certificate 15 105 := .bad {6,7,14}
private def c244 : Certificate 15 105 := .leaf 90
private def c245 : Certificate 15 105 := .split 14 c242 c243 c244
private def c246 : Certificate 15 105 := .bad {0,6,10}
private def c247 : Certificate 15 105 := .bad {0,6,10}
private def c248 : Certificate 15 105 := .split 10 c245 c246 c247
private def c249 : Certificate 15 105 := .bad {0,6,10}
private def c250 : Certificate 15 105 := .bad {6,7,14}
private def c251 : Certificate 15 105 := .leaf 92
private def c252 : Certificate 15 105 := .bad {6,7,14}
private def c253 : Certificate 15 105 := .split 14 c250 c251 c252
private def c254 : Certificate 15 105 := .bad {0,6,10}
private def c255 : Certificate 15 105 := .split 10 c249 c253 c254
private def c256 : Certificate 15 105 := .bad {0,6,10}
private def c257 : Certificate 15 105 := .bad {0,6,10}
private def c258 : Certificate 15 105 := .leaf 91
private def c259 : Certificate 15 105 := .bad {6,7,14}
private def c260 : Certificate 15 105 := .bad {6,7,14}
private def c261 : Certificate 15 105 := .split 14 c258 c259 c260
private def c262 : Certificate 15 105 := .split 10 c256 c257 c261
private def c263 : Certificate 15 105 := .split 6 c248 c255 c262
private def c264 : Certificate 15 105 := .split 13 c240 c241 c263
private def c265 : Certificate 15 105 := .split 12 c238 c239 c264
private def c266 : Certificate 15 105 := .split 11 c236 c237 c265
private def c267 : Certificate 15 105 := .split 9 c234 c235 c266
private def c268 : Certificate 15 105 := .split 8 c232 c233 c267
private def c269 : Certificate 15 105 := .split 7 c230 c231 c268
private def c270 : Certificate 15 105 := .bad {1,2,5}
private def c271 : Certificate 15 105 := .split 5 c229 c269 c270
private def c272 : Certificate 15 105 := .bad {1,2,5}
private def c273 : Certificate 15 105 := .bad {1,2,5}
private def c274 : Certificate 15 105 := .bad {0,2,7}
private def c275 : Certificate 15 105 := .bad {0,2,7}
private def c276 : Certificate 15 105 := .bad {1,2,8}
private def c277 : Certificate 15 105 := .bad {1,2,8}
private def c278 : Certificate 15 105 := .bad {3,5,9}
private def c279 : Certificate 15 105 := .bad {3,5,9}
private def c280 : Certificate 15 105 := .bad {0,2,11}
private def c281 : Certificate 15 105 := .bad {0,2,11}
private def c282 : Certificate 15 105 := .bad {1,2,12}
private def c283 : Certificate 15 105 := .bad {1,2,12}
private def c284 : Certificate 15 105 := .bad {3,5,13}
private def c285 : Certificate 15 105 := .bad {3,5,13}
private def c286 : Certificate 15 105 := .bad {6,7,14}
private def c287 : Certificate 15 105 := .bad {6,7,14}
private def c288 : Certificate 15 105 := .leaf 0
private def c289 : Certificate 15 105 := .split 14 c286 c287 c288
private def c290 : Certificate 15 105 := .bad {0,6,10}
private def c291 : Certificate 15 105 := .bad {0,6,10}
private def c292 : Certificate 15 105 := .split 10 c289 c290 c291
private def c293 : Certificate 15 105 := .bad {0,6,10}
private def c294 : Certificate 15 105 := .bad {6,7,14}
private def c295 : Certificate 15 105 := .leaf 2
private def c296 : Certificate 15 105 := .bad {6,7,14}
private def c297 : Certificate 15 105 := .split 14 c294 c295 c296
private def c298 : Certificate 15 105 := .bad {0,6,10}
private def c299 : Certificate 15 105 := .split 10 c293 c297 c298
private def c300 : Certificate 15 105 := .bad {0,6,10}
private def c301 : Certificate 15 105 := .bad {0,6,10}
private def c302 : Certificate 15 105 := .leaf 1
private def c303 : Certificate 15 105 := .bad {6,7,14}
private def c304 : Certificate 15 105 := .bad {6,7,14}
private def c305 : Certificate 15 105 := .split 14 c302 c303 c304
private def c306 : Certificate 15 105 := .split 10 c300 c301 c305
private def c307 : Certificate 15 105 := .split 6 c292 c299 c306
private def c308 : Certificate 15 105 := .split 13 c284 c285 c307
private def c309 : Certificate 15 105 := .split 12 c282 c283 c308
private def c310 : Certificate 15 105 := .split 11 c280 c281 c309
private def c311 : Certificate 15 105 := .split 9 c278 c279 c310
private def c312 : Certificate 15 105 := .split 8 c276 c277 c311
private def c313 : Certificate 15 105 := .split 7 c274 c275 c312
private def c314 : Certificate 15 105 := .split 5 c272 c273 c313
private def c315 : Certificate 15 105 := .split 2 c228 c271 c314
private def c316 : Certificate 15 105 := .bad {0,1,3}
private def c317 : Certificate 15 105 := .bad {0,1,3}
private def c318 : Certificate 15 105 := .split 3 c315 c316 c317
private def c319 : Certificate 15 105 := .bad {0,1,3}
private def c320 : Certificate 15 105 := .bad {0,1,6}
private def c321 : Certificate 15 105 := .bad {0,1,6}
private def c322 : Certificate 15 105 := .bad {0,1,10}
private def c323 : Certificate 15 105 := .bad {0,1,10}
private def c324 : Certificate 15 105 := .bad {1,2,5}
private def c325 : Certificate 15 105 := .bad {1,2,5}
private def c326 : Certificate 15 105 := .bad {1,2,8}
private def c327 : Certificate 15 105 := .bad {6,8,9}
private def c328 : Certificate 15 105 := .bad {1,2,12}
private def c329 : Certificate 15 105 := .bad {3,5,13}
private def c330 : Certificate 15 105 := .bad {6,7,14}
private def c331 : Certificate 15 105 := .leaf 69
private def c332 : Certificate 15 105 := .bad {6,7,14}
private def c333 : Certificate 15 105 := .split 14 c330 c331 c332
private def c334 : Certificate 15 105 := .bad {0,7,11}
private def c335 : Certificate 15 105 := .bad {0,7,11}
private def c336 : Certificate 15 105 := .split 11 c333 c334 c335
private def c337 : Certificate 15 105 := .bad {0,7,11}
private def c338 : Certificate 15 105 := .bad {6,7,14}
private def c339 : Certificate 15 105 := .bad {6,7,14}
private def c340 : Certificate 15 105 := .leaf 84
private def c341 : Certificate 15 105 := .split 14 c338 c339 c340
private def c342 : Certificate 15 105 := .bad {0,7,11}
private def c343 : Certificate 15 105 := .split 11 c337 c341 c342
private def c344 : Certificate 15 105 := .bad {0,7,11}
private def c345 : Certificate 15 105 := .bad {0,7,11}
private def c346 : Certificate 15 105 := .leaf 33
private def c347 : Certificate 15 105 := .bad {6,7,14}
private def c348 : Certificate 15 105 := .bad {6,7,14}
private def c349 : Certificate 15 105 := .split 14 c346 c347 c348
private def c350 : Certificate 15 105 := .split 11 c344 c345 c349
private def c351 : Certificate 15 105 := .split 7 c336 c343 c350
private def c352 : Certificate 15 105 := .bad {3,5,13}
private def c353 : Certificate 15 105 := .split 13 c329 c351 c352
private def c354 : Certificate 15 105 := .bad {1,2,12}
private def c355 : Certificate 15 105 := .split 12 c328 c353 c354
private def c356 : Certificate 15 105 := .bad {6,8,9}
private def c357 : Certificate 15 105 := .split 9 c327 c355 c356
private def c358 : Certificate 15 105 := .bad {1,2,8}
private def c359 : Certificate 15 105 := .split 8 c326 c357 c358
private def c360 : Certificate 15 105 := .split 5 c324 c325 c359
private def c361 : Certificate 15 105 := .bad {0,2,7}
private def c362 : Certificate 15 105 := .bad {0,2,7}
private def c363 : Certificate 15 105 := .bad {0,2,11}
private def c364 : Certificate 15 105 := .bad {0,2,11}
private def c365 : Certificate 15 105 := .leaf 57
private def c366 : Certificate 15 105 := .bad {3,5,13}
private def c367 : Certificate 15 105 := .bad {3,5,13}
private def c368 : Certificate 15 105 := .split 13 c365 c366 c367
private def c369 : Certificate 15 105 := .bad {1,5,12}
private def c370 : Certificate 15 105 := .bad {1,5,12}
private def c371 : Certificate 15 105 := .split 12 c368 c369 c370
private def c372 : Certificate 15 105 := .bad {1,5,12}
private def c373 : Certificate 15 105 := .bad {1,5,12}
private def c374 : Certificate 15 105 := .bad {3,5,13}
private def c375 : Certificate 15 105 := .bad {3,5,13}
private def c376 : Certificate 15 105 := .leaf 96
private def c377 : Certificate 15 105 := .split 13 c374 c375 c376
private def c378 : Certificate 15 105 := .split 12 c372 c373 c377
private def c379 : Certificate 15 105 := .bad {1,5,12}
private def c380 : Certificate 15 105 := .bad {3,5,13}
private def c381 : Certificate 15 105 := .leaf 36
private def c382 : Certificate 15 105 := .bad {3,5,13}
private def c383 : Certificate 15 105 := .split 13 c380 c381 c382
private def c384 : Certificate 15 105 := .bad {1,5,12}
private def c385 : Certificate 15 105 := .split 12 c379 c383 c384
private def c386 : Certificate 15 105 := .split 5 c371 c378 c385
private def c387 : Certificate 15 105 := .bad {6,7,14}
private def c388 : Certificate 15 105 := .bad {6,7,14}
private def c389 : Certificate 15 105 := .split 14 c386 c387 c388
private def c390 : Certificate 15 105 := .split 11 c363 c364 c389
private def c391 : Certificate 15 105 := .bad {6,8,9}
private def c392 : Certificate 15 105 := .bad {6,8,9}
private def c393 : Certificate 15 105 := .split 9 c390 c391 c392
private def c394 : Certificate 15 105 := .bad {1,2,8}
private def c395 : Certificate 15 105 := .bad {1,2,8}
private def c396 : Certificate 15 105 := .split 8 c393 c394 c395
private def c397 : Certificate 15 105 := .split 7 c361 c362 c396
private def c398 : Certificate 15 105 := .bad {1,2,5}
private def c399 : Certificate 15 105 := .bad {1,2,5}
private def c400 : Certificate 15 105 := .bad {0,2,7}
private def c401 : Certificate 15 105 := .bad {0,2,7}
private def c402 : Certificate 15 105 := .bad {1,2,8}
private def c403 : Certificate 15 105 := .bad {1,2,8}
private def c404 : Certificate 15 105 := .bad {6,8,9}
private def c405 : Certificate 15 105 := .bad {6,8,9}
private def c406 : Certificate 15 105 := .bad {0,2,11}
private def c407 : Certificate 15 105 := .bad {0,2,11}
private def c408 : Certificate 15 105 := .bad {1,2,12}
private def c409 : Certificate 15 105 := .bad {3,5,13}
private def c410 : Certificate 15 105 := .leaf 5
private def c411 : Certificate 15 105 := .bad {6,7,14}
private def c412 : Certificate 15 105 := .bad {6,7,14}
private def c413 : Certificate 15 105 := .split 14 c410 c411 c412
private def c414 : Certificate 15 105 := .bad {3,5,13}
private def c415 : Certificate 15 105 := .split 13 c409 c413 c414
private def c416 : Certificate 15 105 := .bad {1,2,12}
private def c417 : Certificate 15 105 := .split 12 c408 c415 c416
private def c418 : Certificate 15 105 := .split 11 c406 c407 c417
private def c419 : Certificate 15 105 := .split 9 c404 c405 c418
private def c420 : Certificate 15 105 := .split 8 c402 c403 c419
private def c421 : Certificate 15 105 := .split 7 c400 c401 c420
private def c422 : Certificate 15 105 := .split 5 c398 c399 c421
private def c423 : Certificate 15 105 := .split 2 c360 c397 c422
private def c424 : Certificate 15 105 := .split 10 c322 c323 c423
private def c425 : Certificate 15 105 := .split 6 c320 c321 c424
private def c426 : Certificate 15 105 := .bad {0,1,3}
private def c427 : Certificate 15 105 := .split 3 c319 c425 c426
private def c428 : Certificate 15 105 := .bad {0,1,3}
private def c429 : Certificate 15 105 := .bad {0,1,3}
private def c430 : Certificate 15 105 := .bad {0,1,6}
private def c431 : Certificate 15 105 := .bad {0,1,6}
private def c432 : Certificate 15 105 := .bad {0,1,10}
private def c433 : Certificate 15 105 := .bad {0,1,10}
private def c434 : Certificate 15 105 := .bad {1,2,5}
private def c435 : Certificate 15 105 := .bad {1,2,8}
private def c436 : Certificate 15 105 := .bad {3,5,9}
private def c437 : Certificate 15 105 := .bad {1,2,12}
private def c438 : Certificate 15 105 := .bad {10,12,13}
private def c439 : Certificate 15 105 := .bad {6,7,14}
private def c440 : Certificate 15 105 := .leaf 71
private def c441 : Certificate 15 105 := .bad {6,7,14}
private def c442 : Certificate 15 105 := .split 14 c439 c440 c441
private def c443 : Certificate 15 105 := .bad {0,7,11}
private def c444 : Certificate 15 105 := .bad {0,7,11}
private def c445 : Certificate 15 105 := .split 11 c442 c443 c444
private def c446 : Certificate 15 105 := .bad {0,7,11}
private def c447 : Certificate 15 105 := .bad {6,7,14}
private def c448 : Certificate 15 105 := .bad {6,7,14}
private def c449 : Certificate 15 105 := .leaf 86
private def c450 : Certificate 15 105 := .split 14 c447 c448 c449
private def c451 : Certificate 15 105 := .bad {0,7,11}
private def c452 : Certificate 15 105 := .split 11 c446 c450 c451
private def c453 : Certificate 15 105 := .bad {0,7,11}
private def c454 : Certificate 15 105 := .bad {0,7,11}
private def c455 : Certificate 15 105 := .leaf 35
private def c456 : Certificate 15 105 := .bad {6,7,14}
private def c457 : Certificate 15 105 := .bad {6,7,14}
private def c458 : Certificate 15 105 := .split 14 c455 c456 c457
private def c459 : Certificate 15 105 := .split 11 c453 c454 c458
private def c460 : Certificate 15 105 := .split 7 c445 c452 c459
private def c461 : Certificate 15 105 := .bad {10,12,13}
private def c462 : Certificate 15 105 := .split 13 c438 c460 c461
private def c463 : Certificate 15 105 := .bad {1,2,12}
private def c464 : Certificate 15 105 := .split 12 c437 c462 c463
private def c465 : Certificate 15 105 := .bad {3,5,9}
private def c466 : Certificate 15 105 := .split 9 c436 c464 c465
private def c467 : Certificate 15 105 := .bad {1,2,8}
private def c468 : Certificate 15 105 := .split 8 c435 c466 c467
private def c469 : Certificate 15 105 := .bad {1,2,5}
private def c470 : Certificate 15 105 := .split 5 c434 c468 c469
private def c471 : Certificate 15 105 := .bad {1,2,5}
private def c472 : Certificate 15 105 := .bad {0,2,7}
private def c473 : Certificate 15 105 := .bad {0,2,7}
private def c474 : Certificate 15 105 := .bad {1,2,8}
private def c475 : Certificate 15 105 := .bad {3,5,9}
private def c476 : Certificate 15 105 := .bad {0,2,11}
private def c477 : Certificate 15 105 := .bad {0,2,11}
private def c478 : Certificate 15 105 := .bad {1,2,12}
private def c479 : Certificate 15 105 := .bad {1,2,12}
private def c480 : Certificate 15 105 := .bad {10,12,13}
private def c481 : Certificate 15 105 := .bad {10,12,13}
private def c482 : Certificate 15 105 := .leaf 95
private def c483 : Certificate 15 105 := .bad {6,7,14}
private def c484 : Certificate 15 105 := .bad {6,7,14}
private def c485 : Certificate 15 105 := .split 14 c482 c483 c484
private def c486 : Certificate 15 105 := .split 13 c480 c481 c485
private def c487 : Certificate 15 105 := .split 12 c478 c479 c486
private def c488 : Certificate 15 105 := .split 11 c476 c477 c487
private def c489 : Certificate 15 105 := .bad {3,5,9}
private def c490 : Certificate 15 105 := .split 9 c475 c488 c489
private def c491 : Certificate 15 105 := .bad {1,2,8}
private def c492 : Certificate 15 105 := .split 8 c474 c490 c491
private def c493 : Certificate 15 105 := .split 7 c472 c473 c492
private def c494 : Certificate 15 105 := .bad {1,2,5}
private def c495 : Certificate 15 105 := .split 5 c471 c493 c494
private def c496 : Certificate 15 105 := .bad {0,2,7}
private def c497 : Certificate 15 105 := .bad {0,2,7}
private def c498 : Certificate 15 105 := .bad {0,2,11}
private def c499 : Certificate 15 105 := .bad {0,2,11}
private def c500 : Certificate 15 105 := .leaf 45
private def c501 : Certificate 15 105 := .bad {3,5,9}
private def c502 : Certificate 15 105 := .bad {3,5,9}
private def c503 : Certificate 15 105 := .split 9 c500 c501 c502
private def c504 : Certificate 15 105 := .bad {1,5,8}
private def c505 : Certificate 15 105 := .bad {1,5,8}
private def c506 : Certificate 15 105 := .split 8 c503 c504 c505
private def c507 : Certificate 15 105 := .bad {1,5,8}
private def c508 : Certificate 15 105 := .bad {3,5,9}
private def c509 : Certificate 15 105 := .leaf 24
private def c510 : Certificate 15 105 := .bad {3,5,9}
private def c511 : Certificate 15 105 := .split 9 c508 c509 c510
private def c512 : Certificate 15 105 := .bad {1,5,8}
private def c513 : Certificate 15 105 := .split 8 c507 c511 c512
private def c514 : Certificate 15 105 := .bad {1,5,8}
private def c515 : Certificate 15 105 := .bad {1,5,8}
private def c516 : Certificate 15 105 := .bad {3,5,9}
private def c517 : Certificate 15 105 := .bad {3,5,9}
private def c518 : Certificate 15 105 := .leaf 6
private def c519 : Certificate 15 105 := .split 9 c516 c517 c518
private def c520 : Certificate 15 105 := .split 8 c514 c515 c519
private def c521 : Certificate 15 105 := .split 5 c506 c513 c520
private def c522 : Certificate 15 105 := .bad {6,7,14}
private def c523 : Certificate 15 105 := .bad {6,7,14}
private def c524 : Certificate 15 105 := .split 14 c521 c522 c523
private def c525 : Certificate 15 105 := .bad {10,12,13}
private def c526 : Certificate 15 105 := .bad {10,12,13}
private def c527 : Certificate 15 105 := .split 13 c524 c525 c526
private def c528 : Certificate 15 105 := .bad {1,2,12}
private def c529 : Certificate 15 105 := .bad {1,2,12}
private def c530 : Certificate 15 105 := .split 12 c527 c528 c529
private def c531 : Certificate 15 105 := .split 11 c498 c499 c530
private def c532 : Certificate 15 105 := .split 7 c496 c497 c531
private def c533 : Certificate 15 105 := .split 2 c470 c495 c532
private def c534 : Certificate 15 105 := .split 10 c432 c433 c533
private def c535 : Certificate 15 105 := .split 6 c430 c431 c534
private def c536 : Certificate 15 105 := .split 3 c428 c429 c535
private def c537 : Certificate 15 105 := .split 1 c318 c427 c536
private def c538 : Certificate 15 105 := .bad {0,1,3}
private def c539 : Certificate 15 105 := .bad {0,1,3}
private def c540 : Certificate 15 105 := .bad {0,1,6}
private def c541 : Certificate 15 105 := .bad {0,1,10}
private def c542 : Certificate 15 105 := .bad {0,2,7}
private def c543 : Certificate 15 105 := .bad {0,2,11}
private def c544 : Certificate 15 105 := .leaf 54
private def c545 : Certificate 15 105 := .bad {6,8,14}
private def c546 : Certificate 15 105 := .bad {6,8,14}
private def c547 : Certificate 15 105 := .split 14 c544 c545 c546
private def c548 : Certificate 15 105 := .bad {1,8,12}
private def c549 : Certificate 15 105 := .bad {1,8,12}
private def c550 : Certificate 15 105 := .split 12 c547 c548 c549
private def c551 : Certificate 15 105 := .bad {1,8,12}
private def c552 : Certificate 15 105 := .bad {6,8,14}
private def c553 : Certificate 15 105 := .bad {6,8,14}
private def c554 : Certificate 15 105 := .leaf 81
private def c555 : Certificate 15 105 := .split 14 c552 c553 c554
private def c556 : Certificate 15 105 := .bad {1,8,12}
private def c557 : Certificate 15 105 := .split 12 c551 c555 c556
private def c558 : Certificate 15 105 := .bad {1,8,12}
private def c559 : Certificate 15 105 := .bad {1,8,12}
private def c560 : Certificate 15 105 := .bad {6,8,14}
private def c561 : Certificate 15 105 := .leaf 30
private def c562 : Certificate 15 105 := .bad {6,8,14}
private def c563 : Certificate 15 105 := .split 14 c560 c561 c562
private def c564 : Certificate 15 105 := .split 12 c558 c559 c563
private def c565 : Certificate 15 105 := .split 8 c550 c557 c564
private def c566 : Certificate 15 105 := .bad {3,5,13}
private def c567 : Certificate 15 105 := .bad {3,5,13}
private def c568 : Certificate 15 105 := .split 13 c565 c566 c567
private def c569 : Certificate 15 105 := .bad {0,2,11}
private def c570 : Certificate 15 105 := .split 11 c543 c568 c569
private def c571 : Certificate 15 105 := .bad {3,5,9}
private def c572 : Certificate 15 105 := .bad {3,5,9}
private def c573 : Certificate 15 105 := .split 9 c570 c571 c572
private def c574 : Certificate 15 105 := .bad {0,2,7}
private def c575 : Certificate 15 105 := .split 7 c542 c573 c574
private def c576 : Certificate 15 105 := .bad {1,2,5}
private def c577 : Certificate 15 105 := .bad {1,2,5}
private def c578 : Certificate 15 105 := .split 5 c575 c576 c577
private def c579 : Certificate 15 105 := .bad {1,2,5}
private def c580 : Certificate 15 105 := .bad {1,2,8}
private def c581 : Certificate 15 105 := .bad {1,2,8}
private def c582 : Certificate 15 105 := .bad {3,5,9}
private def c583 : Certificate 15 105 := .bad {1,2,12}
private def c584 : Certificate 15 105 := .bad {1,2,12}
private def c585 : Certificate 15 105 := .bad {6,7,14}
private def c586 : Certificate 15 105 := .bad {10,11,13}
private def c587 : Certificate 15 105 := .leaf 72
private def c588 : Certificate 15 105 := .bad {10,11,13}
private def c589 : Certificate 15 105 := .split 13 c586 c587 c588
private def c590 : Certificate 15 105 := .leaf 39
private def c591 : Certificate 15 105 := .bad {10,11,13}
private def c592 : Certificate 15 105 := .bad {10,11,13}
private def c593 : Certificate 15 105 := .split 13 c590 c591 c592
private def c594 : Certificate 15 105 := .bad {10,11,13}
private def c595 : Certificate 15 105 := .bad {10,11,13}
private def c596 : Certificate 15 105 := .leaf 99
private def c597 : Certificate 15 105 := .split 13 c594 c595 c596
private def c598 : Certificate 15 105 := .split 11 c589 c593 c597
private def c599 : Certificate 15 105 := .bad {6,7,14}
private def c600 : Certificate 15 105 := .split 14 c585 c598 c599
private def c601 : Certificate 15 105 := .split 12 c583 c584 c600
private def c602 : Certificate 15 105 := .bad {3,5,9}
private def c603 : Certificate 15 105 := .split 9 c582 c601 c602
private def c604 : Certificate 15 105 := .split 8 c580 c581 c603
private def c605 : Certificate 15 105 := .bad {0,2,7}
private def c606 : Certificate 15 105 := .bad {0,2,7}
private def c607 : Certificate 15 105 := .split 7 c604 c605 c606
private def c608 : Certificate 15 105 := .bad {1,2,5}
private def c609 : Certificate 15 105 := .split 5 c579 c607 c608
private def c610 : Certificate 15 105 := .bad {1,2,5}
private def c611 : Certificate 15 105 := .bad {1,2,5}
private def c612 : Certificate 15 105 := .bad {0,2,7}
private def c613 : Certificate 15 105 := .bad {0,2,7}
private def c614 : Certificate 15 105 := .bad {1,2,8}
private def c615 : Certificate 15 105 := .bad {1,2,8}
private def c616 : Certificate 15 105 := .bad {3,5,9}
private def c617 : Certificate 15 105 := .bad {3,5,9}
private def c618 : Certificate 15 105 := .bad {0,2,11}
private def c619 : Certificate 15 105 := .bad {1,2,12}
private def c620 : Certificate 15 105 := .bad {1,2,12}
private def c621 : Certificate 15 105 := .bad {6,7,14}
private def c622 : Certificate 15 105 := .leaf 4
private def c623 : Certificate 15 105 := .bad {6,7,14}
private def c624 : Certificate 15 105 := .split 14 c621 c622 c623
private def c625 : Certificate 15 105 := .bad {3,5,13}
private def c626 : Certificate 15 105 := .bad {3,5,13}
private def c627 : Certificate 15 105 := .split 13 c624 c625 c626
private def c628 : Certificate 15 105 := .split 12 c619 c620 c627
private def c629 : Certificate 15 105 := .bad {0,2,11}
private def c630 : Certificate 15 105 := .split 11 c618 c628 c629
private def c631 : Certificate 15 105 := .split 9 c616 c617 c630
private def c632 : Certificate 15 105 := .split 8 c614 c615 c631
private def c633 : Certificate 15 105 := .split 7 c612 c613 c632
private def c634 : Certificate 15 105 := .split 5 c610 c611 c633
private def c635 : Certificate 15 105 := .split 2 c578 c609 c634
private def c636 : Certificate 15 105 := .bad {0,1,10}
private def c637 : Certificate 15 105 := .split 10 c541 c635 c636
private def c638 : Certificate 15 105 := .bad {0,1,6}
private def c639 : Certificate 15 105 := .split 6 c540 c637 c638
private def c640 : Certificate 15 105 := .split 3 c538 c539 c639
private def c641 : Certificate 15 105 := .bad {1,2,5}
private def c642 : Certificate 15 105 := .bad {1,2,5}
private def c643 : Certificate 15 105 := .bad {0,2,7}
private def c644 : Certificate 15 105 := .bad {1,2,8}
private def c645 : Certificate 15 105 := .bad {6,7,9}
private def c646 : Certificate 15 105 := .bad {6,7,9}
private def c647 : Certificate 15 105 := .bad {0,2,11}
private def c648 : Certificate 15 105 := .bad {1,2,12}
private def c649 : Certificate 15 105 := .bad {6,7,14}
private def c650 : Certificate 15 105 := .bad {6,7,14}
private def c651 : Certificate 15 105 := .bad {3,5,13}
private def c652 : Certificate 15 105 := .bad {3,5,13}
private def c653 : Certificate 15 105 := .leaf 75
private def c654 : Certificate 15 105 := .split 13 c651 c652 c653
private def c655 : Certificate 15 105 := .bad {0,3,10}
private def c656 : Certificate 15 105 := .bad {0,3,10}
private def c657 : Certificate 15 105 := .split 10 c654 c655 c656
private def c658 : Certificate 15 105 := .bad {0,3,10}
private def c659 : Certificate 15 105 := .bad {0,3,10}
private def c660 : Certificate 15 105 := .bad {3,5,13}
private def c661 : Certificate 15 105 := .leaf 77
private def c662 : Certificate 15 105 := .bad {3,5,13}
private def c663 : Certificate 15 105 := .split 13 c660 c661 c662
private def c664 : Certificate 15 105 := .split 10 c658 c659 c663
private def c665 : Certificate 15 105 := .bad {0,3,10}
private def c666 : Certificate 15 105 := .leaf 76
private def c667 : Certificate 15 105 := .bad {3,5,13}
private def c668 : Certificate 15 105 := .bad {3,5,13}
private def c669 : Certificate 15 105 := .split 13 c666 c667 c668
private def c670 : Certificate 15 105 := .bad {0,3,10}
private def c671 : Certificate 15 105 := .split 10 c665 c669 c670
private def c672 : Certificate 15 105 := .split 3 c657 c664 c671
private def c673 : Certificate 15 105 := .split 14 c649 c650 c672
private def c674 : Certificate 15 105 := .bad {1,2,12}
private def c675 : Certificate 15 105 := .split 12 c648 c673 c674
private def c676 : Certificate 15 105 := .bad {0,2,11}
private def c677 : Certificate 15 105 := .split 11 c647 c675 c676
private def c678 : Certificate 15 105 := .split 9 c645 c646 c677
private def c679 : Certificate 15 105 := .bad {1,2,8}
private def c680 : Certificate 15 105 := .split 8 c644 c678 c679
private def c681 : Certificate 15 105 := .bad {0,2,7}
private def c682 : Certificate 15 105 := .split 7 c643 c680 c681
private def c683 : Certificate 15 105 := .split 5 c641 c642 c682
private def c684 : Certificate 15 105 := .leaf 53
private def c685 : Certificate 15 105 := .bad {6,9,14}
private def c686 : Certificate 15 105 := .bad {6,9,14}
private def c687 : Certificate 15 105 := .split 14 c684 c685 c686
private def c688 : Certificate 15 105 := .bad {3,9,13}
private def c689 : Certificate 15 105 := .bad {3,9,13}
private def c690 : Certificate 15 105 := .split 13 c687 c688 c689
private def c691 : Certificate 15 105 := .bad {3,9,13}
private def c692 : Certificate 15 105 := .bad {6,9,14}
private def c693 : Certificate 15 105 := .leaf 68
private def c694 : Certificate 15 105 := .bad {6,9,14}
private def c695 : Certificate 15 105 := .split 14 c692 c693 c694
private def c696 : Certificate 15 105 := .bad {3,9,13}
private def c697 : Certificate 15 105 := .split 13 c691 c695 c696
private def c698 : Certificate 15 105 := .bad {3,9,13}
private def c699 : Certificate 15 105 := .bad {3,9,13}
private def c700 : Certificate 15 105 := .bad {6,9,14}
private def c701 : Certificate 15 105 := .bad {6,9,14}
private def c702 : Certificate 15 105 := .leaf 29
private def c703 : Certificate 15 105 := .split 14 c700 c701 c702
private def c704 : Certificate 15 105 := .split 13 c698 c699 c703
private def c705 : Certificate 15 105 := .split 9 c690 c697 c704
private def c706 : Certificate 15 105 := .bad {10,11,12}
private def c707 : Certificate 15 105 := .bad {10,11,12}
private def c708 : Certificate 15 105 := .split 11 c705 c706 c707
private def c709 : Certificate 15 105 := .bad {1,5,12}
private def c710 : Certificate 15 105 := .bad {1,5,12}
private def c711 : Certificate 15 105 := .split 12 c708 c709 c710
private def c712 : Certificate 15 105 := .bad {3,5,9}
private def c713 : Certificate 15 105 := .bad {3,5,9}
private def c714 : Certificate 15 105 := .bad {1,5,12}
private def c715 : Certificate 15 105 := .bad {1,5,12}
private def c716 : Certificate 15 105 := .bad {10,11,12}
private def c717 : Certificate 15 105 := .bad {10,11,12}
private def c718 : Certificate 15 105 := .bad {3,5,13}
private def c719 : Certificate 15 105 := .bad {3,5,13}
private def c720 : Certificate 15 105 := .bad {6,9,14}
private def c721 : Certificate 15 105 := .bad {6,9,14}
private def c722 : Certificate 15 105 := .leaf 93
private def c723 : Certificate 15 105 := .split 14 c720 c721 c722
private def c724 : Certificate 15 105 := .split 13 c718 c719 c723
private def c725 : Certificate 15 105 := .split 11 c716 c717 c724
private def c726 : Certificate 15 105 := .split 12 c714 c715 c725
private def c727 : Certificate 15 105 := .split 9 c712 c713 c726
private def c728 : Certificate 15 105 := .bad {3,5,9}
private def c729 : Certificate 15 105 := .bad {3,5,9}
private def c730 : Certificate 15 105 := .bad {1,5,12}
private def c731 : Certificate 15 105 := .bad {10,11,12}
private def c732 : Certificate 15 105 := .bad {3,5,13}
private def c733 : Certificate 15 105 := .bad {3,5,13}
private def c734 : Certificate 15 105 := .bad {6,9,14}
private def c735 : Certificate 15 105 := .bad {6,9,14}
private def c736 : Certificate 15 105 := .leaf 18
private def c737 : Certificate 15 105 := .split 14 c734 c735 c736
private def c738 : Certificate 15 105 := .split 13 c732 c733 c737
private def c739 : Certificate 15 105 := .bad {10,11,12}
private def c740 : Certificate 15 105 := .split 11 c731 c738 c739
private def c741 : Certificate 15 105 := .bad {1,5,12}
private def c742 : Certificate 15 105 := .split 12 c730 c740 c741
private def c743 : Certificate 15 105 := .split 9 c728 c729 c742
private def c744 : Certificate 15 105 := .split 5 c711 c727 c743
private def c745 : Certificate 15 105 := .bad {0,3,10}
private def c746 : Certificate 15 105 := .bad {0,3,10}
private def c747 : Certificate 15 105 := .split 10 c744 c745 c746
private def c748 : Certificate 15 105 := .bad {0,3,10}
private def c749 : Certificate 15 105 := .bad {0,3,10}
private def c750 : Certificate 15 105 := .bad {10,11,12}
private def c751 : Certificate 15 105 := .bad {10,11,12}
private def c752 : Certificate 15 105 := .leaf 58
private def c753 : Certificate 15 105 := .bad {6,9,14}
private def c754 : Certificate 15 105 := .bad {6,9,14}
private def c755 : Certificate 15 105 := .split 14 c752 c753 c754
private def c756 : Certificate 15 105 := .bad {3,5,13}
private def c757 : Certificate 15 105 := .bad {3,5,13}
private def c758 : Certificate 15 105 := .split 13 c755 c756 c757
private def c759 : Certificate 15 105 := .split 11 c750 c751 c758
private def c760 : Certificate 15 105 := .bad {1,5,12}
private def c761 : Certificate 15 105 := .bad {1,5,12}
private def c762 : Certificate 15 105 := .split 12 c759 c760 c761
private def c763 : Certificate 15 105 := .bad {3,5,9}
private def c764 : Certificate 15 105 := .bad {3,5,9}
private def c765 : Certificate 15 105 := .split 9 c762 c763 c764
private def c766 : Certificate 15 105 := .bad {1,5,12}
private def c767 : Certificate 15 105 := .bad {1,5,12}
private def c768 : Certificate 15 105 := .bad {10,11,12}
private def c769 : Certificate 15 105 := .bad {10,11,12}
private def c770 : Certificate 15 105 := .bad {3,5,13}
private def c771 : Certificate 15 105 := .bad {3,5,13}
private def c772 : Certificate 15 105 := .leaf 97
private def c773 : Certificate 15 105 := .bad {6,9,14}
private def c774 : Certificate 15 105 := .bad {6,9,14}
private def c775 : Certificate 15 105 := .split 14 c772 c773 c774
private def c776 : Certificate 15 105 := .split 13 c770 c771 c775
private def c777 : Certificate 15 105 := .split 11 c768 c769 c776
private def c778 : Certificate 15 105 := .split 12 c766 c767 c777
private def c779 : Certificate 15 105 := .bad {3,5,9}
private def c780 : Certificate 15 105 := .bad {3,5,9}
private def c781 : Certificate 15 105 := .split 9 c778 c779 c780
private def c782 : Certificate 15 105 := .bad {1,5,12}
private def c783 : Certificate 15 105 := .bad {3,5,13}
private def c784 : Certificate 15 105 := .bad {10,11,14}
private def c785 : Certificate 15 105 := .bad {10,11,14}
private def c786 : Certificate 15 105 := .leaf 37
private def c787 : Certificate 15 105 := .split 11 c784 c785 c786
private def c788 : Certificate 15 105 := .bad {6,9,14}
private def c789 : Certificate 15 105 := .bad {6,9,14}
private def c790 : Certificate 15 105 := .split 14 c787 c788 c789
private def c791 : Certificate 15 105 := .bad {6,9,14}
private def c792 : Certificate 15 105 := .leaf 64
private def c793 : Certificate 15 105 := .bad {10,11,14}
private def c794 : Certificate 15 105 := .bad {10,11,14}
private def c795 : Certificate 15 105 := .split 11 c792 c793 c794
private def c796 : Certificate 15 105 := .bad {6,9,14}
private def c797 : Certificate 15 105 := .split 14 c791 c795 c796
private def c798 : Certificate 15 105 := .bad {6,9,14}
private def c799 : Certificate 15 105 := .bad {6,9,14}
private def c800 : Certificate 15 105 := .bad {10,11,14}
private def c801 : Certificate 15 105 := .leaf 20
private def c802 : Certificate 15 105 := .bad {10,11,14}
private def c803 : Certificate 15 105 := .split 11 c800 c801 c802
private def c804 : Certificate 15 105 := .split 14 c798 c799 c803
private def c805 : Certificate 15 105 := .split 9 c790 c797 c804
private def c806 : Certificate 15 105 := .bad {3,5,13}
private def c807 : Certificate 15 105 := .split 13 c783 c805 c806
private def c808 : Certificate 15 105 := .bad {1,5,12}
private def c809 : Certificate 15 105 := .split 12 c782 c807 c808
private def c810 : Certificate 15 105 := .split 5 c765 c781 c809
private def c811 : Certificate 15 105 := .split 10 c748 c749 c810
private def c812 : Certificate 15 105 := .bad {0,3,10}
private def c813 : Certificate 15 105 := .bad {10,11,12}
private def c814 : Certificate 15 105 := .leaf 49
private def c815 : Certificate 15 105 := .bad {6,9,14}
private def c816 : Certificate 15 105 := .bad {6,9,14}
private def c817 : Certificate 15 105 := .split 14 c814 c815 c816
private def c818 : Certificate 15 105 := .bad {3,5,13}
private def c819 : Certificate 15 105 := .bad {3,5,13}
private def c820 : Certificate 15 105 := .split 13 c817 c818 c819
private def c821 : Certificate 15 105 := .bad {10,11,12}
private def c822 : Certificate 15 105 := .split 11 c813 c820 c821
private def c823 : Certificate 15 105 := .bad {1,5,12}
private def c824 : Certificate 15 105 := .bad {1,5,12}
private def c825 : Certificate 15 105 := .split 12 c822 c823 c824
private def c826 : Certificate 15 105 := .bad {3,5,9}
private def c827 : Certificate 15 105 := .bad {3,5,9}
private def c828 : Certificate 15 105 := .split 9 c825 c826 c827
private def c829 : Certificate 15 105 := .bad {3,5,9}
private def c830 : Certificate 15 105 := .bad {1,5,12}
private def c831 : Certificate 15 105 := .bad {1,5,12}
private def c832 : Certificate 15 105 := .bad {6,9,14}
private def c833 : Certificate 15 105 := .bad {10,11,13}
private def c834 : Certificate 15 105 := .leaf 73
private def c835 : Certificate 15 105 := .bad {10,11,13}
private def c836 : Certificate 15 105 := .split 13 c833 c834 c835
private def c837 : Certificate 15 105 := .leaf 40
private def c838 : Certificate 15 105 := .bad {10,11,13}
private def c839 : Certificate 15 105 := .bad {10,11,13}
private def c840 : Certificate 15 105 := .split 13 c837 c838 c839
private def c841 : Certificate 15 105 := .bad {10,11,13}
private def c842 : Certificate 15 105 := .bad {10,11,13}
private def c843 : Certificate 15 105 := .leaf 100
private def c844 : Certificate 15 105 := .split 13 c841 c842 c843
private def c845 : Certificate 15 105 := .split 11 c836 c840 c844
private def c846 : Certificate 15 105 := .bad {6,9,14}
private def c847 : Certificate 15 105 := .split 14 c832 c845 c846
private def c848 : Certificate 15 105 := .split 12 c830 c831 c847
private def c849 : Certificate 15 105 := .bad {3,5,9}
private def c850 : Certificate 15 105 := .split 9 c829 c848 c849
private def c851 : Certificate 15 105 := .bad {3,5,9}
private def c852 : Certificate 15 105 := .bad {3,5,9}
private def c853 : Certificate 15 105 := .bad {1,5,12}
private def c854 : Certificate 15 105 := .bad {10,11,12}
private def c855 : Certificate 15 105 := .bad {6,9,14}
private def c856 : Certificate 15 105 := .bad {6,9,14}
private def c857 : Certificate 15 105 := .leaf 19
private def c858 : Certificate 15 105 := .split 14 c855 c856 c857
private def c859 : Certificate 15 105 := .bad {3,5,13}
private def c860 : Certificate 15 105 := .bad {3,5,13}
private def c861 : Certificate 15 105 := .split 13 c858 c859 c860
private def c862 : Certificate 15 105 := .bad {10,11,12}
private def c863 : Certificate 15 105 := .split 11 c854 c861 c862
private def c864 : Certificate 15 105 := .bad {1,5,12}
private def c865 : Certificate 15 105 := .split 12 c853 c863 c864
private def c866 : Certificate 15 105 := .split 9 c851 c852 c865
private def c867 : Certificate 15 105 := .split 5 c828 c850 c866
private def c868 : Certificate 15 105 := .bad {0,3,10}
private def c869 : Certificate 15 105 := .split 10 c812 c867 c868
private def c870 : Certificate 15 105 := .split 3 c747 c811 c869
private def c871 : Certificate 15 105 := .bad {1,2,8}
private def c872 : Certificate 15 105 := .bad {1,2,8}
private def c873 : Certificate 15 105 := .split 8 c870 c871 c872
private def c874 : Certificate 15 105 := .bad {0,2,7}
private def c875 : Certificate 15 105 := .bad {0,2,7}
private def c876 : Certificate 15 105 := .split 7 c873 c874 c875
private def c877 : Certificate 15 105 := .bad {1,2,5}
private def c878 : Certificate 15 105 := .bad {1,2,5}
private def c879 : Certificate 15 105 := .bad {0,2,7}
private def c880 : Certificate 15 105 := .bad {0,2,7}
private def c881 : Certificate 15 105 := .bad {1,2,8}
private def c882 : Certificate 15 105 := .bad {1,2,8}
private def c883 : Certificate 15 105 := .bad {6,7,9}
private def c884 : Certificate 15 105 := .bad {6,7,9}
private def c885 : Certificate 15 105 := .bad {0,2,11}
private def c886 : Certificate 15 105 := .bad {1,2,12}
private def c887 : Certificate 15 105 := .bad {6,7,14}
private def c888 : Certificate 15 105 := .bad {6,7,14}
private def c889 : Certificate 15 105 := .bad {3,5,13}
private def c890 : Certificate 15 105 := .bad {3,5,13}
private def c891 : Certificate 15 105 := .leaf 12
private def c892 : Certificate 15 105 := .split 13 c889 c890 c891
private def c893 : Certificate 15 105 := .bad {0,3,10}
private def c894 : Certificate 15 105 := .bad {0,3,10}
private def c895 : Certificate 15 105 := .split 10 c892 c893 c894
private def c896 : Certificate 15 105 := .bad {0,3,10}
private def c897 : Certificate 15 105 := .bad {0,3,10}
private def c898 : Certificate 15 105 := .bad {3,5,13}
private def c899 : Certificate 15 105 := .leaf 14
private def c900 : Certificate 15 105 := .bad {3,5,13}
private def c901 : Certificate 15 105 := .split 13 c898 c899 c900
private def c902 : Certificate 15 105 := .split 10 c896 c897 c901
private def c903 : Certificate 15 105 := .bad {0,3,10}
private def c904 : Certificate 15 105 := .leaf 13
private def c905 : Certificate 15 105 := .bad {3,5,13}
private def c906 : Certificate 15 105 := .bad {3,5,13}
private def c907 : Certificate 15 105 := .split 13 c904 c905 c906
private def c908 : Certificate 15 105 := .bad {0,3,10}
private def c909 : Certificate 15 105 := .split 10 c903 c907 c908
private def c910 : Certificate 15 105 := .split 3 c895 c902 c909
private def c911 : Certificate 15 105 := .split 14 c887 c888 c910
private def c912 : Certificate 15 105 := .bad {1,2,12}
private def c913 : Certificate 15 105 := .split 12 c886 c911 c912
private def c914 : Certificate 15 105 := .bad {0,2,11}
private def c915 : Certificate 15 105 := .split 11 c885 c913 c914
private def c916 : Certificate 15 105 := .split 9 c883 c884 c915
private def c917 : Certificate 15 105 := .split 8 c881 c882 c916
private def c918 : Certificate 15 105 := .split 7 c879 c880 c917
private def c919 : Certificate 15 105 := .split 5 c877 c878 c918
private def c920 : Certificate 15 105 := .split 2 c683 c876 c919
private def c921 : Certificate 15 105 := .bad {0,1,6}
private def c922 : Certificate 15 105 := .bad {0,1,6}
private def c923 : Certificate 15 105 := .split 6 c920 c921 c922
private def c924 : Certificate 15 105 := .bad {0,1,3}
private def c925 : Certificate 15 105 := .bad {0,1,3}
private def c926 : Certificate 15 105 := .bad {0,1,6}
private def c927 : Certificate 15 105 := .bad {0,1,6}
private def c928 : Certificate 15 105 := .bad {0,1,10}
private def c929 : Certificate 15 105 := .bad {1,2,5}
private def c930 : Certificate 15 105 := .bad {0,2,7}
private def c931 : Certificate 15 105 := .bad {1,2,8}
private def c932 : Certificate 15 105 := .bad {3,5,9}
private def c933 : Certificate 15 105 := .bad {0,2,11}
private def c934 : Certificate 15 105 := .bad {1,2,12}
private def c935 : Certificate 15 105 := .bad {6,7,14}
private def c936 : Certificate 15 105 := .bad {6,7,14}
private def c937 : Certificate 15 105 := .leaf 80
private def c938 : Certificate 15 105 := .split 14 c935 c936 c937
private def c939 : Certificate 15 105 := .bad {10,11,13}
private def c940 : Certificate 15 105 := .bad {10,11,13}
private def c941 : Certificate 15 105 := .split 13 c938 c939 c940
private def c942 : Certificate 15 105 := .bad {1,2,12}
private def c943 : Certificate 15 105 := .split 12 c934 c941 c942
private def c944 : Certificate 15 105 := .bad {0,2,11}
private def c945 : Certificate 15 105 := .split 11 c933 c943 c944
private def c946 : Certificate 15 105 := .bad {3,5,9}
private def c947 : Certificate 15 105 := .split 9 c932 c945 c946
private def c948 : Certificate 15 105 := .bad {1,2,8}
private def c949 : Certificate 15 105 := .split 8 c931 c947 c948
private def c950 : Certificate 15 105 := .bad {0,2,7}
private def c951 : Certificate 15 105 := .split 7 c930 c949 c950
private def c952 : Certificate 15 105 := .bad {1,2,5}
private def c953 : Certificate 15 105 := .split 5 c929 c951 c952
private def c954 : Certificate 15 105 := .bad {1,2,5}
private def c955 : Certificate 15 105 := .bad {1,2,8}
private def c956 : Certificate 15 105 := .bad {3,5,9}
private def c957 : Certificate 15 105 := .bad {1,2,12}
private def c958 : Certificate 15 105 := .bad {1,2,12}
private def c959 : Certificate 15 105 := .bad {6,7,14}
private def c960 : Certificate 15 105 := .bad {10,11,13}
private def c961 : Certificate 15 105 := .leaf 74
private def c962 : Certificate 15 105 := .bad {10,11,13}
private def c963 : Certificate 15 105 := .split 13 c960 c961 c962
private def c964 : Certificate 15 105 := .leaf 41
private def c965 : Certificate 15 105 := .bad {10,11,13}
private def c966 : Certificate 15 105 := .bad {10,11,13}
private def c967 : Certificate 15 105 := .split 13 c964 c965 c966
private def c968 : Certificate 15 105 := .bad {10,11,13}
private def c969 : Certificate 15 105 := .bad {10,11,13}
private def c970 : Certificate 15 105 := .leaf 101
private def c971 : Certificate 15 105 := .split 13 c968 c969 c970
private def c972 : Certificate 15 105 := .split 11 c963 c967 c971
private def c973 : Certificate 15 105 := .bad {6,7,14}
private def c974 : Certificate 15 105 := .split 14 c959 c972 c973
private def c975 : Certificate 15 105 := .split 12 c957 c958 c974
private def c976 : Certificate 15 105 := .bad {3,5,9}
private def c977 : Certificate 15 105 := .split 9 c956 c975 c976
private def c978 : Certificate 15 105 := .bad {1,2,8}
private def c979 : Certificate 15 105 := .split 8 c955 c977 c978
private def c980 : Certificate 15 105 := .bad {0,2,7}
private def c981 : Certificate 15 105 := .bad {0,2,7}
private def c982 : Certificate 15 105 := .split 7 c979 c980 c981
private def c983 : Certificate 15 105 := .bad {1,2,5}
private def c984 : Certificate 15 105 := .split 5 c954 c982 c983
private def c985 : Certificate 15 105 := .bad {0,2,7}
private def c986 : Certificate 15 105 := .bad {0,2,7}
private def c987 : Certificate 15 105 := .bad {0,2,11}
private def c988 : Certificate 15 105 := .leaf 47
private def c989 : Certificate 15 105 := .bad {3,5,9}
private def c990 : Certificate 15 105 := .bad {3,5,9}
private def c991 : Certificate 15 105 := .split 9 c988 c989 c990
private def c992 : Certificate 15 105 := .bad {1,5,8}
private def c993 : Certificate 15 105 := .bad {1,5,8}
private def c994 : Certificate 15 105 := .split 8 c991 c992 c993
private def c995 : Certificate 15 105 := .bad {1,5,8}
private def c996 : Certificate 15 105 := .bad {3,5,9}
private def c997 : Certificate 15 105 := .leaf 26
private def c998 : Certificate 15 105 := .bad {3,5,9}
private def c999 : Certificate 15 105 := .split 9 c996 c997 c998
private def c1000 : Certificate 15 105 := .bad {1,5,8}
private def c1001 : Certificate 15 105 := .split 8 c995 c999 c1000
private def c1002 : Certificate 15 105 := .bad {1,5,8}
private def c1003 : Certificate 15 105 := .bad {1,5,8}
private def c1004 : Certificate 15 105 := .bad {3,5,9}
private def c1005 : Certificate 15 105 := .bad {3,5,9}
private def c1006 : Certificate 15 105 := .leaf 8
private def c1007 : Certificate 15 105 := .split 9 c1004 c1005 c1006
private def c1008 : Certificate 15 105 := .split 8 c1002 c1003 c1007
private def c1009 : Certificate 15 105 := .split 5 c994 c1001 c1008
private def c1010 : Certificate 15 105 := .bad {6,7,14}
private def c1011 : Certificate 15 105 := .bad {6,7,14}
private def c1012 : Certificate 15 105 := .split 14 c1009 c1010 c1011
private def c1013 : Certificate 15 105 := .bad {10,11,13}
private def c1014 : Certificate 15 105 := .bad {10,11,13}
private def c1015 : Certificate 15 105 := .split 13 c1012 c1013 c1014
private def c1016 : Certificate 15 105 := .bad {1,2,12}
private def c1017 : Certificate 15 105 := .bad {1,2,12}
private def c1018 : Certificate 15 105 := .split 12 c1015 c1016 c1017
private def c1019 : Certificate 15 105 := .bad {0,2,11}
private def c1020 : Certificate 15 105 := .split 11 c987 c1018 c1019
private def c1021 : Certificate 15 105 := .split 7 c985 c986 c1020
private def c1022 : Certificate 15 105 := .split 2 c953 c984 c1021
private def c1023 : Certificate 15 105 := .bad {0,1,10}
private def c1024 : Certificate 15 105 := .split 10 c928 c1022 c1023
private def c1025 : Certificate 15 105 := .split 6 c926 c927 c1024
private def c1026 : Certificate 15 105 := .split 3 c924 c925 c1025
private def c1027 : Certificate 15 105 := .split 1 c640 c923 c1026
private def c1028 : Certificate 15 105 := .bad {0,1,3}
private def c1029 : Certificate 15 105 := .bad {0,1,6}
private def c1030 : Certificate 15 105 := .bad {0,1,10}
private def c1031 : Certificate 15 105 := .bad {0,2,7}
private def c1032 : Certificate 15 105 := .bad {0,2,11}
private def c1033 : Certificate 15 105 := .leaf 56
private def c1034 : Certificate 15 105 := .bad {6,8,14}
private def c1035 : Certificate 15 105 := .bad {6,8,14}
private def c1036 : Certificate 15 105 := .split 14 c1033 c1034 c1035
private def c1037 : Certificate 15 105 := .bad {1,8,12}
private def c1038 : Certificate 15 105 := .bad {1,8,12}
private def c1039 : Certificate 15 105 := .split 12 c1036 c1037 c1038
private def c1040 : Certificate 15 105 := .bad {1,8,12}
private def c1041 : Certificate 15 105 := .bad {6,8,14}
private def c1042 : Certificate 15 105 := .bad {6,8,14}
private def c1043 : Certificate 15 105 := .leaf 83
private def c1044 : Certificate 15 105 := .split 14 c1041 c1042 c1043
private def c1045 : Certificate 15 105 := .bad {1,8,12}
private def c1046 : Certificate 15 105 := .split 12 c1040 c1044 c1045
private def c1047 : Certificate 15 105 := .bad {1,8,12}
private def c1048 : Certificate 15 105 := .bad {1,8,12}
private def c1049 : Certificate 15 105 := .bad {6,8,14}
private def c1050 : Certificate 15 105 := .leaf 32
private def c1051 : Certificate 15 105 := .bad {6,8,14}
private def c1052 : Certificate 15 105 := .split 14 c1049 c1050 c1051
private def c1053 : Certificate 15 105 := .split 12 c1047 c1048 c1052
private def c1054 : Certificate 15 105 := .split 8 c1039 c1046 c1053
private def c1055 : Certificate 15 105 := .bad {3,5,13}
private def c1056 : Certificate 15 105 := .bad {3,5,13}
private def c1057 : Certificate 15 105 := .split 13 c1054 c1055 c1056
private def c1058 : Certificate 15 105 := .bad {0,2,11}
private def c1059 : Certificate 15 105 := .split 11 c1032 c1057 c1058
private def c1060 : Certificate 15 105 := .bad {3,5,9}
private def c1061 : Certificate 15 105 := .bad {3,5,9}
private def c1062 : Certificate 15 105 := .split 9 c1059 c1060 c1061
private def c1063 : Certificate 15 105 := .bad {0,2,7}
private def c1064 : Certificate 15 105 := .split 7 c1031 c1062 c1063
private def c1065 : Certificate 15 105 := .bad {1,2,5}
private def c1066 : Certificate 15 105 := .bad {1,2,5}
private def c1067 : Certificate 15 105 := .split 5 c1064 c1065 c1066
private def c1068 : Certificate 15 105 := .bad {1,2,5}
private def c1069 : Certificate 15 105 := .bad {0,2,7}
private def c1070 : Certificate 15 105 := .bad {1,2,8}
private def c1071 : Certificate 15 105 := .bad {1,2,8}
private def c1072 : Certificate 15 105 := .bad {0,2,11}
private def c1073 : Certificate 15 105 := .bad {0,2,11}
private def c1074 : Certificate 15 105 := .bad {1,2,12}
private def c1075 : Certificate 15 105 := .bad {1,2,12}
private def c1076 : Certificate 15 105 := .bad {3,5,13}
private def c1077 : Certificate 15 105 := .bad {3,5,13}
private def c1078 : Certificate 15 105 := .bad {6,8,14}
private def c1079 : Certificate 15 105 := .leaf 94
private def c1080 : Certificate 15 105 := .bad {6,8,14}
private def c1081 : Certificate 15 105 := .split 14 c1078 c1079 c1080
private def c1082 : Certificate 15 105 := .split 13 c1076 c1077 c1081
private def c1083 : Certificate 15 105 := .split 12 c1074 c1075 c1082
private def c1084 : Certificate 15 105 := .split 11 c1072 c1073 c1083
private def c1085 : Certificate 15 105 := .bad {3,5,9}
private def c1086 : Certificate 15 105 := .bad {3,5,9}
private def c1087 : Certificate 15 105 := .split 9 c1084 c1085 c1086
private def c1088 : Certificate 15 105 := .split 8 c1070 c1071 c1087
private def c1089 : Certificate 15 105 := .bad {0,2,7}
private def c1090 : Certificate 15 105 := .split 7 c1069 c1088 c1089
private def c1091 : Certificate 15 105 := .bad {1,2,5}
private def c1092 : Certificate 15 105 := .split 5 c1068 c1090 c1091
private def c1093 : Certificate 15 105 := .bad {1,2,5}
private def c1094 : Certificate 15 105 := .bad {1,2,5}
private def c1095 : Certificate 15 105 := .bad {1,2,8}
private def c1096 : Certificate 15 105 := .bad {1,2,8}
private def c1097 : Certificate 15 105 := .bad {1,2,12}
private def c1098 : Certificate 15 105 := .bad {1,2,12}
private def c1099 : Certificate 15 105 := .bad {3,5,13}
private def c1100 : Certificate 15 105 := .bad {6,8,14}
private def c1101 : Certificate 15 105 := .bad {6,7,9}
private def c1102 : Certificate 15 105 := .leaf 60
private def c1103 : Certificate 15 105 := .bad {6,7,9}
private def c1104 : Certificate 15 105 := .split 9 c1101 c1102 c1103
private def c1105 : Certificate 15 105 := .leaf 21
private def c1106 : Certificate 15 105 := .bad {6,7,9}
private def c1107 : Certificate 15 105 := .bad {6,7,9}
private def c1108 : Certificate 15 105 := .split 9 c1105 c1106 c1107
private def c1109 : Certificate 15 105 := .bad {6,7,9}
private def c1110 : Certificate 15 105 := .bad {6,7,9}
private def c1111 : Certificate 15 105 := .leaf 9
private def c1112 : Certificate 15 105 := .split 9 c1109 c1110 c1111
private def c1113 : Certificate 15 105 := .split 7 c1104 c1108 c1112
private def c1114 : Certificate 15 105 := .bad {6,8,14}
private def c1115 : Certificate 15 105 := .split 14 c1100 c1113 c1114
private def c1116 : Certificate 15 105 := .bad {3,5,13}
private def c1117 : Certificate 15 105 := .split 13 c1099 c1115 c1116
private def c1118 : Certificate 15 105 := .split 12 c1097 c1098 c1117
private def c1119 : Certificate 15 105 := .bad {0,2,11}
private def c1120 : Certificate 15 105 := .bad {0,2,11}
private def c1121 : Certificate 15 105 := .split 11 c1118 c1119 c1120
private def c1122 : Certificate 15 105 := .split 8 c1095 c1096 c1121
private def c1123 : Certificate 15 105 := .split 5 c1093 c1094 c1122
private def c1124 : Certificate 15 105 := .split 2 c1067 c1092 c1123
private def c1125 : Certificate 15 105 := .bad {0,1,10}
private def c1126 : Certificate 15 105 := .split 10 c1030 c1124 c1125
private def c1127 : Certificate 15 105 := .bad {0,1,6}
private def c1128 : Certificate 15 105 := .split 6 c1029 c1126 c1127
private def c1129 : Certificate 15 105 := .bad {0,1,3}
private def c1130 : Certificate 15 105 := .split 3 c1028 c1128 c1129
private def c1131 : Certificate 15 105 := .bad {0,1,3}
private def c1132 : Certificate 15 105 := .bad {0,1,6}
private def c1133 : Certificate 15 105 := .bad {0,1,10}
private def c1134 : Certificate 15 105 := .bad {0,1,10}
private def c1135 : Certificate 15 105 := .bad {1,2,5}
private def c1136 : Certificate 15 105 := .bad {1,2,5}
private def c1137 : Certificate 15 105 := .bad {0,2,7}
private def c1138 : Certificate 15 105 := .bad {1,2,8}
private def c1139 : Certificate 15 105 := .bad {0,2,11}
private def c1140 : Certificate 15 105 := .bad {1,2,12}
private def c1141 : Certificate 15 105 := .bad {3,5,13}
private def c1142 : Certificate 15 105 := .bad {6,8,14}
private def c1143 : Certificate 15 105 := .bad {6,8,14}
private def c1144 : Certificate 15 105 := .leaf 79
private def c1145 : Certificate 15 105 := .split 14 c1142 c1143 c1144
private def c1146 : Certificate 15 105 := .bad {3,5,13}
private def c1147 : Certificate 15 105 := .split 13 c1141 c1145 c1146
private def c1148 : Certificate 15 105 := .bad {1,2,12}
private def c1149 : Certificate 15 105 := .split 12 c1140 c1147 c1148
private def c1150 : Certificate 15 105 := .bad {0,2,11}
private def c1151 : Certificate 15 105 := .split 11 c1139 c1149 c1150
private def c1152 : Certificate 15 105 := .bad {6,7,9}
private def c1153 : Certificate 15 105 := .bad {6,7,9}
private def c1154 : Certificate 15 105 := .split 9 c1151 c1152 c1153
private def c1155 : Certificate 15 105 := .bad {1,2,8}
private def c1156 : Certificate 15 105 := .split 8 c1138 c1154 c1155
private def c1157 : Certificate 15 105 := .bad {0,2,7}
private def c1158 : Certificate 15 105 := .split 7 c1137 c1156 c1157
private def c1159 : Certificate 15 105 := .split 5 c1135 c1136 c1158
private def c1160 : Certificate 15 105 := .bad {0,2,7}
private def c1161 : Certificate 15 105 := .bad {0,2,11}
private def c1162 : Certificate 15 105 := .bad {0,2,11}
private def c1163 : Certificate 15 105 := .leaf 59
private def c1164 : Certificate 15 105 := .bad {3,5,13}
private def c1165 : Certificate 15 105 := .bad {3,5,13}
private def c1166 : Certificate 15 105 := .split 13 c1163 c1164 c1165
private def c1167 : Certificate 15 105 := .bad {1,5,12}
private def c1168 : Certificate 15 105 := .bad {1,5,12}
private def c1169 : Certificate 15 105 := .split 12 c1166 c1167 c1168
private def c1170 : Certificate 15 105 := .bad {1,5,12}
private def c1171 : Certificate 15 105 := .bad {1,5,12}
private def c1172 : Certificate 15 105 := .bad {3,5,13}
private def c1173 : Certificate 15 105 := .bad {3,5,13}
private def c1174 : Certificate 15 105 := .leaf 98
private def c1175 : Certificate 15 105 := .split 13 c1172 c1173 c1174
private def c1176 : Certificate 15 105 := .split 12 c1170 c1171 c1175
private def c1177 : Certificate 15 105 := .bad {1,5,12}
private def c1178 : Certificate 15 105 := .bad {3,5,13}
private def c1179 : Certificate 15 105 := .leaf 38
private def c1180 : Certificate 15 105 := .bad {3,5,13}
private def c1181 : Certificate 15 105 := .split 13 c1178 c1179 c1180
private def c1182 : Certificate 15 105 := .bad {1,5,12}
private def c1183 : Certificate 15 105 := .split 12 c1177 c1181 c1182
private def c1184 : Certificate 15 105 := .split 5 c1169 c1176 c1183
private def c1185 : Certificate 15 105 := .bad {6,8,14}
private def c1186 : Certificate 15 105 := .bad {6,8,14}
private def c1187 : Certificate 15 105 := .split 14 c1184 c1185 c1186
private def c1188 : Certificate 15 105 := .split 11 c1161 c1162 c1187
private def c1189 : Certificate 15 105 := .bad {6,7,9}
private def c1190 : Certificate 15 105 := .bad {6,7,9}
private def c1191 : Certificate 15 105 := .split 9 c1188 c1189 c1190
private def c1192 : Certificate 15 105 := .bad {1,2,8}
private def c1193 : Certificate 15 105 := .bad {1,2,8}
private def c1194 : Certificate 15 105 := .split 8 c1191 c1192 c1193
private def c1195 : Certificate 15 105 := .bad {0,2,7}
private def c1196 : Certificate 15 105 := .split 7 c1160 c1194 c1195
private def c1197 : Certificate 15 105 := .bad {1,2,5}
private def c1198 : Certificate 15 105 := .bad {1,2,5}
private def c1199 : Certificate 15 105 := .bad {1,2,8}
private def c1200 : Certificate 15 105 := .bad {1,2,8}
private def c1201 : Certificate 15 105 := .bad {1,2,12}
private def c1202 : Certificate 15 105 := .bad {3,5,13}
private def c1203 : Certificate 15 105 := .bad {6,8,14}
private def c1204 : Certificate 15 105 := .bad {6,7,9}
private def c1205 : Certificate 15 105 := .leaf 62
private def c1206 : Certificate 15 105 := .bad {6,7,9}
private def c1207 : Certificate 15 105 := .split 9 c1204 c1205 c1206
private def c1208 : Certificate 15 105 := .leaf 23
private def c1209 : Certificate 15 105 := .bad {6,7,9}
private def c1210 : Certificate 15 105 := .bad {6,7,9}
private def c1211 : Certificate 15 105 := .split 9 c1208 c1209 c1210
private def c1212 : Certificate 15 105 := .bad {6,7,9}
private def c1213 : Certificate 15 105 := .bad {6,7,9}
private def c1214 : Certificate 15 105 := .leaf 11
private def c1215 : Certificate 15 105 := .split 9 c1212 c1213 c1214
private def c1216 : Certificate 15 105 := .split 7 c1207 c1211 c1215
private def c1217 : Certificate 15 105 := .bad {6,8,14}
private def c1218 : Certificate 15 105 := .split 14 c1203 c1216 c1217
private def c1219 : Certificate 15 105 := .bad {3,5,13}
private def c1220 : Certificate 15 105 := .split 13 c1202 c1218 c1219
private def c1221 : Certificate 15 105 := .bad {1,2,12}
private def c1222 : Certificate 15 105 := .split 12 c1201 c1220 c1221
private def c1223 : Certificate 15 105 := .bad {0,2,11}
private def c1224 : Certificate 15 105 := .bad {0,2,11}
private def c1225 : Certificate 15 105 := .split 11 c1222 c1223 c1224
private def c1226 : Certificate 15 105 := .split 8 c1199 c1200 c1225
private def c1227 : Certificate 15 105 := .split 5 c1197 c1198 c1226
private def c1228 : Certificate 15 105 := .split 2 c1159 c1196 c1227
private def c1229 : Certificate 15 105 := .split 10 c1133 c1134 c1228
private def c1230 : Certificate 15 105 := .bad {0,1,6}
private def c1231 : Certificate 15 105 := .split 6 c1132 c1229 c1230
private def c1232 : Certificate 15 105 := .bad {0,1,3}
private def c1233 : Certificate 15 105 := .split 3 c1131 c1231 c1232
private def c1234 : Certificate 15 105 := .bad {1,2,5}
private def c1235 : Certificate 15 105 := .bad {0,2,7}
private def c1236 : Certificate 15 105 := .bad {1,2,8}
private def c1237 : Certificate 15 105 := .bad {0,2,11}
private def c1238 : Certificate 15 105 := .bad {1,2,12}
private def c1239 : Certificate 15 105 := .bad {10,11,13}
private def c1240 : Certificate 15 105 := .bad {10,11,13}
private def c1241 : Certificate 15 105 := .bad {7,8,14}
private def c1242 : Certificate 15 105 := .bad {7,8,14}
private def c1243 : Certificate 15 105 := .bad {3,5,9}
private def c1244 : Certificate 15 105 := .bad {3,5,9}
private def c1245 : Certificate 15 105 := .leaf 87
private def c1246 : Certificate 15 105 := .split 9 c1243 c1244 c1245
private def c1247 : Certificate 15 105 := .bad {0,3,6}
private def c1248 : Certificate 15 105 := .bad {0,3,6}
private def c1249 : Certificate 15 105 := .split 6 c1246 c1247 c1248
private def c1250 : Certificate 15 105 := .bad {0,3,6}
private def c1251 : Certificate 15 105 := .leaf 88
private def c1252 : Certificate 15 105 := .bad {3,5,9}
private def c1253 : Certificate 15 105 := .bad {3,5,9}
private def c1254 : Certificate 15 105 := .split 9 c1251 c1252 c1253
private def c1255 : Certificate 15 105 := .bad {0,3,6}
private def c1256 : Certificate 15 105 := .split 6 c1250 c1254 c1255
private def c1257 : Certificate 15 105 := .bad {0,3,6}
private def c1258 : Certificate 15 105 := .bad {0,3,6}
private def c1259 : Certificate 15 105 := .bad {3,5,9}
private def c1260 : Certificate 15 105 := .leaf 89
private def c1261 : Certificate 15 105 := .bad {3,5,9}
private def c1262 : Certificate 15 105 := .split 9 c1259 c1260 c1261
private def c1263 : Certificate 15 105 := .split 6 c1257 c1258 c1262
private def c1264 : Certificate 15 105 := .split 3 c1249 c1256 c1263
private def c1265 : Certificate 15 105 := .split 14 c1241 c1242 c1264
private def c1266 : Certificate 15 105 := .split 13 c1239 c1240 c1265
private def c1267 : Certificate 15 105 := .bad {1,2,12}
private def c1268 : Certificate 15 105 := .split 12 c1238 c1266 c1267
private def c1269 : Certificate 15 105 := .bad {0,2,11}
private def c1270 : Certificate 15 105 := .split 11 c1237 c1268 c1269
private def c1271 : Certificate 15 105 := .bad {1,2,8}
private def c1272 : Certificate 15 105 := .split 8 c1236 c1270 c1271
private def c1273 : Certificate 15 105 := .bad {0,2,7}
private def c1274 : Certificate 15 105 := .split 7 c1235 c1272 c1273
private def c1275 : Certificate 15 105 := .bad {1,2,5}
private def c1276 : Certificate 15 105 := .split 5 c1234 c1274 c1275
private def c1277 : Certificate 15 105 := .bad {1,2,5}
private def c1278 : Certificate 15 105 := .bad {0,2,7}
private def c1279 : Certificate 15 105 := .bad {1,2,8}
private def c1280 : Certificate 15 105 := .bad {0,2,11}
private def c1281 : Certificate 15 105 := .bad {0,2,11}
private def c1282 : Certificate 15 105 := .bad {1,2,12}
private def c1283 : Certificate 15 105 := .bad {1,2,12}
private def c1284 : Certificate 15 105 := .bad {10,11,13}
private def c1285 : Certificate 15 105 := .bad {10,11,13}
private def c1286 : Certificate 15 105 := .bad {7,8,14}
private def c1287 : Certificate 15 105 := .bad {7,8,14}
private def c1288 : Certificate 15 105 := .bad {3,5,9}
private def c1289 : Certificate 15 105 := .bad {3,5,9}
private def c1290 : Certificate 15 105 := .leaf 102
private def c1291 : Certificate 15 105 := .split 9 c1288 c1289 c1290
private def c1292 : Certificate 15 105 := .bad {0,3,6}
private def c1293 : Certificate 15 105 := .bad {0,3,6}
private def c1294 : Certificate 15 105 := .split 6 c1291 c1292 c1293
private def c1295 : Certificate 15 105 := .bad {0,3,6}
private def c1296 : Certificate 15 105 := .leaf 103
private def c1297 : Certificate 15 105 := .bad {3,5,9}
private def c1298 : Certificate 15 105 := .bad {3,5,9}
private def c1299 : Certificate 15 105 := .split 9 c1296 c1297 c1298
private def c1300 : Certificate 15 105 := .bad {0,3,6}
private def c1301 : Certificate 15 105 := .split 6 c1295 c1299 c1300
private def c1302 : Certificate 15 105 := .bad {0,3,6}
private def c1303 : Certificate 15 105 := .bad {0,3,6}
private def c1304 : Certificate 15 105 := .bad {3,5,9}
private def c1305 : Certificate 15 105 := .leaf 104
private def c1306 : Certificate 15 105 := .bad {3,5,9}
private def c1307 : Certificate 15 105 := .split 9 c1304 c1305 c1306
private def c1308 : Certificate 15 105 := .split 6 c1302 c1303 c1307
private def c1309 : Certificate 15 105 := .split 3 c1294 c1301 c1308
private def c1310 : Certificate 15 105 := .split 14 c1286 c1287 c1309
private def c1311 : Certificate 15 105 := .split 13 c1284 c1285 c1310
private def c1312 : Certificate 15 105 := .split 12 c1282 c1283 c1311
private def c1313 : Certificate 15 105 := .split 11 c1280 c1281 c1312
private def c1314 : Certificate 15 105 := .bad {1,2,8}
private def c1315 : Certificate 15 105 := .split 8 c1279 c1313 c1314
private def c1316 : Certificate 15 105 := .bad {0,2,7}
private def c1317 : Certificate 15 105 := .split 7 c1278 c1315 c1316
private def c1318 : Certificate 15 105 := .bad {1,2,5}
private def c1319 : Certificate 15 105 := .split 5 c1277 c1317 c1318
private def c1320 : Certificate 15 105 := .leaf 51
private def c1321 : Certificate 15 105 := .bad {6,9,14}
private def c1322 : Certificate 15 105 := .bad {6,9,14}
private def c1323 : Certificate 15 105 := .split 14 c1320 c1321 c1322
private def c1324 : Certificate 15 105 := .bad {3,9,13}
private def c1325 : Certificate 15 105 := .bad {3,9,13}
private def c1326 : Certificate 15 105 := .split 13 c1323 c1324 c1325
private def c1327 : Certificate 15 105 := .bad {3,9,13}
private def c1328 : Certificate 15 105 := .bad {6,9,14}
private def c1329 : Certificate 15 105 := .leaf 66
private def c1330 : Certificate 15 105 := .bad {6,9,14}
private def c1331 : Certificate 15 105 := .split 14 c1328 c1329 c1330
private def c1332 : Certificate 15 105 := .bad {3,9,13}
private def c1333 : Certificate 15 105 := .split 13 c1327 c1331 c1332
private def c1334 : Certificate 15 105 := .bad {3,9,13}
private def c1335 : Certificate 15 105 := .bad {3,9,13}
private def c1336 : Certificate 15 105 := .bad {6,9,14}
private def c1337 : Certificate 15 105 := .bad {6,9,14}
private def c1338 : Certificate 15 105 := .leaf 27
private def c1339 : Certificate 15 105 := .split 14 c1336 c1337 c1338
private def c1340 : Certificate 15 105 := .split 13 c1334 c1335 c1339
private def c1341 : Certificate 15 105 := .split 9 c1326 c1333 c1340
private def c1342 : Certificate 15 105 := .bad {6,7,8}
private def c1343 : Certificate 15 105 := .bad {6,7,8}
private def c1344 : Certificate 15 105 := .split 7 c1341 c1342 c1343
private def c1345 : Certificate 15 105 := .bad {1,5,8}
private def c1346 : Certificate 15 105 := .bad {1,5,8}
private def c1347 : Certificate 15 105 := .split 8 c1344 c1345 c1346
private def c1348 : Certificate 15 105 := .bad {1,5,8}
private def c1349 : Certificate 15 105 := .bad {6,7,8}
private def c1350 : Certificate 15 105 := .bad {3,5,9}
private def c1351 : Certificate 15 105 := .bad {3,5,9}
private def c1352 : Certificate 15 105 := .bad {3,5,13}
private def c1353 : Certificate 15 105 := .bad {3,5,13}
private def c1354 : Certificate 15 105 := .bad {6,7,14}
private def c1355 : Certificate 15 105 := .bad {6,7,14}
private def c1356 : Certificate 15 105 := .leaf 42
private def c1357 : Certificate 15 105 := .split 14 c1354 c1355 c1356
private def c1358 : Certificate 15 105 := .split 13 c1352 c1353 c1357
private def c1359 : Certificate 15 105 := .split 9 c1350 c1351 c1358
private def c1360 : Certificate 15 105 := .bad {6,7,8}
private def c1361 : Certificate 15 105 := .split 7 c1349 c1359 c1360
private def c1362 : Certificate 15 105 := .bad {1,5,8}
private def c1363 : Certificate 15 105 := .split 8 c1348 c1361 c1362
private def c1364 : Certificate 15 105 := .bad {1,5,8}
private def c1365 : Certificate 15 105 := .bad {1,5,8}
private def c1366 : Certificate 15 105 := .bad {6,7,8}
private def c1367 : Certificate 15 105 := .bad {6,7,8}
private def c1368 : Certificate 15 105 := .bad {3,5,9}
private def c1369 : Certificate 15 105 := .bad {3,5,9}
private def c1370 : Certificate 15 105 := .bad {3,5,13}
private def c1371 : Certificate 15 105 := .bad {3,5,13}
private def c1372 : Certificate 15 105 := .bad {6,7,14}
private def c1373 : Certificate 15 105 := .bad {6,7,14}
private def c1374 : Certificate 15 105 := .leaf 3
private def c1375 : Certificate 15 105 := .split 14 c1372 c1373 c1374
private def c1376 : Certificate 15 105 := .split 13 c1370 c1371 c1375
private def c1377 : Certificate 15 105 := .split 9 c1368 c1369 c1376
private def c1378 : Certificate 15 105 := .split 7 c1366 c1367 c1377
private def c1379 : Certificate 15 105 := .split 8 c1364 c1365 c1378
private def c1380 : Certificate 15 105 := .split 5 c1347 c1363 c1379
private def c1381 : Certificate 15 105 := .bad {0,3,6}
private def c1382 : Certificate 15 105 := .bad {0,3,6}
private def c1383 : Certificate 15 105 := .split 6 c1380 c1381 c1382
private def c1384 : Certificate 15 105 := .bad {0,3,6}
private def c1385 : Certificate 15 105 := .bad {6,7,8}
private def c1386 : Certificate 15 105 := .leaf 50
private def c1387 : Certificate 15 105 := .bad {6,8,14}
private def c1388 : Certificate 15 105 := .bad {6,8,14}
private def c1389 : Certificate 15 105 := .split 14 c1386 c1387 c1388
private def c1390 : Certificate 15 105 := .bad {3,5,13}
private def c1391 : Certificate 15 105 := .bad {3,5,13}
private def c1392 : Certificate 15 105 := .split 13 c1389 c1390 c1391
private def c1393 : Certificate 15 105 := .bad {3,5,9}
private def c1394 : Certificate 15 105 := .bad {3,5,9}
private def c1395 : Certificate 15 105 := .split 9 c1392 c1393 c1394
private def c1396 : Certificate 15 105 := .bad {6,7,8}
private def c1397 : Certificate 15 105 := .split 7 c1385 c1395 c1396
private def c1398 : Certificate 15 105 := .bad {1,5,8}
private def c1399 : Certificate 15 105 := .bad {1,5,8}
private def c1400 : Certificate 15 105 := .split 8 c1397 c1398 c1399
private def c1401 : Certificate 15 105 := .bad {1,5,8}
private def c1402 : Certificate 15 105 := .bad {6,7,8}
private def c1403 : Certificate 15 105 := .bad {3,5,13}
private def c1404 : Certificate 15 105 := .bad {3,5,13}
private def c1405 : Certificate 15 105 := .bad {6,8,14}
private def c1406 : Certificate 15 105 := .bad {6,8,14}
private def c1407 : Certificate 15 105 := .leaf 43
private def c1408 : Certificate 15 105 := .split 14 c1405 c1406 c1407
private def c1409 : Certificate 15 105 := .split 13 c1403 c1404 c1408
private def c1410 : Certificate 15 105 := .bad {3,5,9}
private def c1411 : Certificate 15 105 := .bad {3,5,9}
private def c1412 : Certificate 15 105 := .split 9 c1409 c1410 c1411
private def c1413 : Certificate 15 105 := .bad {6,7,8}
private def c1414 : Certificate 15 105 := .split 7 c1402 c1412 c1413
private def c1415 : Certificate 15 105 := .bad {1,5,8}
private def c1416 : Certificate 15 105 := .split 8 c1401 c1414 c1415
private def c1417 : Certificate 15 105 := .bad {1,5,8}
private def c1418 : Certificate 15 105 := .bad {1,5,8}
private def c1419 : Certificate 15 105 := .bad {3,5,13}
private def c1420 : Certificate 15 105 := .bad {6,8,14}
private def c1421 : Certificate 15 105 := .bad {6,7,9}
private def c1422 : Certificate 15 105 := .leaf 61
private def c1423 : Certificate 15 105 := .bad {6,7,9}
private def c1424 : Certificate 15 105 := .split 9 c1421 c1422 c1423
private def c1425 : Certificate 15 105 := .leaf 22
private def c1426 : Certificate 15 105 := .bad {6,7,9}
private def c1427 : Certificate 15 105 := .bad {6,7,9}
private def c1428 : Certificate 15 105 := .split 9 c1425 c1426 c1427
private def c1429 : Certificate 15 105 := .bad {6,7,9}
private def c1430 : Certificate 15 105 := .bad {6,7,9}
private def c1431 : Certificate 15 105 := .leaf 10
private def c1432 : Certificate 15 105 := .split 9 c1429 c1430 c1431
private def c1433 : Certificate 15 105 := .split 7 c1424 c1428 c1432
private def c1434 : Certificate 15 105 := .bad {6,8,14}
private def c1435 : Certificate 15 105 := .split 14 c1420 c1433 c1434
private def c1436 : Certificate 15 105 := .bad {3,5,13}
private def c1437 : Certificate 15 105 := .split 13 c1419 c1435 c1436
private def c1438 : Certificate 15 105 := .split 8 c1417 c1418 c1437
private def c1439 : Certificate 15 105 := .split 5 c1400 c1416 c1438
private def c1440 : Certificate 15 105 := .bad {0,3,6}
private def c1441 : Certificate 15 105 := .split 6 c1384 c1439 c1440
private def c1442 : Certificate 15 105 := .bad {0,3,6}
private def c1443 : Certificate 15 105 := .bad {0,3,6}
private def c1444 : Certificate 15 105 := .bad {6,7,8}
private def c1445 : Certificate 15 105 := .bad {6,7,8}
private def c1446 : Certificate 15 105 := .leaf 46
private def c1447 : Certificate 15 105 := .bad {6,7,14}
private def c1448 : Certificate 15 105 := .bad {6,7,14}
private def c1449 : Certificate 15 105 := .split 14 c1446 c1447 c1448
private def c1450 : Certificate 15 105 := .bad {3,5,13}
private def c1451 : Certificate 15 105 := .bad {3,5,13}
private def c1452 : Certificate 15 105 := .split 13 c1449 c1450 c1451
private def c1453 : Certificate 15 105 := .bad {3,5,9}
private def c1454 : Certificate 15 105 := .bad {3,5,9}
private def c1455 : Certificate 15 105 := .split 9 c1452 c1453 c1454
private def c1456 : Certificate 15 105 := .split 7 c1444 c1445 c1455
private def c1457 : Certificate 15 105 := .bad {1,5,8}
private def c1458 : Certificate 15 105 := .bad {1,5,8}
private def c1459 : Certificate 15 105 := .split 8 c1456 c1457 c1458
private def c1460 : Certificate 15 105 := .bad {1,5,8}
private def c1461 : Certificate 15 105 := .bad {3,5,9}
private def c1462 : Certificate 15 105 := .bad {6,7,14}
private def c1463 : Certificate 15 105 := .bad {10,13,14}
private def c1464 : Certificate 15 105 := .leaf 65
private def c1465 : Certificate 15 105 := .bad {10,13,14}
private def c1466 : Certificate 15 105 := .split 13 c1463 c1464 c1465
private def c1467 : Certificate 15 105 := .bad {6,7,14}
private def c1468 : Certificate 15 105 := .split 14 c1462 c1466 c1467
private def c1469 : Certificate 15 105 := .bad {6,7,14}
private def c1470 : Certificate 15 105 := .bad {6,7,14}
private def c1471 : Certificate 15 105 := .bad {10,13,14}
private def c1472 : Certificate 15 105 := .bad {10,13,14}
private def c1473 : Certificate 15 105 := .leaf 44
private def c1474 : Certificate 15 105 := .split 13 c1471 c1472 c1473
private def c1475 : Certificate 15 105 := .split 14 c1469 c1470 c1474
private def c1476 : Certificate 15 105 := .leaf 25
private def c1477 : Certificate 15 105 := .bad {10,13,14}
private def c1478 : Certificate 15 105 := .bad {10,13,14}
private def c1479 : Certificate 15 105 := .split 13 c1476 c1477 c1478
private def c1480 : Certificate 15 105 := .bad {6,7,14}
private def c1481 : Certificate 15 105 := .bad {6,7,14}
private def c1482 : Certificate 15 105 := .split 14 c1479 c1480 c1481
private def c1483 : Certificate 15 105 := .split 7 c1468 c1475 c1482
private def c1484 : Certificate 15 105 := .bad {3,5,9}
private def c1485 : Certificate 15 105 := .split 9 c1461 c1483 c1484
private def c1486 : Certificate 15 105 := .bad {1,5,8}
private def c1487 : Certificate 15 105 := .split 8 c1460 c1485 c1486
private def c1488 : Certificate 15 105 := .bad {1,5,8}
private def c1489 : Certificate 15 105 := .bad {1,5,8}
private def c1490 : Certificate 15 105 := .bad {6,7,8}
private def c1491 : Certificate 15 105 := .bad {6,7,8}
private def c1492 : Certificate 15 105 := .bad {3,5,9}
private def c1493 : Certificate 15 105 := .bad {3,5,9}
private def c1494 : Certificate 15 105 := .leaf 7
private def c1495 : Certificate 15 105 := .bad {6,7,14}
private def c1496 : Certificate 15 105 := .bad {6,7,14}
private def c1497 : Certificate 15 105 := .split 14 c1494 c1495 c1496
private def c1498 : Certificate 15 105 := .bad {3,5,13}
private def c1499 : Certificate 15 105 := .bad {3,5,13}
private def c1500 : Certificate 15 105 := .split 13 c1497 c1498 c1499
private def c1501 : Certificate 15 105 := .split 9 c1492 c1493 c1500
private def c1502 : Certificate 15 105 := .split 7 c1490 c1491 c1501
private def c1503 : Certificate 15 105 := .split 8 c1488 c1489 c1502
private def c1504 : Certificate 15 105 := .split 5 c1459 c1487 c1503
private def c1505 : Certificate 15 105 := .split 6 c1442 c1443 c1504
private def c1506 : Certificate 15 105 := .split 3 c1383 c1441 c1505
private def c1507 : Certificate 15 105 := .bad {1,2,12}
private def c1508 : Certificate 15 105 := .bad {1,2,12}
private def c1509 : Certificate 15 105 := .split 12 c1506 c1507 c1508
private def c1510 : Certificate 15 105 := .bad {0,2,11}
private def c1511 : Certificate 15 105 := .bad {0,2,11}
private def c1512 : Certificate 15 105 := .split 11 c1509 c1510 c1511
private def c1513 : Certificate 15 105 := .split 2 c1276 c1319 c1512
private def c1514 : Certificate 15 105 := .bad {0,1,10}
private def c1515 : Certificate 15 105 := .bad {0,1,10}
private def c1516 : Certificate 15 105 := .split 10 c1513 c1514 c1515
private def c1517 : Certificate 15 105 := .split 1 c1130 c1233 c1516
private def c1518 : Certificate 15 105 := .split 0 c537 c1027 c1517

def SixHole4Certificate : Certificate 15 105 := c1518

private def p1518 : Fin 15 → Option (Fin 3) := fun _ => none
private def p537 : Fin 15 → Option (Fin 3) := Function.update p1518 0 (some 0)
private def p318 : Fin 15 → Option (Fin 3) := Function.update p537 1 (some 0)
private def p315 : Fin 15 → Option (Fin 3) := Function.update p318 3 (some 0)
private def p228 : Fin 15 → Option (Fin 3) := Function.update p315 2 (some 0)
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

private def p271 : Fin 15 → Option (Fin 3) := Function.update p315 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked271 : checkCertificateUsing sixRows domain allow p271 c271 = true := by
  decide +kernel

private def p314 : Fin 15 → Option (Fin 3) := Function.update p315 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked314 : checkCertificateUsing sixRows domain allow p314 c314 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked315 : checkCertificateUsing sixRows domain allow p315 c315 = true := by
  change (checkCertificateUsing sixRows domain allow p228 c228 && checkCertificateUsing sixRows domain allow p271 c271 && checkCertificateUsing sixRows domain allow p314 c314) = true
  simp only [checked228, checked271, checked314] <;> rfl

private def p316 : Fin 15 → Option (Fin 3) := Function.update p318 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked316 : checkCertificateUsing sixRows domain allow p316 c316 = true := by
  decide +kernel

private def p317 : Fin 15 → Option (Fin 3) := Function.update p318 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked317 : checkCertificateUsing sixRows domain allow p317 c317 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked318 : checkCertificateUsing sixRows domain allow p318 c318 = true := by
  change (checkCertificateUsing sixRows domain allow p315 c315 && checkCertificateUsing sixRows domain allow p316 c316 && checkCertificateUsing sixRows domain allow p317 c317) = true
  simp only [checked315, checked316, checked317] <;> rfl

private def p427 : Fin 15 → Option (Fin 3) := Function.update p537 1 (some 1)
private def p319 : Fin 15 → Option (Fin 3) := Function.update p427 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked319 : checkCertificateUsing sixRows domain allow p319 c319 = true := by
  decide +kernel

private def p425 : Fin 15 → Option (Fin 3) := Function.update p427 3 (some 1)
private def p320 : Fin 15 → Option (Fin 3) := Function.update p425 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked320 : checkCertificateUsing sixRows domain allow p320 c320 = true := by
  decide +kernel

private def p321 : Fin 15 → Option (Fin 3) := Function.update p425 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked321 : checkCertificateUsing sixRows domain allow p321 c321 = true := by
  decide +kernel

private def p424 : Fin 15 → Option (Fin 3) := Function.update p425 6 (some 2)
private def p322 : Fin 15 → Option (Fin 3) := Function.update p424 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked322 : checkCertificateUsing sixRows domain allow p322 c322 = true := by
  decide +kernel

private def p323 : Fin 15 → Option (Fin 3) := Function.update p424 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked323 : checkCertificateUsing sixRows domain allow p323 c323 = true := by
  decide +kernel

private def p423 : Fin 15 → Option (Fin 3) := Function.update p424 10 (some 2)
private def p360 : Fin 15 → Option (Fin 3) := Function.update p423 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked360 : checkCertificateUsing sixRows domain allow p360 c360 = true := by
  decide +kernel

private def p397 : Fin 15 → Option (Fin 3) := Function.update p423 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked397 : checkCertificateUsing sixRows domain allow p397 c397 = true := by
  decide +kernel

private def p422 : Fin 15 → Option (Fin 3) := Function.update p423 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked422 : checkCertificateUsing sixRows domain allow p422 c422 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked423 : checkCertificateUsing sixRows domain allow p423 c423 = true := by
  change (checkCertificateUsing sixRows domain allow p360 c360 && checkCertificateUsing sixRows domain allow p397 c397 && checkCertificateUsing sixRows domain allow p422 c422) = true
  simp only [checked360, checked397, checked422] <;> rfl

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

private def p426 : Fin 15 → Option (Fin 3) := Function.update p427 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked426 : checkCertificateUsing sixRows domain allow p426 c426 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked427 : checkCertificateUsing sixRows domain allow p427 c427 = true := by
  change (checkCertificateUsing sixRows domain allow p319 c319 && checkCertificateUsing sixRows domain allow p425 c425 && checkCertificateUsing sixRows domain allow p426 c426) = true
  simp only [checked319, checked425, checked426] <;> rfl

private def p536 : Fin 15 → Option (Fin 3) := Function.update p537 1 (some 2)
private def p428 : Fin 15 → Option (Fin 3) := Function.update p536 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked428 : checkCertificateUsing sixRows domain allow p428 c428 = true := by
  decide +kernel

private def p429 : Fin 15 → Option (Fin 3) := Function.update p536 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked429 : checkCertificateUsing sixRows domain allow p429 c429 = true := by
  decide +kernel

private def p535 : Fin 15 → Option (Fin 3) := Function.update p536 3 (some 2)
private def p430 : Fin 15 → Option (Fin 3) := Function.update p535 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked430 : checkCertificateUsing sixRows domain allow p430 c430 = true := by
  decide +kernel

private def p431 : Fin 15 → Option (Fin 3) := Function.update p535 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked431 : checkCertificateUsing sixRows domain allow p431 c431 = true := by
  decide +kernel

private def p534 : Fin 15 → Option (Fin 3) := Function.update p535 6 (some 2)
private def p432 : Fin 15 → Option (Fin 3) := Function.update p534 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked432 : checkCertificateUsing sixRows domain allow p432 c432 = true := by
  decide +kernel

private def p433 : Fin 15 → Option (Fin 3) := Function.update p534 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked433 : checkCertificateUsing sixRows domain allow p433 c433 = true := by
  decide +kernel

private def p533 : Fin 15 → Option (Fin 3) := Function.update p534 10 (some 2)
private def p470 : Fin 15 → Option (Fin 3) := Function.update p533 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked470 : checkCertificateUsing sixRows domain allow p470 c470 = true := by
  decide +kernel

private def p495 : Fin 15 → Option (Fin 3) := Function.update p533 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked495 : checkCertificateUsing sixRows domain allow p495 c495 = true := by
  decide +kernel

private def p532 : Fin 15 → Option (Fin 3) := Function.update p533 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked532 : checkCertificateUsing sixRows domain allow p532 c532 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked533 : checkCertificateUsing sixRows domain allow p533 c533 = true := by
  change (checkCertificateUsing sixRows domain allow p470 c470 && checkCertificateUsing sixRows domain allow p495 c495 && checkCertificateUsing sixRows domain allow p532 c532) = true
  simp only [checked470, checked495, checked532] <;> rfl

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

private def p1027 : Fin 15 → Option (Fin 3) := Function.update p1518 0 (some 1)
private def p640 : Fin 15 → Option (Fin 3) := Function.update p1027 1 (some 0)
private def p538 : Fin 15 → Option (Fin 3) := Function.update p640 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked538 : checkCertificateUsing sixRows domain allow p538 c538 = true := by
  decide +kernel

private def p539 : Fin 15 → Option (Fin 3) := Function.update p640 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked539 : checkCertificateUsing sixRows domain allow p539 c539 = true := by
  decide +kernel

private def p639 : Fin 15 → Option (Fin 3) := Function.update p640 3 (some 2)
private def p540 : Fin 15 → Option (Fin 3) := Function.update p639 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked540 : checkCertificateUsing sixRows domain allow p540 c540 = true := by
  decide +kernel

private def p637 : Fin 15 → Option (Fin 3) := Function.update p639 6 (some 1)
private def p541 : Fin 15 → Option (Fin 3) := Function.update p637 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked541 : checkCertificateUsing sixRows domain allow p541 c541 = true := by
  decide +kernel

private def p635 : Fin 15 → Option (Fin 3) := Function.update p637 10 (some 1)
private def p578 : Fin 15 → Option (Fin 3) := Function.update p635 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked578 : checkCertificateUsing sixRows domain allow p578 c578 = true := by
  decide +kernel

private def p609 : Fin 15 → Option (Fin 3) := Function.update p635 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked609 : checkCertificateUsing sixRows domain allow p609 c609 = true := by
  decide +kernel

private def p634 : Fin 15 → Option (Fin 3) := Function.update p635 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked634 : checkCertificateUsing sixRows domain allow p634 c634 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked635 : checkCertificateUsing sixRows domain allow p635 c635 = true := by
  change (checkCertificateUsing sixRows domain allow p578 c578 && checkCertificateUsing sixRows domain allow p609 c609 && checkCertificateUsing sixRows domain allow p634 c634) = true
  simp only [checked578, checked609, checked634] <;> rfl

private def p636 : Fin 15 → Option (Fin 3) := Function.update p637 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked636 : checkCertificateUsing sixRows domain allow p636 c636 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked637 : checkCertificateUsing sixRows domain allow p637 c637 = true := by
  change (checkCertificateUsing sixRows domain allow p541 c541 && checkCertificateUsing sixRows domain allow p635 c635 && checkCertificateUsing sixRows domain allow p636 c636) = true
  simp only [checked541, checked635, checked636] <;> rfl

private def p638 : Fin 15 → Option (Fin 3) := Function.update p639 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked638 : checkCertificateUsing sixRows domain allow p638 c638 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked639 : checkCertificateUsing sixRows domain allow p639 c639 = true := by
  change (checkCertificateUsing sixRows domain allow p540 c540 && checkCertificateUsing sixRows domain allow p637 c637 && checkCertificateUsing sixRows domain allow p638 c638) = true
  simp only [checked540, checked637, checked638] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked640 : checkCertificateUsing sixRows domain allow p640 c640 = true := by
  change (checkCertificateUsing sixRows domain allow p538 c538 && checkCertificateUsing sixRows domain allow p539 c539 && checkCertificateUsing sixRows domain allow p639 c639) = true
  simp only [checked538, checked539, checked639] <;> rfl

private def p923 : Fin 15 → Option (Fin 3) := Function.update p1027 1 (some 1)
private def p920 : Fin 15 → Option (Fin 3) := Function.update p923 6 (some 0)
private def p683 : Fin 15 → Option (Fin 3) := Function.update p920 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked683 : checkCertificateUsing sixRows domain allow p683 c683 = true := by
  decide +kernel

private def p876 : Fin 15 → Option (Fin 3) := Function.update p920 2 (some 1)
private def p873 : Fin 15 → Option (Fin 3) := Function.update p876 7 (some 0)
private def p870 : Fin 15 → Option (Fin 3) := Function.update p873 8 (some 0)
private def p747 : Fin 15 → Option (Fin 3) := Function.update p870 3 (some 0)
private def p744 : Fin 15 → Option (Fin 3) := Function.update p747 10 (some 0)
private def p711 : Fin 15 → Option (Fin 3) := Function.update p744 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked711 : checkCertificateUsing sixRows domain allow p711 c711 = true := by
  decide +kernel

private def p727 : Fin 15 → Option (Fin 3) := Function.update p744 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked727 : checkCertificateUsing sixRows domain allow p727 c727 = true := by
  decide +kernel

private def p743 : Fin 15 → Option (Fin 3) := Function.update p744 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked743 : checkCertificateUsing sixRows domain allow p743 c743 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked744 : checkCertificateUsing sixRows domain allow p744 c744 = true := by
  change (checkCertificateUsing sixRows domain allow p711 c711 && checkCertificateUsing sixRows domain allow p727 c727 && checkCertificateUsing sixRows domain allow p743 c743) = true
  simp only [checked711, checked727, checked743] <;> rfl

private def p745 : Fin 15 → Option (Fin 3) := Function.update p747 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked745 : checkCertificateUsing sixRows domain allow p745 c745 = true := by
  decide +kernel

private def p746 : Fin 15 → Option (Fin 3) := Function.update p747 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked746 : checkCertificateUsing sixRows domain allow p746 c746 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked747 : checkCertificateUsing sixRows domain allow p747 c747 = true := by
  change (checkCertificateUsing sixRows domain allow p744 c744 && checkCertificateUsing sixRows domain allow p745 c745 && checkCertificateUsing sixRows domain allow p746 c746) = true
  simp only [checked744, checked745, checked746] <;> rfl

private def p811 : Fin 15 → Option (Fin 3) := Function.update p870 3 (some 1)
private def p748 : Fin 15 → Option (Fin 3) := Function.update p811 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked748 : checkCertificateUsing sixRows domain allow p748 c748 = true := by
  decide +kernel

private def p749 : Fin 15 → Option (Fin 3) := Function.update p811 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked749 : checkCertificateUsing sixRows domain allow p749 c749 = true := by
  decide +kernel

private def p810 : Fin 15 → Option (Fin 3) := Function.update p811 10 (some 2)
private def p765 : Fin 15 → Option (Fin 3) := Function.update p810 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked765 : checkCertificateUsing sixRows domain allow p765 c765 = true := by
  decide +kernel

private def p781 : Fin 15 → Option (Fin 3) := Function.update p810 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked781 : checkCertificateUsing sixRows domain allow p781 c781 = true := by
  decide +kernel

private def p809 : Fin 15 → Option (Fin 3) := Function.update p810 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked809 : checkCertificateUsing sixRows domain allow p809 c809 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked810 : checkCertificateUsing sixRows domain allow p810 c810 = true := by
  change (checkCertificateUsing sixRows domain allow p765 c765 && checkCertificateUsing sixRows domain allow p781 c781 && checkCertificateUsing sixRows domain allow p809 c809) = true
  simp only [checked765, checked781, checked809] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked811 : checkCertificateUsing sixRows domain allow p811 c811 = true := by
  change (checkCertificateUsing sixRows domain allow p748 c748 && checkCertificateUsing sixRows domain allow p749 c749 && checkCertificateUsing sixRows domain allow p810 c810) = true
  simp only [checked748, checked749, checked810] <;> rfl

private def p869 : Fin 15 → Option (Fin 3) := Function.update p870 3 (some 2)
private def p812 : Fin 15 → Option (Fin 3) := Function.update p869 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked812 : checkCertificateUsing sixRows domain allow p812 c812 = true := by
  decide +kernel

private def p867 : Fin 15 → Option (Fin 3) := Function.update p869 10 (some 1)
private def p828 : Fin 15 → Option (Fin 3) := Function.update p867 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked828 : checkCertificateUsing sixRows domain allow p828 c828 = true := by
  decide +kernel

private def p850 : Fin 15 → Option (Fin 3) := Function.update p867 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked850 : checkCertificateUsing sixRows domain allow p850 c850 = true := by
  decide +kernel

private def p866 : Fin 15 → Option (Fin 3) := Function.update p867 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked866 : checkCertificateUsing sixRows domain allow p866 c866 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked867 : checkCertificateUsing sixRows domain allow p867 c867 = true := by
  change (checkCertificateUsing sixRows domain allow p828 c828 && checkCertificateUsing sixRows domain allow p850 c850 && checkCertificateUsing sixRows domain allow p866 c866) = true
  simp only [checked828, checked850, checked866] <;> rfl

private def p868 : Fin 15 → Option (Fin 3) := Function.update p869 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked868 : checkCertificateUsing sixRows domain allow p868 c868 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked869 : checkCertificateUsing sixRows domain allow p869 c869 = true := by
  change (checkCertificateUsing sixRows domain allow p812 c812 && checkCertificateUsing sixRows domain allow p867 c867 && checkCertificateUsing sixRows domain allow p868 c868) = true
  simp only [checked812, checked867, checked868] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked870 : checkCertificateUsing sixRows domain allow p870 c870 = true := by
  change (checkCertificateUsing sixRows domain allow p747 c747 && checkCertificateUsing sixRows domain allow p811 c811 && checkCertificateUsing sixRows domain allow p869 c869) = true
  simp only [checked747, checked811, checked869] <;> rfl

private def p871 : Fin 15 → Option (Fin 3) := Function.update p873 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked871 : checkCertificateUsing sixRows domain allow p871 c871 = true := by
  decide +kernel

private def p872 : Fin 15 → Option (Fin 3) := Function.update p873 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked872 : checkCertificateUsing sixRows domain allow p872 c872 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked873 : checkCertificateUsing sixRows domain allow p873 c873 = true := by
  change (checkCertificateUsing sixRows domain allow p870 c870 && checkCertificateUsing sixRows domain allow p871 c871 && checkCertificateUsing sixRows domain allow p872 c872) = true
  simp only [checked870, checked871, checked872] <;> rfl

private def p874 : Fin 15 → Option (Fin 3) := Function.update p876 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked874 : checkCertificateUsing sixRows domain allow p874 c874 = true := by
  decide +kernel

private def p875 : Fin 15 → Option (Fin 3) := Function.update p876 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked875 : checkCertificateUsing sixRows domain allow p875 c875 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked876 : checkCertificateUsing sixRows domain allow p876 c876 = true := by
  change (checkCertificateUsing sixRows domain allow p873 c873 && checkCertificateUsing sixRows domain allow p874 c874 && checkCertificateUsing sixRows domain allow p875 c875) = true
  simp only [checked873, checked874, checked875] <;> rfl

private def p919 : Fin 15 → Option (Fin 3) := Function.update p920 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked919 : checkCertificateUsing sixRows domain allow p919 c919 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked920 : checkCertificateUsing sixRows domain allow p920 c920 = true := by
  change (checkCertificateUsing sixRows domain allow p683 c683 && checkCertificateUsing sixRows domain allow p876 c876 && checkCertificateUsing sixRows domain allow p919 c919) = true
  simp only [checked683, checked876, checked919] <;> rfl

private def p921 : Fin 15 → Option (Fin 3) := Function.update p923 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked921 : checkCertificateUsing sixRows domain allow p921 c921 = true := by
  decide +kernel

private def p922 : Fin 15 → Option (Fin 3) := Function.update p923 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked922 : checkCertificateUsing sixRows domain allow p922 c922 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked923 : checkCertificateUsing sixRows domain allow p923 c923 = true := by
  change (checkCertificateUsing sixRows domain allow p920 c920 && checkCertificateUsing sixRows domain allow p921 c921 && checkCertificateUsing sixRows domain allow p922 c922) = true
  simp only [checked920, checked921, checked922] <;> rfl

private def p1026 : Fin 15 → Option (Fin 3) := Function.update p1027 1 (some 2)
private def p924 : Fin 15 → Option (Fin 3) := Function.update p1026 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked924 : checkCertificateUsing sixRows domain allow p924 c924 = true := by
  decide +kernel

private def p925 : Fin 15 → Option (Fin 3) := Function.update p1026 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked925 : checkCertificateUsing sixRows domain allow p925 c925 = true := by
  decide +kernel

private def p1025 : Fin 15 → Option (Fin 3) := Function.update p1026 3 (some 2)
private def p926 : Fin 15 → Option (Fin 3) := Function.update p1025 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked926 : checkCertificateUsing sixRows domain allow p926 c926 = true := by
  decide +kernel

private def p927 : Fin 15 → Option (Fin 3) := Function.update p1025 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked927 : checkCertificateUsing sixRows domain allow p927 c927 = true := by
  decide +kernel

private def p1024 : Fin 15 → Option (Fin 3) := Function.update p1025 6 (some 2)
private def p928 : Fin 15 → Option (Fin 3) := Function.update p1024 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked928 : checkCertificateUsing sixRows domain allow p928 c928 = true := by
  decide +kernel

private def p1022 : Fin 15 → Option (Fin 3) := Function.update p1024 10 (some 1)
private def p953 : Fin 15 → Option (Fin 3) := Function.update p1022 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked953 : checkCertificateUsing sixRows domain allow p953 c953 = true := by
  decide +kernel

private def p984 : Fin 15 → Option (Fin 3) := Function.update p1022 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked984 : checkCertificateUsing sixRows domain allow p984 c984 = true := by
  decide +kernel

private def p1021 : Fin 15 → Option (Fin 3) := Function.update p1022 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1021 : checkCertificateUsing sixRows domain allow p1021 c1021 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1022 : checkCertificateUsing sixRows domain allow p1022 c1022 = true := by
  change (checkCertificateUsing sixRows domain allow p953 c953 && checkCertificateUsing sixRows domain allow p984 c984 && checkCertificateUsing sixRows domain allow p1021 c1021) = true
  simp only [checked953, checked984, checked1021] <;> rfl

private def p1023 : Fin 15 → Option (Fin 3) := Function.update p1024 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1023 : checkCertificateUsing sixRows domain allow p1023 c1023 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1024 : checkCertificateUsing sixRows domain allow p1024 c1024 = true := by
  change (checkCertificateUsing sixRows domain allow p928 c928 && checkCertificateUsing sixRows domain allow p1022 c1022 && checkCertificateUsing sixRows domain allow p1023 c1023) = true
  simp only [checked928, checked1022, checked1023] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1025 : checkCertificateUsing sixRows domain allow p1025 c1025 = true := by
  change (checkCertificateUsing sixRows domain allow p926 c926 && checkCertificateUsing sixRows domain allow p927 c927 && checkCertificateUsing sixRows domain allow p1024 c1024) = true
  simp only [checked926, checked927, checked1024] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1026 : checkCertificateUsing sixRows domain allow p1026 c1026 = true := by
  change (checkCertificateUsing sixRows domain allow p924 c924 && checkCertificateUsing sixRows domain allow p925 c925 && checkCertificateUsing sixRows domain allow p1025 c1025) = true
  simp only [checked924, checked925, checked1025] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1027 : checkCertificateUsing sixRows domain allow p1027 c1027 = true := by
  change (checkCertificateUsing sixRows domain allow p640 c640 && checkCertificateUsing sixRows domain allow p923 c923 && checkCertificateUsing sixRows domain allow p1026 c1026) = true
  simp only [checked640, checked923, checked1026] <;> rfl

private def p1517 : Fin 15 → Option (Fin 3) := Function.update p1518 0 (some 2)
private def p1130 : Fin 15 → Option (Fin 3) := Function.update p1517 1 (some 0)
private def p1028 : Fin 15 → Option (Fin 3) := Function.update p1130 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1028 : checkCertificateUsing sixRows domain allow p1028 c1028 = true := by
  decide +kernel

private def p1128 : Fin 15 → Option (Fin 3) := Function.update p1130 3 (some 1)
private def p1029 : Fin 15 → Option (Fin 3) := Function.update p1128 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1029 : checkCertificateUsing sixRows domain allow p1029 c1029 = true := by
  decide +kernel

private def p1126 : Fin 15 → Option (Fin 3) := Function.update p1128 6 (some 1)
private def p1030 : Fin 15 → Option (Fin 3) := Function.update p1126 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1030 : checkCertificateUsing sixRows domain allow p1030 c1030 = true := by
  decide +kernel

private def p1124 : Fin 15 → Option (Fin 3) := Function.update p1126 10 (some 1)
private def p1067 : Fin 15 → Option (Fin 3) := Function.update p1124 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1067 : checkCertificateUsing sixRows domain allow p1067 c1067 = true := by
  decide +kernel

private def p1092 : Fin 15 → Option (Fin 3) := Function.update p1124 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1092 : checkCertificateUsing sixRows domain allow p1092 c1092 = true := by
  decide +kernel

private def p1123 : Fin 15 → Option (Fin 3) := Function.update p1124 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1123 : checkCertificateUsing sixRows domain allow p1123 c1123 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1124 : checkCertificateUsing sixRows domain allow p1124 c1124 = true := by
  change (checkCertificateUsing sixRows domain allow p1067 c1067 && checkCertificateUsing sixRows domain allow p1092 c1092 && checkCertificateUsing sixRows domain allow p1123 c1123) = true
  simp only [checked1067, checked1092, checked1123] <;> rfl

private def p1125 : Fin 15 → Option (Fin 3) := Function.update p1126 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1125 : checkCertificateUsing sixRows domain allow p1125 c1125 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1126 : checkCertificateUsing sixRows domain allow p1126 c1126 = true := by
  change (checkCertificateUsing sixRows domain allow p1030 c1030 && checkCertificateUsing sixRows domain allow p1124 c1124 && checkCertificateUsing sixRows domain allow p1125 c1125) = true
  simp only [checked1030, checked1124, checked1125] <;> rfl

private def p1127 : Fin 15 → Option (Fin 3) := Function.update p1128 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1127 : checkCertificateUsing sixRows domain allow p1127 c1127 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1128 : checkCertificateUsing sixRows domain allow p1128 c1128 = true := by
  change (checkCertificateUsing sixRows domain allow p1029 c1029 && checkCertificateUsing sixRows domain allow p1126 c1126 && checkCertificateUsing sixRows domain allow p1127 c1127) = true
  simp only [checked1029, checked1126, checked1127] <;> rfl

private def p1129 : Fin 15 → Option (Fin 3) := Function.update p1130 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1129 : checkCertificateUsing sixRows domain allow p1129 c1129 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1130 : checkCertificateUsing sixRows domain allow p1130 c1130 = true := by
  change (checkCertificateUsing sixRows domain allow p1028 c1028 && checkCertificateUsing sixRows domain allow p1128 c1128 && checkCertificateUsing sixRows domain allow p1129 c1129) = true
  simp only [checked1028, checked1128, checked1129] <;> rfl

private def p1233 : Fin 15 → Option (Fin 3) := Function.update p1517 1 (some 1)
private def p1131 : Fin 15 → Option (Fin 3) := Function.update p1233 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1131 : checkCertificateUsing sixRows domain allow p1131 c1131 = true := by
  decide +kernel

private def p1231 : Fin 15 → Option (Fin 3) := Function.update p1233 3 (some 1)
private def p1132 : Fin 15 → Option (Fin 3) := Function.update p1231 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1132 : checkCertificateUsing sixRows domain allow p1132 c1132 = true := by
  decide +kernel

private def p1229 : Fin 15 → Option (Fin 3) := Function.update p1231 6 (some 1)
private def p1133 : Fin 15 → Option (Fin 3) := Function.update p1229 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1133 : checkCertificateUsing sixRows domain allow p1133 c1133 = true := by
  decide +kernel

private def p1134 : Fin 15 → Option (Fin 3) := Function.update p1229 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1134 : checkCertificateUsing sixRows domain allow p1134 c1134 = true := by
  decide +kernel

private def p1228 : Fin 15 → Option (Fin 3) := Function.update p1229 10 (some 2)
private def p1159 : Fin 15 → Option (Fin 3) := Function.update p1228 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1159 : checkCertificateUsing sixRows domain allow p1159 c1159 = true := by
  decide +kernel

private def p1196 : Fin 15 → Option (Fin 3) := Function.update p1228 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1196 : checkCertificateUsing sixRows domain allow p1196 c1196 = true := by
  decide +kernel

private def p1227 : Fin 15 → Option (Fin 3) := Function.update p1228 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1227 : checkCertificateUsing sixRows domain allow p1227 c1227 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1228 : checkCertificateUsing sixRows domain allow p1228 c1228 = true := by
  change (checkCertificateUsing sixRows domain allow p1159 c1159 && checkCertificateUsing sixRows domain allow p1196 c1196 && checkCertificateUsing sixRows domain allow p1227 c1227) = true
  simp only [checked1159, checked1196, checked1227] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1229 : checkCertificateUsing sixRows domain allow p1229 c1229 = true := by
  change (checkCertificateUsing sixRows domain allow p1133 c1133 && checkCertificateUsing sixRows domain allow p1134 c1134 && checkCertificateUsing sixRows domain allow p1228 c1228) = true
  simp only [checked1133, checked1134, checked1228] <;> rfl

private def p1230 : Fin 15 → Option (Fin 3) := Function.update p1231 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1230 : checkCertificateUsing sixRows domain allow p1230 c1230 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1231 : checkCertificateUsing sixRows domain allow p1231 c1231 = true := by
  change (checkCertificateUsing sixRows domain allow p1132 c1132 && checkCertificateUsing sixRows domain allow p1229 c1229 && checkCertificateUsing sixRows domain allow p1230 c1230) = true
  simp only [checked1132, checked1229, checked1230] <;> rfl

private def p1232 : Fin 15 → Option (Fin 3) := Function.update p1233 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1232 : checkCertificateUsing sixRows domain allow p1232 c1232 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1233 : checkCertificateUsing sixRows domain allow p1233 c1233 = true := by
  change (checkCertificateUsing sixRows domain allow p1131 c1131 && checkCertificateUsing sixRows domain allow p1231 c1231 && checkCertificateUsing sixRows domain allow p1232 c1232) = true
  simp only [checked1131, checked1231, checked1232] <;> rfl

private def p1516 : Fin 15 → Option (Fin 3) := Function.update p1517 1 (some 2)
private def p1513 : Fin 15 → Option (Fin 3) := Function.update p1516 10 (some 0)
private def p1276 : Fin 15 → Option (Fin 3) := Function.update p1513 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1276 : checkCertificateUsing sixRows domain allow p1276 c1276 = true := by
  decide +kernel

private def p1319 : Fin 15 → Option (Fin 3) := Function.update p1513 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1319 : checkCertificateUsing sixRows domain allow p1319 c1319 = true := by
  decide +kernel

private def p1512 : Fin 15 → Option (Fin 3) := Function.update p1513 2 (some 2)
private def p1509 : Fin 15 → Option (Fin 3) := Function.update p1512 11 (some 0)
private def p1506 : Fin 15 → Option (Fin 3) := Function.update p1509 12 (some 0)
private def p1383 : Fin 15 → Option (Fin 3) := Function.update p1506 3 (some 0)
private def p1380 : Fin 15 → Option (Fin 3) := Function.update p1383 6 (some 0)
private def p1347 : Fin 15 → Option (Fin 3) := Function.update p1380 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1347 : checkCertificateUsing sixRows domain allow p1347 c1347 = true := by
  decide +kernel

private def p1363 : Fin 15 → Option (Fin 3) := Function.update p1380 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1363 : checkCertificateUsing sixRows domain allow p1363 c1363 = true := by
  decide +kernel

private def p1379 : Fin 15 → Option (Fin 3) := Function.update p1380 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1379 : checkCertificateUsing sixRows domain allow p1379 c1379 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1380 : checkCertificateUsing sixRows domain allow p1380 c1380 = true := by
  change (checkCertificateUsing sixRows domain allow p1347 c1347 && checkCertificateUsing sixRows domain allow p1363 c1363 && checkCertificateUsing sixRows domain allow p1379 c1379) = true
  simp only [checked1347, checked1363, checked1379] <;> rfl

private def p1381 : Fin 15 → Option (Fin 3) := Function.update p1383 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1381 : checkCertificateUsing sixRows domain allow p1381 c1381 = true := by
  decide +kernel

private def p1382 : Fin 15 → Option (Fin 3) := Function.update p1383 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1382 : checkCertificateUsing sixRows domain allow p1382 c1382 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1383 : checkCertificateUsing sixRows domain allow p1383 c1383 = true := by
  change (checkCertificateUsing sixRows domain allow p1380 c1380 && checkCertificateUsing sixRows domain allow p1381 c1381 && checkCertificateUsing sixRows domain allow p1382 c1382) = true
  simp only [checked1380, checked1381, checked1382] <;> rfl

private def p1441 : Fin 15 → Option (Fin 3) := Function.update p1506 3 (some 1)
private def p1384 : Fin 15 → Option (Fin 3) := Function.update p1441 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1384 : checkCertificateUsing sixRows domain allow p1384 c1384 = true := by
  decide +kernel

private def p1439 : Fin 15 → Option (Fin 3) := Function.update p1441 6 (some 1)
private def p1400 : Fin 15 → Option (Fin 3) := Function.update p1439 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1400 : checkCertificateUsing sixRows domain allow p1400 c1400 = true := by
  decide +kernel

private def p1416 : Fin 15 → Option (Fin 3) := Function.update p1439 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1416 : checkCertificateUsing sixRows domain allow p1416 c1416 = true := by
  decide +kernel

private def p1438 : Fin 15 → Option (Fin 3) := Function.update p1439 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1438 : checkCertificateUsing sixRows domain allow p1438 c1438 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1439 : checkCertificateUsing sixRows domain allow p1439 c1439 = true := by
  change (checkCertificateUsing sixRows domain allow p1400 c1400 && checkCertificateUsing sixRows domain allow p1416 c1416 && checkCertificateUsing sixRows domain allow p1438 c1438) = true
  simp only [checked1400, checked1416, checked1438] <;> rfl

private def p1440 : Fin 15 → Option (Fin 3) := Function.update p1441 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1440 : checkCertificateUsing sixRows domain allow p1440 c1440 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1441 : checkCertificateUsing sixRows domain allow p1441 c1441 = true := by
  change (checkCertificateUsing sixRows domain allow p1384 c1384 && checkCertificateUsing sixRows domain allow p1439 c1439 && checkCertificateUsing sixRows domain allow p1440 c1440) = true
  simp only [checked1384, checked1439, checked1440] <;> rfl

private def p1505 : Fin 15 → Option (Fin 3) := Function.update p1506 3 (some 2)
private def p1442 : Fin 15 → Option (Fin 3) := Function.update p1505 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1442 : checkCertificateUsing sixRows domain allow p1442 c1442 = true := by
  decide +kernel

private def p1443 : Fin 15 → Option (Fin 3) := Function.update p1505 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1443 : checkCertificateUsing sixRows domain allow p1443 c1443 = true := by
  decide +kernel

private def p1504 : Fin 15 → Option (Fin 3) := Function.update p1505 6 (some 2)
private def p1459 : Fin 15 → Option (Fin 3) := Function.update p1504 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1459 : checkCertificateUsing sixRows domain allow p1459 c1459 = true := by
  decide +kernel

private def p1487 : Fin 15 → Option (Fin 3) := Function.update p1504 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1487 : checkCertificateUsing sixRows domain allow p1487 c1487 = true := by
  decide +kernel

private def p1503 : Fin 15 → Option (Fin 3) := Function.update p1504 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1503 : checkCertificateUsing sixRows domain allow p1503 c1503 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1504 : checkCertificateUsing sixRows domain allow p1504 c1504 = true := by
  change (checkCertificateUsing sixRows domain allow p1459 c1459 && checkCertificateUsing sixRows domain allow p1487 c1487 && checkCertificateUsing sixRows domain allow p1503 c1503) = true
  simp only [checked1459, checked1487, checked1503] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1505 : checkCertificateUsing sixRows domain allow p1505 c1505 = true := by
  change (checkCertificateUsing sixRows domain allow p1442 c1442 && checkCertificateUsing sixRows domain allow p1443 c1443 && checkCertificateUsing sixRows domain allow p1504 c1504) = true
  simp only [checked1442, checked1443, checked1504] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1506 : checkCertificateUsing sixRows domain allow p1506 c1506 = true := by
  change (checkCertificateUsing sixRows domain allow p1383 c1383 && checkCertificateUsing sixRows domain allow p1441 c1441 && checkCertificateUsing sixRows domain allow p1505 c1505) = true
  simp only [checked1383, checked1441, checked1505] <;> rfl

private def p1507 : Fin 15 → Option (Fin 3) := Function.update p1509 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1507 : checkCertificateUsing sixRows domain allow p1507 c1507 = true := by
  decide +kernel

private def p1508 : Fin 15 → Option (Fin 3) := Function.update p1509 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1508 : checkCertificateUsing sixRows domain allow p1508 c1508 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1509 : checkCertificateUsing sixRows domain allow p1509 c1509 = true := by
  change (checkCertificateUsing sixRows domain allow p1506 c1506 && checkCertificateUsing sixRows domain allow p1507 c1507 && checkCertificateUsing sixRows domain allow p1508 c1508) = true
  simp only [checked1506, checked1507, checked1508] <;> rfl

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
  change (checkCertificateUsing sixRows domain allow p1276 c1276 && checkCertificateUsing sixRows domain allow p1319 c1319 && checkCertificateUsing sixRows domain allow p1512 c1512) = true
  simp only [checked1276, checked1319, checked1512] <;> rfl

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
  change (checkCertificateUsing sixRows domain allow p1130 c1130 && checkCertificateUsing sixRows domain allow p1233 c1233 && checkCertificateUsing sixRows domain allow p1516 c1516) = true
  simp only [checked1130, checked1233, checked1516] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1518 : checkCertificateUsing sixRows domain allow p1518 c1518 = true := by
  change (checkCertificateUsing sixRows domain allow p537 c537 && checkCertificateUsing sixRows domain allow p1027 c1027 && checkCertificateUsing sixRows domain allow p1517 c1517) = true
  simp only [checked537, checked1027, checked1517] <;> rfl

theorem SixHole4_checked :
    checkCertificate sixRows {0,1,2,3,5,6,7,8,9,10,11,12,13,14} SixHole4Constraints
      (fun _ => none) SixHole4Certificate = true := by
  rw [SixHole4Constraints, checkCertificate_triples]
  exact checked1518

end LinearQuartets
