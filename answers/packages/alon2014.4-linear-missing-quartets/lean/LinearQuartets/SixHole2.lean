module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,3,4,5,6,7,8,9,10,11,12,13,14}
@[expose] def SixHole2Constraints : Finset (Finset (Fin 15)) := triples ({0,1,3,4,5,6,7,8,9,10,11,12,13,14} : Finset (Fin 15))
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
private def c226 : Certificate 15 105 := .bad {3,4,5}
private def c227 : Certificate 15 105 := .bad {3,4,5}
private def c228 : Certificate 15 105 := .split 5 c225 c226 c227
private def c229 : Certificate 15 105 := .bad {3,4,5}
private def c230 : Certificate 15 105 := .bad {0,4,7}
private def c231 : Certificate 15 105 := .bad {0,4,7}
private def c232 : Certificate 15 105 := .bad {1,5,8}
private def c233 : Certificate 15 105 := .bad {1,5,8}
private def c234 : Certificate 15 105 := .bad {3,4,9}
private def c235 : Certificate 15 105 := .bad {3,4,9}
private def c236 : Certificate 15 105 := .bad {0,4,11}
private def c237 : Certificate 15 105 := .bad {0,4,11}
private def c238 : Certificate 15 105 := .bad {1,5,12}
private def c239 : Certificate 15 105 := .bad {1,5,12}
private def c240 : Certificate 15 105 := .bad {3,4,13}
private def c241 : Certificate 15 105 := .bad {3,4,13}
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
private def c270 : Certificate 15 105 := .bad {3,4,5}
private def c271 : Certificate 15 105 := .split 5 c229 c269 c270
private def c272 : Certificate 15 105 := .bad {3,4,5}
private def c273 : Certificate 15 105 := .bad {3,4,5}
private def c274 : Certificate 15 105 := .bad {0,4,7}
private def c275 : Certificate 15 105 := .bad {0,4,7}
private def c276 : Certificate 15 105 := .bad {1,5,8}
private def c277 : Certificate 15 105 := .bad {1,5,8}
private def c278 : Certificate 15 105 := .bad {3,4,9}
private def c279 : Certificate 15 105 := .bad {3,4,9}
private def c280 : Certificate 15 105 := .bad {0,4,11}
private def c281 : Certificate 15 105 := .bad {0,4,11}
private def c282 : Certificate 15 105 := .bad {1,5,12}
private def c283 : Certificate 15 105 := .bad {1,5,12}
private def c284 : Certificate 15 105 := .bad {3,4,13}
private def c285 : Certificate 15 105 := .bad {3,4,13}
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
private def c315 : Certificate 15 105 := .split 4 c228 c271 c314
private def c316 : Certificate 15 105 := .bad {0,1,3}
private def c317 : Certificate 15 105 := .bad {0,1,3}
private def c318 : Certificate 15 105 := .split 3 c315 c316 c317
private def c319 : Certificate 15 105 := .bad {0,1,3}
private def c320 : Certificate 15 105 := .bad {0,1,6}
private def c321 : Certificate 15 105 := .bad {0,1,6}
private def c322 : Certificate 15 105 := .bad {0,1,10}
private def c323 : Certificate 15 105 := .bad {0,1,10}
private def c324 : Certificate 15 105 := .bad {3,4,5}
private def c325 : Certificate 15 105 := .bad {3,4,5}
private def c326 : Certificate 15 105 := .bad {3,4,9}
private def c327 : Certificate 15 105 := .bad {6,8,9}
private def c328 : Certificate 15 105 := .bad {1,5,12}
private def c329 : Certificate 15 105 := .bad {3,4,13}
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
private def c352 : Certificate 15 105 := .bad {3,4,13}
private def c353 : Certificate 15 105 := .split 13 c329 c351 c352
private def c354 : Certificate 15 105 := .bad {1,5,12}
private def c355 : Certificate 15 105 := .split 12 c328 c353 c354
private def c356 : Certificate 15 105 := .bad {6,8,9}
private def c357 : Certificate 15 105 := .split 8 c327 c355 c356
private def c358 : Certificate 15 105 := .bad {3,4,9}
private def c359 : Certificate 15 105 := .split 9 c326 c357 c358
private def c360 : Certificate 15 105 := .split 5 c324 c325 c359
private def c361 : Certificate 15 105 := .bad {0,4,7}
private def c362 : Certificate 15 105 := .bad {0,4,7}
private def c363 : Certificate 15 105 := .bad {0,4,11}
private def c364 : Certificate 15 105 := .bad {0,4,11}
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
private def c393 : Certificate 15 105 := .split 8 c390 c391 c392
private def c394 : Certificate 15 105 := .bad {3,4,9}
private def c395 : Certificate 15 105 := .bad {3,4,9}
private def c396 : Certificate 15 105 := .split 9 c393 c394 c395
private def c397 : Certificate 15 105 := .split 7 c361 c362 c396
private def c398 : Certificate 15 105 := .bad {3,4,5}
private def c399 : Certificate 15 105 := .bad {3,4,5}
private def c400 : Certificate 15 105 := .bad {0,4,7}
private def c401 : Certificate 15 105 := .bad {0,4,7}
private def c402 : Certificate 15 105 := .bad {3,4,9}
private def c403 : Certificate 15 105 := .bad {3,4,9}
private def c404 : Certificate 15 105 := .bad {6,8,9}
private def c405 : Certificate 15 105 := .bad {6,8,9}
private def c406 : Certificate 15 105 := .bad {0,4,11}
private def c407 : Certificate 15 105 := .bad {0,4,11}
private def c408 : Certificate 15 105 := .bad {1,5,12}
private def c409 : Certificate 15 105 := .bad {3,4,13}
private def c410 : Certificate 15 105 := .leaf 5
private def c411 : Certificate 15 105 := .bad {6,7,14}
private def c412 : Certificate 15 105 := .bad {6,7,14}
private def c413 : Certificate 15 105 := .split 14 c410 c411 c412
private def c414 : Certificate 15 105 := .bad {3,4,13}
private def c415 : Certificate 15 105 := .split 13 c409 c413 c414
private def c416 : Certificate 15 105 := .bad {1,5,12}
private def c417 : Certificate 15 105 := .split 12 c408 c415 c416
private def c418 : Certificate 15 105 := .split 11 c406 c407 c417
private def c419 : Certificate 15 105 := .split 8 c404 c405 c418
private def c420 : Certificate 15 105 := .split 9 c402 c403 c419
private def c421 : Certificate 15 105 := .split 7 c400 c401 c420
private def c422 : Certificate 15 105 := .split 5 c398 c399 c421
private def c423 : Certificate 15 105 := .split 4 c360 c397 c422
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
private def c434 : Certificate 15 105 := .bad {3,4,5}
private def c435 : Certificate 15 105 := .bad {1,5,8}
private def c436 : Certificate 15 105 := .bad {3,4,9}
private def c437 : Certificate 15 105 := .bad {3,4,13}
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
private def c462 : Certificate 15 105 := .split 12 c438 c460 c461
private def c463 : Certificate 15 105 := .bad {3,4,13}
private def c464 : Certificate 15 105 := .split 13 c437 c462 c463
private def c465 : Certificate 15 105 := .bad {3,4,9}
private def c466 : Certificate 15 105 := .split 9 c436 c464 c465
private def c467 : Certificate 15 105 := .bad {1,5,8}
private def c468 : Certificate 15 105 := .split 8 c435 c466 c467
private def c469 : Certificate 15 105 := .bad {3,4,5}
private def c470 : Certificate 15 105 := .split 5 c434 c468 c469
private def c471 : Certificate 15 105 := .bad {3,4,5}
private def c472 : Certificate 15 105 := .bad {0,4,7}
private def c473 : Certificate 15 105 := .bad {0,4,7}
private def c474 : Certificate 15 105 := .bad {1,5,8}
private def c475 : Certificate 15 105 := .bad {3,4,9}
private def c476 : Certificate 15 105 := .bad {0,4,11}
private def c477 : Certificate 15 105 := .bad {0,4,11}
private def c478 : Certificate 15 105 := .bad {3,4,13}
private def c479 : Certificate 15 105 := .bad {3,4,13}
private def c480 : Certificate 15 105 := .bad {10,12,13}
private def c481 : Certificate 15 105 := .bad {10,12,13}
private def c482 : Certificate 15 105 := .leaf 95
private def c483 : Certificate 15 105 := .bad {6,7,14}
private def c484 : Certificate 15 105 := .bad {6,7,14}
private def c485 : Certificate 15 105 := .split 14 c482 c483 c484
private def c486 : Certificate 15 105 := .split 12 c480 c481 c485
private def c487 : Certificate 15 105 := .split 13 c478 c479 c486
private def c488 : Certificate 15 105 := .split 11 c476 c477 c487
private def c489 : Certificate 15 105 := .bad {3,4,9}
private def c490 : Certificate 15 105 := .split 9 c475 c488 c489
private def c491 : Certificate 15 105 := .bad {1,5,8}
private def c492 : Certificate 15 105 := .split 8 c474 c490 c491
private def c493 : Certificate 15 105 := .split 7 c472 c473 c492
private def c494 : Certificate 15 105 := .bad {3,4,5}
private def c495 : Certificate 15 105 := .split 5 c471 c493 c494
private def c496 : Certificate 15 105 := .bad {0,4,7}
private def c497 : Certificate 15 105 := .bad {0,4,7}
private def c498 : Certificate 15 105 := .bad {0,4,11}
private def c499 : Certificate 15 105 := .bad {0,4,11}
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
private def c527 : Certificate 15 105 := .split 12 c524 c525 c526
private def c528 : Certificate 15 105 := .bad {3,4,13}
private def c529 : Certificate 15 105 := .bad {3,4,13}
private def c530 : Certificate 15 105 := .split 13 c527 c528 c529
private def c531 : Certificate 15 105 := .split 11 c498 c499 c530
private def c532 : Certificate 15 105 := .split 7 c496 c497 c531
private def c533 : Certificate 15 105 := .split 4 c470 c495 c532
private def c534 : Certificate 15 105 := .split 10 c432 c433 c533
private def c535 : Certificate 15 105 := .split 6 c430 c431 c534
private def c536 : Certificate 15 105 := .split 3 c428 c429 c535
private def c537 : Certificate 15 105 := .split 1 c318 c427 c536
private def c538 : Certificate 15 105 := .bad {0,1,3}
private def c539 : Certificate 15 105 := .bad {0,1,3}
private def c540 : Certificate 15 105 := .bad {0,1,6}
private def c541 : Certificate 15 105 := .bad {0,1,10}
private def c542 : Certificate 15 105 := .bad {3,4,5}
private def c543 : Certificate 15 105 := .bad {1,5,8}
private def c544 : Certificate 15 105 := .bad {1,5,8}
private def c545 : Certificate 15 105 := .bad {3,4,9}
private def c546 : Certificate 15 105 := .bad {1,5,12}
private def c547 : Certificate 15 105 := .bad {1,5,12}
private def c548 : Certificate 15 105 := .bad {3,4,13}
private def c549 : Certificate 15 105 := .bad {6,7,14}
private def c550 : Certificate 15 105 := .leaf 72
private def c551 : Certificate 15 105 := .bad {6,7,14}
private def c552 : Certificate 15 105 := .split 14 c549 c550 c551
private def c553 : Certificate 15 105 := .bad {3,4,13}
private def c554 : Certificate 15 105 := .split 13 c548 c552 c553
private def c555 : Certificate 15 105 := .split 12 c546 c547 c554
private def c556 : Certificate 15 105 := .bad {0,4,11}
private def c557 : Certificate 15 105 := .bad {0,4,11}
private def c558 : Certificate 15 105 := .split 11 c555 c556 c557
private def c559 : Certificate 15 105 := .bad {3,4,9}
private def c560 : Certificate 15 105 := .split 9 c545 c558 c559
private def c561 : Certificate 15 105 := .split 8 c543 c544 c560
private def c562 : Certificate 15 105 := .bad {0,4,7}
private def c563 : Certificate 15 105 := .bad {0,4,7}
private def c564 : Certificate 15 105 := .split 7 c561 c562 c563
private def c565 : Certificate 15 105 := .bad {3,4,5}
private def c566 : Certificate 15 105 := .split 5 c542 c564 c565
private def c567 : Certificate 15 105 := .bad {3,4,5}
private def c568 : Certificate 15 105 := .bad {1,5,8}
private def c569 : Certificate 15 105 := .bad {1,5,8}
private def c570 : Certificate 15 105 := .bad {3,4,9}
private def c571 : Certificate 15 105 := .bad {0,4,11}
private def c572 : Certificate 15 105 := .bad {0,4,11}
private def c573 : Certificate 15 105 := .bad {1,5,12}
private def c574 : Certificate 15 105 := .bad {1,5,12}
private def c575 : Certificate 15 105 := .bad {3,4,13}
private def c576 : Certificate 15 105 := .bad {3,4,13}
private def c577 : Certificate 15 105 := .bad {6,7,14}
private def c578 : Certificate 15 105 := .leaf 99
private def c579 : Certificate 15 105 := .bad {6,7,14}
private def c580 : Certificate 15 105 := .split 14 c577 c578 c579
private def c581 : Certificate 15 105 := .split 13 c575 c576 c580
private def c582 : Certificate 15 105 := .split 12 c573 c574 c581
private def c583 : Certificate 15 105 := .split 11 c571 c572 c582
private def c584 : Certificate 15 105 := .bad {3,4,9}
private def c585 : Certificate 15 105 := .split 9 c570 c583 c584
private def c586 : Certificate 15 105 := .split 8 c568 c569 c585
private def c587 : Certificate 15 105 := .bad {0,4,7}
private def c588 : Certificate 15 105 := .bad {0,4,7}
private def c589 : Certificate 15 105 := .split 7 c586 c587 c588
private def c590 : Certificate 15 105 := .bad {3,4,5}
private def c591 : Certificate 15 105 := .split 5 c567 c589 c590
private def c592 : Certificate 15 105 := .bad {0,4,11}
private def c593 : Certificate 15 105 := .bad {6,7,9}
private def c594 : Certificate 15 105 := .leaf 54
private def c595 : Certificate 15 105 := .bad {6,8,14}
private def c596 : Certificate 15 105 := .bad {6,8,14}
private def c597 : Certificate 15 105 := .split 14 c594 c595 c596
private def c598 : Certificate 15 105 := .bad {1,8,12}
private def c599 : Certificate 15 105 := .bad {1,8,12}
private def c600 : Certificate 15 105 := .split 12 c597 c598 c599
private def c601 : Certificate 15 105 := .bad {1,8,12}
private def c602 : Certificate 15 105 := .bad {6,8,14}
private def c603 : Certificate 15 105 := .bad {6,8,14}
private def c604 : Certificate 15 105 := .leaf 81
private def c605 : Certificate 15 105 := .split 14 c602 c603 c604
private def c606 : Certificate 15 105 := .bad {1,8,12}
private def c607 : Certificate 15 105 := .split 12 c601 c605 c606
private def c608 : Certificate 15 105 := .bad {1,8,12}
private def c609 : Certificate 15 105 := .bad {1,8,12}
private def c610 : Certificate 15 105 := .bad {6,8,14}
private def c611 : Certificate 15 105 := .leaf 30
private def c612 : Certificate 15 105 := .bad {6,8,14}
private def c613 : Certificate 15 105 := .split 14 c610 c611 c612
private def c614 : Certificate 15 105 := .split 12 c608 c609 c613
private def c615 : Certificate 15 105 := .split 8 c600 c607 c614
private def c616 : Certificate 15 105 := .bad {6,7,9}
private def c617 : Certificate 15 105 := .split 7 c593 c615 c616
private def c618 : Certificate 15 105 := .bad {3,5,9}
private def c619 : Certificate 15 105 := .bad {3,5,9}
private def c620 : Certificate 15 105 := .split 9 c617 c618 c619
private def c621 : Certificate 15 105 := .bad {1,5,8}
private def c622 : Certificate 15 105 := .bad {1,5,8}
private def c623 : Certificate 15 105 := .bad {3,5,9}
private def c624 : Certificate 15 105 := .bad {1,5,12}
private def c625 : Certificate 15 105 := .bad {1,5,12}
private def c626 : Certificate 15 105 := .bad {6,7,14}
private def c627 : Certificate 15 105 := .leaf 39
private def c628 : Certificate 15 105 := .bad {6,7,14}
private def c629 : Certificate 15 105 := .split 14 c626 c627 c628
private def c630 : Certificate 15 105 := .split 12 c624 c625 c629
private def c631 : Certificate 15 105 := .bad {6,7,9}
private def c632 : Certificate 15 105 := .bad {6,7,9}
private def c633 : Certificate 15 105 := .split 7 c630 c631 c632
private def c634 : Certificate 15 105 := .bad {3,5,9}
private def c635 : Certificate 15 105 := .split 9 c623 c633 c634
private def c636 : Certificate 15 105 := .split 8 c621 c622 c635
private def c637 : Certificate 15 105 := .bad {1,5,8}
private def c638 : Certificate 15 105 := .bad {1,5,8}
private def c639 : Certificate 15 105 := .bad {3,5,9}
private def c640 : Certificate 15 105 := .bad {3,5,9}
private def c641 : Certificate 15 105 := .bad {6,7,9}
private def c642 : Certificate 15 105 := .bad {6,7,9}
private def c643 : Certificate 15 105 := .bad {1,5,12}
private def c644 : Certificate 15 105 := .bad {1,5,12}
private def c645 : Certificate 15 105 := .bad {6,7,14}
private def c646 : Certificate 15 105 := .leaf 4
private def c647 : Certificate 15 105 := .bad {6,7,14}
private def c648 : Certificate 15 105 := .split 14 c645 c646 c647
private def c649 : Certificate 15 105 := .split 12 c643 c644 c648
private def c650 : Certificate 15 105 := .split 7 c641 c642 c649
private def c651 : Certificate 15 105 := .split 9 c639 c640 c650
private def c652 : Certificate 15 105 := .split 8 c637 c638 c651
private def c653 : Certificate 15 105 := .split 5 c620 c636 c652
private def c654 : Certificate 15 105 := .bad {3,4,13}
private def c655 : Certificate 15 105 := .bad {3,4,13}
private def c656 : Certificate 15 105 := .split 13 c653 c654 c655
private def c657 : Certificate 15 105 := .bad {0,4,11}
private def c658 : Certificate 15 105 := .split 11 c592 c656 c657
private def c659 : Certificate 15 105 := .split 4 c566 c591 c658
private def c660 : Certificate 15 105 := .bad {0,1,10}
private def c661 : Certificate 15 105 := .split 10 c541 c659 c660
private def c662 : Certificate 15 105 := .bad {0,1,6}
private def c663 : Certificate 15 105 := .split 6 c540 c661 c662
private def c664 : Certificate 15 105 := .split 3 c538 c539 c663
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
private def c690 : Certificate 15 105 := .bad {0,4,11}
private def c691 : Certificate 15 105 := .bad {0,4,11}
private def c692 : Certificate 15 105 := .split 11 c689 c690 c691
private def c693 : Certificate 15 105 := .bad {1,5,8}
private def c694 : Certificate 15 105 := .bad {1,5,8}
private def c695 : Certificate 15 105 := .split 8 c692 c693 c694
private def c696 : Certificate 15 105 := .bad {0,4,7}
private def c697 : Certificate 15 105 := .bad {0,4,7}
private def c698 : Certificate 15 105 := .split 7 c695 c696 c697
private def c699 : Certificate 15 105 := .bad {3,4,5}
private def c700 : Certificate 15 105 := .bad {3,4,5}
private def c701 : Certificate 15 105 := .split 5 c698 c699 c700
private def c702 : Certificate 15 105 := .bad {3,4,5}
private def c703 : Certificate 15 105 := .bad {3,4,9}
private def c704 : Certificate 15 105 := .bad {3,4,9}
private def c705 : Certificate 15 105 := .bad {0,4,11}
private def c706 : Certificate 15 105 := .bad {0,4,11}
private def c707 : Certificate 15 105 := .bad {1,5,12}
private def c708 : Certificate 15 105 := .bad {1,5,12}
private def c709 : Certificate 15 105 := .bad {3,4,13}
private def c710 : Certificate 15 105 := .bad {3,4,13}
private def c711 : Certificate 15 105 := .bad {6,9,14}
private def c712 : Certificate 15 105 := .bad {6,9,14}
private def c713 : Certificate 15 105 := .leaf 93
private def c714 : Certificate 15 105 := .split 14 c711 c712 c713
private def c715 : Certificate 15 105 := .split 13 c709 c710 c714
private def c716 : Certificate 15 105 := .split 12 c707 c708 c715
private def c717 : Certificate 15 105 := .split 11 c705 c706 c716
private def c718 : Certificate 15 105 := .split 9 c703 c704 c717
private def c719 : Certificate 15 105 := .bad {1,5,8}
private def c720 : Certificate 15 105 := .bad {1,5,8}
private def c721 : Certificate 15 105 := .split 8 c718 c719 c720
private def c722 : Certificate 15 105 := .bad {0,4,7}
private def c723 : Certificate 15 105 := .bad {0,4,7}
private def c724 : Certificate 15 105 := .split 7 c721 c722 c723
private def c725 : Certificate 15 105 := .bad {3,4,5}
private def c726 : Certificate 15 105 := .split 5 c702 c724 c725
private def c727 : Certificate 15 105 := .bad {3,4,5}
private def c728 : Certificate 15 105 := .bad {3,4,5}
private def c729 : Certificate 15 105 := .bad {3,4,9}
private def c730 : Certificate 15 105 := .bad {3,4,9}
private def c731 : Certificate 15 105 := .bad {0,4,11}
private def c732 : Certificate 15 105 := .bad {1,5,12}
private def c733 : Certificate 15 105 := .bad {3,4,13}
private def c734 : Certificate 15 105 := .bad {3,4,13}
private def c735 : Certificate 15 105 := .bad {6,9,14}
private def c736 : Certificate 15 105 := .bad {6,9,14}
private def c737 : Certificate 15 105 := .leaf 18
private def c738 : Certificate 15 105 := .bad {6,7,8}
private def c739 : Certificate 15 105 := .bad {6,7,8}
private def c740 : Certificate 15 105 := .split 8 c737 c738 c739
private def c741 : Certificate 15 105 := .bad {6,7,8}
private def c742 : Certificate 15 105 := .leaf 75
private def c743 : Certificate 15 105 := .bad {6,7,8}
private def c744 : Certificate 15 105 := .split 8 c741 c742 c743
private def c745 : Certificate 15 105 := .bad {6,7,8}
private def c746 : Certificate 15 105 := .bad {6,7,8}
private def c747 : Certificate 15 105 := .leaf 12
private def c748 : Certificate 15 105 := .split 8 c745 c746 c747
private def c749 : Certificate 15 105 := .split 7 c740 c744 c748
private def c750 : Certificate 15 105 := .split 14 c735 c736 c749
private def c751 : Certificate 15 105 := .split 13 c733 c734 c750
private def c752 : Certificate 15 105 := .bad {1,5,12}
private def c753 : Certificate 15 105 := .split 12 c732 c751 c752
private def c754 : Certificate 15 105 := .bad {0,4,11}
private def c755 : Certificate 15 105 := .split 11 c731 c753 c754
private def c756 : Certificate 15 105 := .split 9 c729 c730 c755
private def c757 : Certificate 15 105 := .split 5 c727 c728 c756
private def c758 : Certificate 15 105 := .split 4 c701 c726 c757
private def c759 : Certificate 15 105 := .bad {0,3,10}
private def c760 : Certificate 15 105 := .bad {0,3,10}
private def c761 : Certificate 15 105 := .split 10 c758 c759 c760
private def c762 : Certificate 15 105 := .bad {0,3,10}
private def c763 : Certificate 15 105 := .bad {0,3,10}
private def c764 : Certificate 15 105 := .bad {3,4,5}
private def c765 : Certificate 15 105 := .bad {3,4,5}
private def c766 : Certificate 15 105 := .bad {3,4,9}
private def c767 : Certificate 15 105 := .bad {1,5,12}
private def c768 : Certificate 15 105 := .bad {3,4,13}
private def c769 : Certificate 15 105 := .bad {6,9,14}
private def c770 : Certificate 15 105 := .leaf 64
private def c771 : Certificate 15 105 := .bad {6,9,14}
private def c772 : Certificate 15 105 := .split 14 c769 c770 c771
private def c773 : Certificate 15 105 := .bad {3,4,13}
private def c774 : Certificate 15 105 := .split 13 c768 c772 c773
private def c775 : Certificate 15 105 := .bad {1,5,12}
private def c776 : Certificate 15 105 := .split 12 c767 c774 c775
private def c777 : Certificate 15 105 := .bad {0,4,11}
private def c778 : Certificate 15 105 := .bad {0,4,11}
private def c779 : Certificate 15 105 := .split 11 c776 c777 c778
private def c780 : Certificate 15 105 := .bad {3,4,9}
private def c781 : Certificate 15 105 := .split 9 c766 c779 c780
private def c782 : Certificate 15 105 := .bad {6,7,8}
private def c783 : Certificate 15 105 := .bad {6,7,8}
private def c784 : Certificate 15 105 := .split 8 c781 c782 c783
private def c785 : Certificate 15 105 := .bad {0,4,7}
private def c786 : Certificate 15 105 := .bad {0,4,7}
private def c787 : Certificate 15 105 := .split 7 c784 c785 c786
private def c788 : Certificate 15 105 := .split 5 c764 c765 c787
private def c789 : Certificate 15 105 := .bad {0,4,11}
private def c790 : Certificate 15 105 := .bad {0,4,11}
private def c791 : Certificate 15 105 := .leaf 58
private def c792 : Certificate 15 105 := .bad {3,5,13}
private def c793 : Certificate 15 105 := .bad {3,5,13}
private def c794 : Certificate 15 105 := .split 13 c791 c792 c793
private def c795 : Certificate 15 105 := .bad {1,5,12}
private def c796 : Certificate 15 105 := .bad {1,5,12}
private def c797 : Certificate 15 105 := .split 12 c794 c795 c796
private def c798 : Certificate 15 105 := .bad {1,5,12}
private def c799 : Certificate 15 105 := .bad {1,5,12}
private def c800 : Certificate 15 105 := .bad {3,5,13}
private def c801 : Certificate 15 105 := .bad {3,5,13}
private def c802 : Certificate 15 105 := .leaf 97
private def c803 : Certificate 15 105 := .split 13 c800 c801 c802
private def c804 : Certificate 15 105 := .split 12 c798 c799 c803
private def c805 : Certificate 15 105 := .bad {1,5,12}
private def c806 : Certificate 15 105 := .bad {3,5,13}
private def c807 : Certificate 15 105 := .leaf 37
private def c808 : Certificate 15 105 := .bad {3,5,13}
private def c809 : Certificate 15 105 := .split 13 c806 c807 c808
private def c810 : Certificate 15 105 := .bad {1,5,12}
private def c811 : Certificate 15 105 := .split 12 c805 c809 c810
private def c812 : Certificate 15 105 := .split 5 c797 c804 c811
private def c813 : Certificate 15 105 := .bad {6,9,14}
private def c814 : Certificate 15 105 := .bad {6,9,14}
private def c815 : Certificate 15 105 := .split 14 c812 c813 c814
private def c816 : Certificate 15 105 := .split 11 c789 c790 c815
private def c817 : Certificate 15 105 := .bad {3,4,9}
private def c818 : Certificate 15 105 := .bad {3,4,9}
private def c819 : Certificate 15 105 := .split 9 c816 c817 c818
private def c820 : Certificate 15 105 := .bad {6,7,8}
private def c821 : Certificate 15 105 := .bad {6,7,8}
private def c822 : Certificate 15 105 := .split 8 c819 c820 c821
private def c823 : Certificate 15 105 := .bad {0,4,7}
private def c824 : Certificate 15 105 := .bad {0,4,7}
private def c825 : Certificate 15 105 := .split 7 c822 c823 c824
private def c826 : Certificate 15 105 := .bad {3,4,5}
private def c827 : Certificate 15 105 := .bad {3,4,5}
private def c828 : Certificate 15 105 := .bad {3,4,9}
private def c829 : Certificate 15 105 := .bad {3,4,9}
private def c830 : Certificate 15 105 := .bad {0,4,11}
private def c831 : Certificate 15 105 := .bad {1,5,12}
private def c832 : Certificate 15 105 := .bad {3,4,13}
private def c833 : Certificate 15 105 := .bad {6,9,14}
private def c834 : Certificate 15 105 := .bad {6,9,14}
private def c835 : Certificate 15 105 := .leaf 20
private def c836 : Certificate 15 105 := .bad {6,7,8}
private def c837 : Certificate 15 105 := .bad {6,7,8}
private def c838 : Certificate 15 105 := .split 8 c835 c836 c837
private def c839 : Certificate 15 105 := .bad {6,7,8}
private def c840 : Certificate 15 105 := .leaf 77
private def c841 : Certificate 15 105 := .bad {6,7,8}
private def c842 : Certificate 15 105 := .split 8 c839 c840 c841
private def c843 : Certificate 15 105 := .bad {6,7,8}
private def c844 : Certificate 15 105 := .bad {6,7,8}
private def c845 : Certificate 15 105 := .leaf 14
private def c846 : Certificate 15 105 := .split 8 c843 c844 c845
private def c847 : Certificate 15 105 := .split 7 c838 c842 c846
private def c848 : Certificate 15 105 := .split 14 c833 c834 c847
private def c849 : Certificate 15 105 := .bad {3,4,13}
private def c850 : Certificate 15 105 := .split 13 c832 c848 c849
private def c851 : Certificate 15 105 := .bad {1,5,12}
private def c852 : Certificate 15 105 := .split 12 c831 c850 c851
private def c853 : Certificate 15 105 := .bad {0,4,11}
private def c854 : Certificate 15 105 := .split 11 c830 c852 c853
private def c855 : Certificate 15 105 := .split 9 c828 c829 c854
private def c856 : Certificate 15 105 := .split 5 c826 c827 c855
private def c857 : Certificate 15 105 := .split 4 c788 c825 c856
private def c858 : Certificate 15 105 := .split 10 c762 c763 c857
private def c859 : Certificate 15 105 := .bad {0,3,10}
private def c860 : Certificate 15 105 := .bad {3,4,5}
private def c861 : Certificate 15 105 := .bad {3,4,9}
private def c862 : Certificate 15 105 := .bad {1,5,12}
private def c863 : Certificate 15 105 := .bad {1,5,12}
private def c864 : Certificate 15 105 := .bad {3,4,13}
private def c865 : Certificate 15 105 := .bad {6,9,14}
private def c866 : Certificate 15 105 := .leaf 73
private def c867 : Certificate 15 105 := .bad {6,9,14}
private def c868 : Certificate 15 105 := .split 14 c865 c866 c867
private def c869 : Certificate 15 105 := .bad {3,4,13}
private def c870 : Certificate 15 105 := .split 13 c864 c868 c869
private def c871 : Certificate 15 105 := .split 12 c862 c863 c870
private def c872 : Certificate 15 105 := .bad {0,4,11}
private def c873 : Certificate 15 105 := .bad {0,4,11}
private def c874 : Certificate 15 105 := .split 11 c871 c872 c873
private def c875 : Certificate 15 105 := .bad {3,4,9}
private def c876 : Certificate 15 105 := .split 9 c861 c874 c875
private def c877 : Certificate 15 105 := .bad {1,5,8}
private def c878 : Certificate 15 105 := .bad {1,5,8}
private def c879 : Certificate 15 105 := .split 8 c876 c877 c878
private def c880 : Certificate 15 105 := .bad {0,4,7}
private def c881 : Certificate 15 105 := .bad {0,4,7}
private def c882 : Certificate 15 105 := .split 7 c879 c880 c881
private def c883 : Certificate 15 105 := .bad {3,4,5}
private def c884 : Certificate 15 105 := .split 5 c860 c882 c883
private def c885 : Certificate 15 105 := .bad {3,4,5}
private def c886 : Certificate 15 105 := .bad {3,4,9}
private def c887 : Certificate 15 105 := .bad {0,4,11}
private def c888 : Certificate 15 105 := .bad {0,4,11}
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
private def c902 : Certificate 15 105 := .bad {1,5,8}
private def c903 : Certificate 15 105 := .bad {1,5,8}
private def c904 : Certificate 15 105 := .split 8 c901 c902 c903
private def c905 : Certificate 15 105 := .bad {0,4,7}
private def c906 : Certificate 15 105 := .bad {0,4,7}
private def c907 : Certificate 15 105 := .split 7 c904 c905 c906
private def c908 : Certificate 15 105 := .bad {3,4,5}
private def c909 : Certificate 15 105 := .split 5 c885 c907 c908
private def c910 : Certificate 15 105 := .bad {0,4,11}
private def c911 : Certificate 15 105 := .leaf 49
private def c912 : Certificate 15 105 := .bad {6,9,14}
private def c913 : Certificate 15 105 := .bad {6,9,14}
private def c914 : Certificate 15 105 := .split 14 c911 c912 c913
private def c915 : Certificate 15 105 := .bad {1,5,12}
private def c916 : Certificate 15 105 := .bad {1,5,12}
private def c917 : Certificate 15 105 := .split 12 c914 c915 c916
private def c918 : Certificate 15 105 := .bad {3,5,9}
private def c919 : Certificate 15 105 := .bad {3,5,9}
private def c920 : Certificate 15 105 := .split 9 c917 c918 c919
private def c921 : Certificate 15 105 := .bad {6,7,8}
private def c922 : Certificate 15 105 := .bad {6,7,8}
private def c923 : Certificate 15 105 := .split 7 c920 c921 c922
private def c924 : Certificate 15 105 := .bad {1,5,8}
private def c925 : Certificate 15 105 := .bad {1,5,8}
private def c926 : Certificate 15 105 := .split 8 c923 c924 c925
private def c927 : Certificate 15 105 := .bad {3,5,9}
private def c928 : Certificate 15 105 := .bad {1,5,12}
private def c929 : Certificate 15 105 := .bad {1,5,12}
private def c930 : Certificate 15 105 := .bad {6,9,14}
private def c931 : Certificate 15 105 := .leaf 40
private def c932 : Certificate 15 105 := .bad {6,9,14}
private def c933 : Certificate 15 105 := .split 14 c930 c931 c932
private def c934 : Certificate 15 105 := .split 12 c928 c929 c933
private def c935 : Certificate 15 105 := .bad {3,5,9}
private def c936 : Certificate 15 105 := .split 9 c927 c934 c935
private def c937 : Certificate 15 105 := .bad {6,7,8}
private def c938 : Certificate 15 105 := .bad {6,7,8}
private def c939 : Certificate 15 105 := .split 7 c936 c937 c938
private def c940 : Certificate 15 105 := .bad {1,5,8}
private def c941 : Certificate 15 105 := .bad {1,5,8}
private def c942 : Certificate 15 105 := .split 8 c939 c940 c941
private def c943 : Certificate 15 105 := .bad {3,5,9}
private def c944 : Certificate 15 105 := .bad {3,5,9}
private def c945 : Certificate 15 105 := .bad {1,5,12}
private def c946 : Certificate 15 105 := .bad {6,9,14}
private def c947 : Certificate 15 105 := .bad {6,9,14}
private def c948 : Certificate 15 105 := .leaf 19
private def c949 : Certificate 15 105 := .bad {6,7,8}
private def c950 : Certificate 15 105 := .bad {6,7,8}
private def c951 : Certificate 15 105 := .split 8 c948 c949 c950
private def c952 : Certificate 15 105 := .bad {6,7,8}
private def c953 : Certificate 15 105 := .leaf 76
private def c954 : Certificate 15 105 := .bad {6,7,8}
private def c955 : Certificate 15 105 := .split 8 c952 c953 c954
private def c956 : Certificate 15 105 := .bad {6,7,8}
private def c957 : Certificate 15 105 := .bad {6,7,8}
private def c958 : Certificate 15 105 := .leaf 13
private def c959 : Certificate 15 105 := .split 8 c956 c957 c958
private def c960 : Certificate 15 105 := .split 7 c951 c955 c959
private def c961 : Certificate 15 105 := .split 14 c946 c947 c960
private def c962 : Certificate 15 105 := .bad {1,5,12}
private def c963 : Certificate 15 105 := .split 12 c945 c961 c962
private def c964 : Certificate 15 105 := .split 9 c943 c944 c963
private def c965 : Certificate 15 105 := .split 5 c926 c942 c964
private def c966 : Certificate 15 105 := .bad {3,4,13}
private def c967 : Certificate 15 105 := .bad {3,4,13}
private def c968 : Certificate 15 105 := .split 13 c965 c966 c967
private def c969 : Certificate 15 105 := .bad {0,4,11}
private def c970 : Certificate 15 105 := .split 11 c910 c968 c969
private def c971 : Certificate 15 105 := .split 4 c884 c909 c970
private def c972 : Certificate 15 105 := .bad {0,3,10}
private def c973 : Certificate 15 105 := .split 10 c859 c971 c972
private def c974 : Certificate 15 105 := .split 3 c761 c858 c973
private def c975 : Certificate 15 105 := .bad {0,1,6}
private def c976 : Certificate 15 105 := .bad {0,1,6}
private def c977 : Certificate 15 105 := .split 6 c974 c975 c976
private def c978 : Certificate 15 105 := .bad {0,1,3}
private def c979 : Certificate 15 105 := .bad {0,1,3}
private def c980 : Certificate 15 105 := .bad {0,1,6}
private def c981 : Certificate 15 105 := .bad {0,1,6}
private def c982 : Certificate 15 105 := .bad {0,1,10}
private def c983 : Certificate 15 105 := .bad {3,4,5}
private def c984 : Certificate 15 105 := .bad {1,5,8}
private def c985 : Certificate 15 105 := .bad {3,4,9}
private def c986 : Certificate 15 105 := .bad {10,11,12}
private def c987 : Certificate 15 105 := .bad {10,11,12}
private def c988 : Certificate 15 105 := .bad {3,4,13}
private def c989 : Certificate 15 105 := .bad {6,7,14}
private def c990 : Certificate 15 105 := .leaf 74
private def c991 : Certificate 15 105 := .bad {6,7,14}
private def c992 : Certificate 15 105 := .split 14 c989 c990 c991
private def c993 : Certificate 15 105 := .bad {3,4,13}
private def c994 : Certificate 15 105 := .split 13 c988 c992 c993
private def c995 : Certificate 15 105 := .split 12 c986 c987 c994
private def c996 : Certificate 15 105 := .bad {0,4,11}
private def c997 : Certificate 15 105 := .bad {0,4,11}
private def c998 : Certificate 15 105 := .split 11 c995 c996 c997
private def c999 : Certificate 15 105 := .bad {3,4,9}
private def c1000 : Certificate 15 105 := .split 9 c985 c998 c999
private def c1001 : Certificate 15 105 := .bad {1,5,8}
private def c1002 : Certificate 15 105 := .split 8 c984 c1000 c1001
private def c1003 : Certificate 15 105 := .bad {0,4,7}
private def c1004 : Certificate 15 105 := .bad {0,4,7}
private def c1005 : Certificate 15 105 := .split 7 c1002 c1003 c1004
private def c1006 : Certificate 15 105 := .bad {3,4,5}
private def c1007 : Certificate 15 105 := .split 5 c983 c1005 c1006
private def c1008 : Certificate 15 105 := .bad {3,4,5}
private def c1009 : Certificate 15 105 := .bad {1,5,8}
private def c1010 : Certificate 15 105 := .bad {3,4,9}
private def c1011 : Certificate 15 105 := .bad {0,4,11}
private def c1012 : Certificate 15 105 := .bad {0,4,11}
private def c1013 : Certificate 15 105 := .bad {10,11,12}
private def c1014 : Certificate 15 105 := .bad {10,11,12}
private def c1015 : Certificate 15 105 := .bad {3,4,13}
private def c1016 : Certificate 15 105 := .bad {3,4,13}
private def c1017 : Certificate 15 105 := .bad {6,7,14}
private def c1018 : Certificate 15 105 := .leaf 101
private def c1019 : Certificate 15 105 := .bad {6,7,14}
private def c1020 : Certificate 15 105 := .split 14 c1017 c1018 c1019
private def c1021 : Certificate 15 105 := .split 13 c1015 c1016 c1020
private def c1022 : Certificate 15 105 := .split 12 c1013 c1014 c1021
private def c1023 : Certificate 15 105 := .split 11 c1011 c1012 c1022
private def c1024 : Certificate 15 105 := .bad {3,4,9}
private def c1025 : Certificate 15 105 := .split 9 c1010 c1023 c1024
private def c1026 : Certificate 15 105 := .bad {1,5,8}
private def c1027 : Certificate 15 105 := .split 8 c1009 c1025 c1026
private def c1028 : Certificate 15 105 := .bad {0,4,7}
private def c1029 : Certificate 15 105 := .bad {0,4,7}
private def c1030 : Certificate 15 105 := .split 7 c1027 c1028 c1029
private def c1031 : Certificate 15 105 := .bad {3,4,5}
private def c1032 : Certificate 15 105 := .split 5 c1008 c1030 c1031
private def c1033 : Certificate 15 105 := .bad {0,4,11}
private def c1034 : Certificate 15 105 := .bad {6,7,8}
private def c1035 : Certificate 15 105 := .bad {6,7,8}
private def c1036 : Certificate 15 105 := .leaf 47
private def c1037 : Certificate 15 105 := .bad {6,7,14}
private def c1038 : Certificate 15 105 := .bad {6,7,14}
private def c1039 : Certificate 15 105 := .split 14 c1036 c1037 c1038
private def c1040 : Certificate 15 105 := .bad {1,5,12}
private def c1041 : Certificate 15 105 := .bad {1,5,12}
private def c1042 : Certificate 15 105 := .split 12 c1039 c1040 c1041
private def c1043 : Certificate 15 105 := .bad {3,5,9}
private def c1044 : Certificate 15 105 := .bad {3,5,9}
private def c1045 : Certificate 15 105 := .split 9 c1042 c1043 c1044
private def c1046 : Certificate 15 105 := .split 7 c1034 c1035 c1045
private def c1047 : Certificate 15 105 := .bad {1,5,8}
private def c1048 : Certificate 15 105 := .bad {1,5,8}
private def c1049 : Certificate 15 105 := .split 8 c1046 c1047 c1048
private def c1050 : Certificate 15 105 := .bad {1,5,8}
private def c1051 : Certificate 15 105 := .bad {3,5,9}
private def c1052 : Certificate 15 105 := .bad {6,7,14}
private def c1053 : Certificate 15 105 := .bad {10,12,14}
private def c1054 : Certificate 15 105 := .bad {10,12,14}
private def c1055 : Certificate 15 105 := .leaf 41
private def c1056 : Certificate 15 105 := .split 12 c1053 c1054 c1055
private def c1057 : Certificate 15 105 := .bad {6,7,14}
private def c1058 : Certificate 15 105 := .split 14 c1052 c1056 c1057
private def c1059 : Certificate 15 105 := .bad {6,7,14}
private def c1060 : Certificate 15 105 := .bad {6,7,14}
private def c1061 : Certificate 15 105 := .bad {10,12,14}
private def c1062 : Certificate 15 105 := .leaf 80
private def c1063 : Certificate 15 105 := .bad {10,12,14}
private def c1064 : Certificate 15 105 := .split 12 c1061 c1062 c1063
private def c1065 : Certificate 15 105 := .split 14 c1059 c1060 c1064
private def c1066 : Certificate 15 105 := .leaf 26
private def c1067 : Certificate 15 105 := .bad {10,12,14}
private def c1068 : Certificate 15 105 := .bad {10,12,14}
private def c1069 : Certificate 15 105 := .split 12 c1066 c1067 c1068
private def c1070 : Certificate 15 105 := .bad {6,7,14}
private def c1071 : Certificate 15 105 := .bad {6,7,14}
private def c1072 : Certificate 15 105 := .split 14 c1069 c1070 c1071
private def c1073 : Certificate 15 105 := .split 7 c1058 c1065 c1072
private def c1074 : Certificate 15 105 := .bad {3,5,9}
private def c1075 : Certificate 15 105 := .split 9 c1051 c1073 c1074
private def c1076 : Certificate 15 105 := .bad {1,5,8}
private def c1077 : Certificate 15 105 := .split 8 c1050 c1075 c1076
private def c1078 : Certificate 15 105 := .bad {1,5,8}
private def c1079 : Certificate 15 105 := .bad {1,5,8}
private def c1080 : Certificate 15 105 := .bad {6,7,8}
private def c1081 : Certificate 15 105 := .bad {6,7,8}
private def c1082 : Certificate 15 105 := .bad {3,5,9}
private def c1083 : Certificate 15 105 := .bad {3,5,9}
private def c1084 : Certificate 15 105 := .leaf 8
private def c1085 : Certificate 15 105 := .bad {6,7,14}
private def c1086 : Certificate 15 105 := .bad {6,7,14}
private def c1087 : Certificate 15 105 := .split 14 c1084 c1085 c1086
private def c1088 : Certificate 15 105 := .bad {1,5,12}
private def c1089 : Certificate 15 105 := .bad {1,5,12}
private def c1090 : Certificate 15 105 := .split 12 c1087 c1088 c1089
private def c1091 : Certificate 15 105 := .split 9 c1082 c1083 c1090
private def c1092 : Certificate 15 105 := .split 7 c1080 c1081 c1091
private def c1093 : Certificate 15 105 := .split 8 c1078 c1079 c1092
private def c1094 : Certificate 15 105 := .split 5 c1049 c1077 c1093
private def c1095 : Certificate 15 105 := .bad {3,4,13}
private def c1096 : Certificate 15 105 := .bad {3,4,13}
private def c1097 : Certificate 15 105 := .split 13 c1094 c1095 c1096
private def c1098 : Certificate 15 105 := .bad {0,4,11}
private def c1099 : Certificate 15 105 := .split 11 c1033 c1097 c1098
private def c1100 : Certificate 15 105 := .split 4 c1007 c1032 c1099
private def c1101 : Certificate 15 105 := .bad {0,1,10}
private def c1102 : Certificate 15 105 := .split 10 c982 c1100 c1101
private def c1103 : Certificate 15 105 := .split 6 c980 c981 c1102
private def c1104 : Certificate 15 105 := .split 3 c978 c979 c1103
private def c1105 : Certificate 15 105 := .split 1 c664 c977 c1104
private def c1106 : Certificate 15 105 := .bad {0,1,3}
private def c1107 : Certificate 15 105 := .bad {0,1,6}
private def c1108 : Certificate 15 105 := .bad {0,1,10}
private def c1109 : Certificate 15 105 := .bad {3,4,5}
private def c1110 : Certificate 15 105 := .bad {3,4,5}
private def c1111 : Certificate 15 105 := .bad {1,5,8}
private def c1112 : Certificate 15 105 := .bad {1,5,8}
private def c1113 : Certificate 15 105 := .bad {3,4,9}
private def c1114 : Certificate 15 105 := .bad {1,5,12}
private def c1115 : Certificate 15 105 := .bad {1,5,12}
private def c1116 : Certificate 15 105 := .bad {3,4,13}
private def c1117 : Certificate 15 105 := .bad {6,7,14}
private def c1118 : Certificate 15 105 := .leaf 60
private def c1119 : Certificate 15 105 := .bad {6,7,14}
private def c1120 : Certificate 15 105 := .split 14 c1117 c1118 c1119
private def c1121 : Certificate 15 105 := .bad {3,4,13}
private def c1122 : Certificate 15 105 := .split 13 c1116 c1120 c1121
private def c1123 : Certificate 15 105 := .split 12 c1114 c1115 c1122
private def c1124 : Certificate 15 105 := .bad {0,4,11}
private def c1125 : Certificate 15 105 := .bad {0,4,11}
private def c1126 : Certificate 15 105 := .split 11 c1123 c1124 c1125
private def c1127 : Certificate 15 105 := .bad {3,4,9}
private def c1128 : Certificate 15 105 := .split 9 c1113 c1126 c1127
private def c1129 : Certificate 15 105 := .split 8 c1111 c1112 c1128
private def c1130 : Certificate 15 105 := .bad {0,4,7}
private def c1131 : Certificate 15 105 := .bad {0,4,7}
private def c1132 : Certificate 15 105 := .split 7 c1129 c1130 c1131
private def c1133 : Certificate 15 105 := .split 5 c1109 c1110 c1132
private def c1134 : Certificate 15 105 := .bad {0,4,7}
private def c1135 : Certificate 15 105 := .bad {10,11,13}
private def c1136 : Certificate 15 105 := .leaf 56
private def c1137 : Certificate 15 105 := .bad {6,8,14}
private def c1138 : Certificate 15 105 := .bad {6,8,14}
private def c1139 : Certificate 15 105 := .split 14 c1136 c1137 c1138
private def c1140 : Certificate 15 105 := .bad {1,8,12}
private def c1141 : Certificate 15 105 := .bad {1,8,12}
private def c1142 : Certificate 15 105 := .split 12 c1139 c1140 c1141
private def c1143 : Certificate 15 105 := .bad {1,8,12}
private def c1144 : Certificate 15 105 := .bad {6,8,14}
private def c1145 : Certificate 15 105 := .bad {6,8,14}
private def c1146 : Certificate 15 105 := .leaf 83
private def c1147 : Certificate 15 105 := .split 14 c1144 c1145 c1146
private def c1148 : Certificate 15 105 := .bad {1,8,12}
private def c1149 : Certificate 15 105 := .split 12 c1143 c1147 c1148
private def c1150 : Certificate 15 105 := .bad {1,8,12}
private def c1151 : Certificate 15 105 := .bad {1,8,12}
private def c1152 : Certificate 15 105 := .bad {6,8,14}
private def c1153 : Certificate 15 105 := .leaf 32
private def c1154 : Certificate 15 105 := .bad {6,8,14}
private def c1155 : Certificate 15 105 := .split 14 c1152 c1153 c1154
private def c1156 : Certificate 15 105 := .split 12 c1150 c1151 c1155
private def c1157 : Certificate 15 105 := .split 8 c1142 c1149 c1156
private def c1158 : Certificate 15 105 := .bad {10,11,13}
private def c1159 : Certificate 15 105 := .split 11 c1135 c1157 c1158
private def c1160 : Certificate 15 105 := .bad {3,5,13}
private def c1161 : Certificate 15 105 := .bad {3,5,13}
private def c1162 : Certificate 15 105 := .split 13 c1159 c1160 c1161
private def c1163 : Certificate 15 105 := .bad {1,5,8}
private def c1164 : Certificate 15 105 := .bad {1,5,8}
private def c1165 : Certificate 15 105 := .bad {1,5,12}
private def c1166 : Certificate 15 105 := .bad {1,5,12}
private def c1167 : Certificate 15 105 := .bad {3,5,13}
private def c1168 : Certificate 15 105 := .bad {3,5,13}
private def c1169 : Certificate 15 105 := .bad {10,11,13}
private def c1170 : Certificate 15 105 := .bad {10,11,13}
private def c1171 : Certificate 15 105 := .bad {6,8,14}
private def c1172 : Certificate 15 105 := .leaf 94
private def c1173 : Certificate 15 105 := .bad {6,8,14}
private def c1174 : Certificate 15 105 := .split 14 c1171 c1172 c1173
private def c1175 : Certificate 15 105 := .split 11 c1169 c1170 c1174
private def c1176 : Certificate 15 105 := .split 13 c1167 c1168 c1175
private def c1177 : Certificate 15 105 := .split 12 c1165 c1166 c1176
private def c1178 : Certificate 15 105 := .split 8 c1163 c1164 c1177
private def c1179 : Certificate 15 105 := .bad {1,5,8}
private def c1180 : Certificate 15 105 := .bad {1,5,8}
private def c1181 : Certificate 15 105 := .bad {1,5,12}
private def c1182 : Certificate 15 105 := .bad {1,5,12}
private def c1183 : Certificate 15 105 := .bad {3,5,13}
private def c1184 : Certificate 15 105 := .bad {6,8,14}
private def c1185 : Certificate 15 105 := .leaf 21
private def c1186 : Certificate 15 105 := .bad {6,8,14}
private def c1187 : Certificate 15 105 := .split 14 c1184 c1185 c1186
private def c1188 : Certificate 15 105 := .bad {10,11,13}
private def c1189 : Certificate 15 105 := .bad {10,11,13}
private def c1190 : Certificate 15 105 := .split 11 c1187 c1188 c1189
private def c1191 : Certificate 15 105 := .bad {3,5,13}
private def c1192 : Certificate 15 105 := .split 13 c1183 c1190 c1191
private def c1193 : Certificate 15 105 := .split 12 c1181 c1182 c1192
private def c1194 : Certificate 15 105 := .split 8 c1179 c1180 c1193
private def c1195 : Certificate 15 105 := .split 5 c1162 c1178 c1194
private def c1196 : Certificate 15 105 := .bad {3,4,9}
private def c1197 : Certificate 15 105 := .bad {3,4,9}
private def c1198 : Certificate 15 105 := .split 9 c1195 c1196 c1197
private def c1199 : Certificate 15 105 := .bad {0,4,7}
private def c1200 : Certificate 15 105 := .split 7 c1134 c1198 c1199
private def c1201 : Certificate 15 105 := .bad {3,4,5}
private def c1202 : Certificate 15 105 := .bad {3,4,5}
private def c1203 : Certificate 15 105 := .bad {0,4,7}
private def c1204 : Certificate 15 105 := .bad {0,4,7}
private def c1205 : Certificate 15 105 := .bad {1,5,8}
private def c1206 : Certificate 15 105 := .bad {1,5,8}
private def c1207 : Certificate 15 105 := .bad {3,4,9}
private def c1208 : Certificate 15 105 := .bad {3,4,9}
private def c1209 : Certificate 15 105 := .bad {1,5,12}
private def c1210 : Certificate 15 105 := .bad {1,5,12}
private def c1211 : Certificate 15 105 := .bad {3,4,13}
private def c1212 : Certificate 15 105 := .bad {6,7,14}
private def c1213 : Certificate 15 105 := .leaf 9
private def c1214 : Certificate 15 105 := .bad {6,7,14}
private def c1215 : Certificate 15 105 := .split 14 c1212 c1213 c1214
private def c1216 : Certificate 15 105 := .bad {3,4,13}
private def c1217 : Certificate 15 105 := .split 13 c1211 c1215 c1216
private def c1218 : Certificate 15 105 := .split 12 c1209 c1210 c1217
private def c1219 : Certificate 15 105 := .bad {0,4,11}
private def c1220 : Certificate 15 105 := .bad {0,4,11}
private def c1221 : Certificate 15 105 := .split 11 c1218 c1219 c1220
private def c1222 : Certificate 15 105 := .split 9 c1207 c1208 c1221
private def c1223 : Certificate 15 105 := .split 8 c1205 c1206 c1222
private def c1224 : Certificate 15 105 := .split 7 c1203 c1204 c1223
private def c1225 : Certificate 15 105 := .split 5 c1201 c1202 c1224
private def c1226 : Certificate 15 105 := .split 4 c1133 c1200 c1225
private def c1227 : Certificate 15 105 := .bad {0,1,10}
private def c1228 : Certificate 15 105 := .split 10 c1108 c1226 c1227
private def c1229 : Certificate 15 105 := .bad {0,1,6}
private def c1230 : Certificate 15 105 := .split 6 c1107 c1228 c1229
private def c1231 : Certificate 15 105 := .bad {0,1,3}
private def c1232 : Certificate 15 105 := .split 3 c1106 c1230 c1231
private def c1233 : Certificate 15 105 := .bad {0,1,3}
private def c1234 : Certificate 15 105 := .bad {0,1,6}
private def c1235 : Certificate 15 105 := .bad {0,1,10}
private def c1236 : Certificate 15 105 := .bad {0,1,10}
private def c1237 : Certificate 15 105 := .bad {3,4,5}
private def c1238 : Certificate 15 105 := .bad {3,4,5}
private def c1239 : Certificate 15 105 := .bad {6,7,8}
private def c1240 : Certificate 15 105 := .bad {6,7,8}
private def c1241 : Certificate 15 105 := .bad {3,4,9}
private def c1242 : Certificate 15 105 := .bad {1,5,12}
private def c1243 : Certificate 15 105 := .bad {3,4,13}
private def c1244 : Certificate 15 105 := .bad {6,7,14}
private def c1245 : Certificate 15 105 := .leaf 62
private def c1246 : Certificate 15 105 := .bad {6,7,14}
private def c1247 : Certificate 15 105 := .split 14 c1244 c1245 c1246
private def c1248 : Certificate 15 105 := .bad {3,4,13}
private def c1249 : Certificate 15 105 := .split 13 c1243 c1247 c1248
private def c1250 : Certificate 15 105 := .bad {1,5,12}
private def c1251 : Certificate 15 105 := .split 12 c1242 c1249 c1250
private def c1252 : Certificate 15 105 := .bad {0,4,11}
private def c1253 : Certificate 15 105 := .bad {0,4,11}
private def c1254 : Certificate 15 105 := .split 11 c1251 c1252 c1253
private def c1255 : Certificate 15 105 := .bad {3,4,9}
private def c1256 : Certificate 15 105 := .split 9 c1241 c1254 c1255
private def c1257 : Certificate 15 105 := .split 8 c1239 c1240 c1256
private def c1258 : Certificate 15 105 := .bad {0,4,7}
private def c1259 : Certificate 15 105 := .bad {0,4,7}
private def c1260 : Certificate 15 105 := .split 7 c1257 c1258 c1259
private def c1261 : Certificate 15 105 := .split 5 c1237 c1238 c1260
private def c1262 : Certificate 15 105 := .bad {0,4,7}
private def c1263 : Certificate 15 105 := .bad {10,11,12}
private def c1264 : Certificate 15 105 := .bad {10,11,12}
private def c1265 : Certificate 15 105 := .leaf 59
private def c1266 : Certificate 15 105 := .bad {6,8,14}
private def c1267 : Certificate 15 105 := .bad {6,8,14}
private def c1268 : Certificate 15 105 := .split 14 c1265 c1266 c1267
private def c1269 : Certificate 15 105 := .bad {3,5,13}
private def c1270 : Certificate 15 105 := .bad {3,5,13}
private def c1271 : Certificate 15 105 := .split 13 c1268 c1269 c1270
private def c1272 : Certificate 15 105 := .split 11 c1263 c1264 c1271
private def c1273 : Certificate 15 105 := .bad {1,5,12}
private def c1274 : Certificate 15 105 := .bad {1,5,12}
private def c1275 : Certificate 15 105 := .split 12 c1272 c1273 c1274
private def c1276 : Certificate 15 105 := .bad {1,5,8}
private def c1277 : Certificate 15 105 := .bad {1,5,8}
private def c1278 : Certificate 15 105 := .split 8 c1275 c1276 c1277
private def c1279 : Certificate 15 105 := .bad {1,5,12}
private def c1280 : Certificate 15 105 := .bad {1,5,12}
private def c1281 : Certificate 15 105 := .bad {10,11,12}
private def c1282 : Certificate 15 105 := .bad {10,11,12}
private def c1283 : Certificate 15 105 := .bad {3,5,13}
private def c1284 : Certificate 15 105 := .bad {3,5,13}
private def c1285 : Certificate 15 105 := .leaf 98
private def c1286 : Certificate 15 105 := .bad {6,8,14}
private def c1287 : Certificate 15 105 := .bad {6,8,14}
private def c1288 : Certificate 15 105 := .split 14 c1285 c1286 c1287
private def c1289 : Certificate 15 105 := .split 13 c1283 c1284 c1288
private def c1290 : Certificate 15 105 := .split 11 c1281 c1282 c1289
private def c1291 : Certificate 15 105 := .split 12 c1279 c1280 c1290
private def c1292 : Certificate 15 105 := .bad {1,5,8}
private def c1293 : Certificate 15 105 := .bad {1,5,8}
private def c1294 : Certificate 15 105 := .split 8 c1291 c1292 c1293
private def c1295 : Certificate 15 105 := .bad {1,5,12}
private def c1296 : Certificate 15 105 := .bad {3,5,13}
private def c1297 : Certificate 15 105 := .bad {10,11,14}
private def c1298 : Certificate 15 105 := .bad {10,11,14}
private def c1299 : Certificate 15 105 := .leaf 38
private def c1300 : Certificate 15 105 := .split 11 c1297 c1298 c1299
private def c1301 : Certificate 15 105 := .bad {6,8,14}
private def c1302 : Certificate 15 105 := .bad {6,8,14}
private def c1303 : Certificate 15 105 := .split 14 c1300 c1301 c1302
private def c1304 : Certificate 15 105 := .bad {6,8,14}
private def c1305 : Certificate 15 105 := .bad {6,8,14}
private def c1306 : Certificate 15 105 := .bad {10,11,14}
private def c1307 : Certificate 15 105 := .leaf 79
private def c1308 : Certificate 15 105 := .bad {10,11,14}
private def c1309 : Certificate 15 105 := .split 11 c1306 c1307 c1308
private def c1310 : Certificate 15 105 := .split 14 c1304 c1305 c1309
private def c1311 : Certificate 15 105 := .bad {6,8,14}
private def c1312 : Certificate 15 105 := .leaf 23
private def c1313 : Certificate 15 105 := .bad {10,11,14}
private def c1314 : Certificate 15 105 := .bad {10,11,14}
private def c1315 : Certificate 15 105 := .split 11 c1312 c1313 c1314
private def c1316 : Certificate 15 105 := .bad {6,8,14}
private def c1317 : Certificate 15 105 := .split 14 c1311 c1315 c1316
private def c1318 : Certificate 15 105 := .split 8 c1303 c1310 c1317
private def c1319 : Certificate 15 105 := .bad {3,5,13}
private def c1320 : Certificate 15 105 := .split 13 c1296 c1318 c1319
private def c1321 : Certificate 15 105 := .bad {1,5,12}
private def c1322 : Certificate 15 105 := .split 12 c1295 c1320 c1321
private def c1323 : Certificate 15 105 := .split 5 c1278 c1294 c1322
private def c1324 : Certificate 15 105 := .bad {3,4,9}
private def c1325 : Certificate 15 105 := .bad {3,4,9}
private def c1326 : Certificate 15 105 := .split 9 c1323 c1324 c1325
private def c1327 : Certificate 15 105 := .bad {0,4,7}
private def c1328 : Certificate 15 105 := .split 7 c1262 c1326 c1327
private def c1329 : Certificate 15 105 := .bad {3,4,5}
private def c1330 : Certificate 15 105 := .bad {3,4,5}
private def c1331 : Certificate 15 105 := .bad {0,4,7}
private def c1332 : Certificate 15 105 := .bad {0,4,7}
private def c1333 : Certificate 15 105 := .bad {6,7,8}
private def c1334 : Certificate 15 105 := .bad {6,7,8}
private def c1335 : Certificate 15 105 := .bad {3,4,9}
private def c1336 : Certificate 15 105 := .bad {3,4,9}
private def c1337 : Certificate 15 105 := .bad {1,5,12}
private def c1338 : Certificate 15 105 := .bad {3,4,13}
private def c1339 : Certificate 15 105 := .bad {6,7,14}
private def c1340 : Certificate 15 105 := .leaf 11
private def c1341 : Certificate 15 105 := .bad {6,7,14}
private def c1342 : Certificate 15 105 := .split 14 c1339 c1340 c1341
private def c1343 : Certificate 15 105 := .bad {3,4,13}
private def c1344 : Certificate 15 105 := .split 13 c1338 c1342 c1343
private def c1345 : Certificate 15 105 := .bad {1,5,12}
private def c1346 : Certificate 15 105 := .split 12 c1337 c1344 c1345
private def c1347 : Certificate 15 105 := .bad {0,4,11}
private def c1348 : Certificate 15 105 := .bad {0,4,11}
private def c1349 : Certificate 15 105 := .split 11 c1346 c1347 c1348
private def c1350 : Certificate 15 105 := .split 9 c1335 c1336 c1349
private def c1351 : Certificate 15 105 := .split 8 c1333 c1334 c1350
private def c1352 : Certificate 15 105 := .split 7 c1331 c1332 c1351
private def c1353 : Certificate 15 105 := .split 5 c1329 c1330 c1352
private def c1354 : Certificate 15 105 := .split 4 c1261 c1328 c1353
private def c1355 : Certificate 15 105 := .split 10 c1235 c1236 c1354
private def c1356 : Certificate 15 105 := .bad {0,1,6}
private def c1357 : Certificate 15 105 := .split 6 c1234 c1355 c1356
private def c1358 : Certificate 15 105 := .bad {0,1,3}
private def c1359 : Certificate 15 105 := .split 3 c1233 c1357 c1358
private def c1360 : Certificate 15 105 := .leaf 51
private def c1361 : Certificate 15 105 := .bad {6,9,14}
private def c1362 : Certificate 15 105 := .bad {6,9,14}
private def c1363 : Certificate 15 105 := .split 14 c1360 c1361 c1362
private def c1364 : Certificate 15 105 := .bad {3,9,13}
private def c1365 : Certificate 15 105 := .bad {3,9,13}
private def c1366 : Certificate 15 105 := .split 13 c1363 c1364 c1365
private def c1367 : Certificate 15 105 := .bad {3,9,13}
private def c1368 : Certificate 15 105 := .bad {6,9,14}
private def c1369 : Certificate 15 105 := .leaf 66
private def c1370 : Certificate 15 105 := .bad {6,9,14}
private def c1371 : Certificate 15 105 := .split 14 c1368 c1369 c1370
private def c1372 : Certificate 15 105 := .bad {3,9,13}
private def c1373 : Certificate 15 105 := .split 13 c1367 c1371 c1372
private def c1374 : Certificate 15 105 := .bad {3,9,13}
private def c1375 : Certificate 15 105 := .bad {3,9,13}
private def c1376 : Certificate 15 105 := .bad {6,9,14}
private def c1377 : Certificate 15 105 := .bad {6,9,14}
private def c1378 : Certificate 15 105 := .leaf 27
private def c1379 : Certificate 15 105 := .split 14 c1376 c1377 c1378
private def c1380 : Certificate 15 105 := .split 13 c1374 c1375 c1379
private def c1381 : Certificate 15 105 := .split 9 c1366 c1373 c1380
private def c1382 : Certificate 15 105 := .bad {1,5,12}
private def c1383 : Certificate 15 105 := .bad {1,5,12}
private def c1384 : Certificate 15 105 := .split 12 c1381 c1382 c1383
private def c1385 : Certificate 15 105 := .bad {0,4,11}
private def c1386 : Certificate 15 105 := .bad {0,4,11}
private def c1387 : Certificate 15 105 := .split 11 c1384 c1385 c1386
private def c1388 : Certificate 15 105 := .bad {1,5,8}
private def c1389 : Certificate 15 105 := .bad {1,5,8}
private def c1390 : Certificate 15 105 := .split 8 c1387 c1388 c1389
private def c1391 : Certificate 15 105 := .bad {0,4,7}
private def c1392 : Certificate 15 105 := .bad {0,4,7}
private def c1393 : Certificate 15 105 := .split 7 c1390 c1391 c1392
private def c1394 : Certificate 15 105 := .bad {3,4,5}
private def c1395 : Certificate 15 105 := .bad {3,4,5}
private def c1396 : Certificate 15 105 := .split 5 c1393 c1394 c1395
private def c1397 : Certificate 15 105 := .bad {3,4,5}
private def c1398 : Certificate 15 105 := .bad {0,4,7}
private def c1399 : Certificate 15 105 := .bad {1,5,8}
private def c1400 : Certificate 15 105 := .bad {3,4,9}
private def c1401 : Certificate 15 105 := .bad {3,4,9}
private def c1402 : Certificate 15 105 := .bad {3,4,13}
private def c1403 : Certificate 15 105 := .bad {3,4,13}
private def c1404 : Certificate 15 105 := .bad {6,7,14}
private def c1405 : Certificate 15 105 := .bad {6,7,14}
private def c1406 : Certificate 15 105 := .leaf 42
private def c1407 : Certificate 15 105 := .bad {10,11,12}
private def c1408 : Certificate 15 105 := .bad {10,11,12}
private def c1409 : Certificate 15 105 := .split 12 c1406 c1407 c1408
private def c1410 : Certificate 15 105 := .bad {10,11,12}
private def c1411 : Certificate 15 105 := .leaf 87
private def c1412 : Certificate 15 105 := .bad {10,11,12}
private def c1413 : Certificate 15 105 := .split 12 c1410 c1411 c1412
private def c1414 : Certificate 15 105 := .bad {10,11,12}
private def c1415 : Certificate 15 105 := .bad {10,11,12}
private def c1416 : Certificate 15 105 := .leaf 102
private def c1417 : Certificate 15 105 := .split 12 c1414 c1415 c1416
private def c1418 : Certificate 15 105 := .split 11 c1409 c1413 c1417
private def c1419 : Certificate 15 105 := .split 14 c1404 c1405 c1418
private def c1420 : Certificate 15 105 := .split 13 c1402 c1403 c1419
private def c1421 : Certificate 15 105 := .split 9 c1400 c1401 c1420
private def c1422 : Certificate 15 105 := .bad {1,5,8}
private def c1423 : Certificate 15 105 := .split 8 c1399 c1421 c1422
private def c1424 : Certificate 15 105 := .bad {0,4,7}
private def c1425 : Certificate 15 105 := .split 7 c1398 c1423 c1424
private def c1426 : Certificate 15 105 := .bad {3,4,5}
private def c1427 : Certificate 15 105 := .split 5 c1397 c1425 c1426
private def c1428 : Certificate 15 105 := .bad {3,4,5}
private def c1429 : Certificate 15 105 := .bad {3,4,5}
private def c1430 : Certificate 15 105 := .bad {0,4,7}
private def c1431 : Certificate 15 105 := .bad {0,4,7}
private def c1432 : Certificate 15 105 := .bad {1,5,8}
private def c1433 : Certificate 15 105 := .bad {1,5,8}
private def c1434 : Certificate 15 105 := .bad {3,4,9}
private def c1435 : Certificate 15 105 := .bad {3,4,9}
private def c1436 : Certificate 15 105 := .bad {3,4,13}
private def c1437 : Certificate 15 105 := .bad {3,4,13}
private def c1438 : Certificate 15 105 := .bad {6,7,14}
private def c1439 : Certificate 15 105 := .bad {6,7,14}
private def c1440 : Certificate 15 105 := .leaf 3
private def c1441 : Certificate 15 105 := .split 14 c1438 c1439 c1440
private def c1442 : Certificate 15 105 := .split 13 c1436 c1437 c1441
private def c1443 : Certificate 15 105 := .bad {1,5,12}
private def c1444 : Certificate 15 105 := .bad {1,5,12}
private def c1445 : Certificate 15 105 := .split 12 c1442 c1443 c1444
private def c1446 : Certificate 15 105 := .bad {0,4,11}
private def c1447 : Certificate 15 105 := .bad {0,4,11}
private def c1448 : Certificate 15 105 := .split 11 c1445 c1446 c1447
private def c1449 : Certificate 15 105 := .split 9 c1434 c1435 c1448
private def c1450 : Certificate 15 105 := .split 8 c1432 c1433 c1449
private def c1451 : Certificate 15 105 := .split 7 c1430 c1431 c1450
private def c1452 : Certificate 15 105 := .split 5 c1428 c1429 c1451
private def c1453 : Certificate 15 105 := .split 4 c1396 c1427 c1452
private def c1454 : Certificate 15 105 := .bad {0,3,6}
private def c1455 : Certificate 15 105 := .bad {0,3,6}
private def c1456 : Certificate 15 105 := .split 6 c1453 c1454 c1455
private def c1457 : Certificate 15 105 := .bad {0,3,6}
private def c1458 : Certificate 15 105 := .bad {3,4,5}
private def c1459 : Certificate 15 105 := .bad {3,4,5}
private def c1460 : Certificate 15 105 := .bad {1,5,8}
private def c1461 : Certificate 15 105 := .bad {1,5,8}
private def c1462 : Certificate 15 105 := .bad {3,4,9}
private def c1463 : Certificate 15 105 := .bad {3,4,13}
private def c1464 : Certificate 15 105 := .bad {6,7,14}
private def c1465 : Certificate 15 105 := .leaf 61
private def c1466 : Certificate 15 105 := .bad {6,7,14}
private def c1467 : Certificate 15 105 := .split 14 c1464 c1465 c1466
private def c1468 : Certificate 15 105 := .bad {3,4,13}
private def c1469 : Certificate 15 105 := .split 13 c1463 c1467 c1468
private def c1470 : Certificate 15 105 := .bad {1,5,12}
private def c1471 : Certificate 15 105 := .bad {1,5,12}
private def c1472 : Certificate 15 105 := .split 12 c1469 c1470 c1471
private def c1473 : Certificate 15 105 := .bad {0,4,11}
private def c1474 : Certificate 15 105 := .bad {0,4,11}
private def c1475 : Certificate 15 105 := .split 11 c1472 c1473 c1474
private def c1476 : Certificate 15 105 := .bad {3,4,9}
private def c1477 : Certificate 15 105 := .split 9 c1462 c1475 c1476
private def c1478 : Certificate 15 105 := .split 8 c1460 c1461 c1477
private def c1479 : Certificate 15 105 := .bad {0,4,7}
private def c1480 : Certificate 15 105 := .bad {0,4,7}
private def c1481 : Certificate 15 105 := .split 7 c1478 c1479 c1480
private def c1482 : Certificate 15 105 := .split 5 c1458 c1459 c1481
private def c1483 : Certificate 15 105 := .bad {0,4,7}
private def c1484 : Certificate 15 105 := .leaf 50
private def c1485 : Certificate 15 105 := .bad {6,8,14}
private def c1486 : Certificate 15 105 := .bad {6,8,14}
private def c1487 : Certificate 15 105 := .split 14 c1484 c1485 c1486
private def c1488 : Certificate 15 105 := .bad {3,5,13}
private def c1489 : Certificate 15 105 := .bad {3,5,13}
private def c1490 : Certificate 15 105 := .split 13 c1487 c1488 c1489
private def c1491 : Certificate 15 105 := .bad {10,11,12}
private def c1492 : Certificate 15 105 := .bad {10,11,12}
private def c1493 : Certificate 15 105 := .split 11 c1490 c1491 c1492
private def c1494 : Certificate 15 105 := .bad {1,5,12}
private def c1495 : Certificate 15 105 := .bad {1,5,12}
private def c1496 : Certificate 15 105 := .split 12 c1493 c1494 c1495
private def c1497 : Certificate 15 105 := .bad {1,5,8}
private def c1498 : Certificate 15 105 := .bad {1,5,8}
private def c1499 : Certificate 15 105 := .split 8 c1496 c1497 c1498
private def c1500 : Certificate 15 105 := .bad {1,5,8}
private def c1501 : Certificate 15 105 := .bad {3,5,13}
private def c1502 : Certificate 15 105 := .bad {3,5,13}
private def c1503 : Certificate 15 105 := .bad {6,8,14}
private def c1504 : Certificate 15 105 := .bad {6,8,14}
private def c1505 : Certificate 15 105 := .leaf 43
private def c1506 : Certificate 15 105 := .bad {10,11,12}
private def c1507 : Certificate 15 105 := .bad {10,11,12}
private def c1508 : Certificate 15 105 := .split 12 c1505 c1506 c1507
private def c1509 : Certificate 15 105 := .bad {10,11,12}
private def c1510 : Certificate 15 105 := .leaf 88
private def c1511 : Certificate 15 105 := .bad {10,11,12}
private def c1512 : Certificate 15 105 := .split 12 c1509 c1510 c1511
private def c1513 : Certificate 15 105 := .bad {10,11,12}
private def c1514 : Certificate 15 105 := .bad {10,11,12}
private def c1515 : Certificate 15 105 := .leaf 103
private def c1516 : Certificate 15 105 := .split 12 c1513 c1514 c1515
private def c1517 : Certificate 15 105 := .split 11 c1508 c1512 c1516
private def c1518 : Certificate 15 105 := .split 14 c1503 c1504 c1517
private def c1519 : Certificate 15 105 := .split 13 c1501 c1502 c1518
private def c1520 : Certificate 15 105 := .bad {1,5,8}
private def c1521 : Certificate 15 105 := .split 8 c1500 c1519 c1520
private def c1522 : Certificate 15 105 := .bad {1,5,8}
private def c1523 : Certificate 15 105 := .bad {1,5,8}
private def c1524 : Certificate 15 105 := .bad {3,5,13}
private def c1525 : Certificate 15 105 := .bad {6,8,14}
private def c1526 : Certificate 15 105 := .leaf 22
private def c1527 : Certificate 15 105 := .bad {6,8,14}
private def c1528 : Certificate 15 105 := .split 14 c1525 c1526 c1527
private def c1529 : Certificate 15 105 := .bad {3,5,13}
private def c1530 : Certificate 15 105 := .split 13 c1524 c1528 c1529
private def c1531 : Certificate 15 105 := .bad {10,11,12}
private def c1532 : Certificate 15 105 := .bad {10,11,12}
private def c1533 : Certificate 15 105 := .split 11 c1530 c1531 c1532
private def c1534 : Certificate 15 105 := .bad {1,5,12}
private def c1535 : Certificate 15 105 := .bad {1,5,12}
private def c1536 : Certificate 15 105 := .split 12 c1533 c1534 c1535
private def c1537 : Certificate 15 105 := .split 8 c1522 c1523 c1536
private def c1538 : Certificate 15 105 := .split 5 c1499 c1521 c1537
private def c1539 : Certificate 15 105 := .bad {3,4,9}
private def c1540 : Certificate 15 105 := .bad {3,4,9}
private def c1541 : Certificate 15 105 := .split 9 c1538 c1539 c1540
private def c1542 : Certificate 15 105 := .bad {0,4,7}
private def c1543 : Certificate 15 105 := .split 7 c1483 c1541 c1542
private def c1544 : Certificate 15 105 := .bad {3,4,5}
private def c1545 : Certificate 15 105 := .bad {3,4,5}
private def c1546 : Certificate 15 105 := .bad {0,4,7}
private def c1547 : Certificate 15 105 := .bad {0,4,7}
private def c1548 : Certificate 15 105 := .bad {1,5,8}
private def c1549 : Certificate 15 105 := .bad {1,5,8}
private def c1550 : Certificate 15 105 := .bad {3,4,9}
private def c1551 : Certificate 15 105 := .bad {3,4,9}
private def c1552 : Certificate 15 105 := .bad {3,4,13}
private def c1553 : Certificate 15 105 := .bad {6,7,14}
private def c1554 : Certificate 15 105 := .leaf 10
private def c1555 : Certificate 15 105 := .bad {6,7,14}
private def c1556 : Certificate 15 105 := .split 14 c1553 c1554 c1555
private def c1557 : Certificate 15 105 := .bad {3,4,13}
private def c1558 : Certificate 15 105 := .split 13 c1552 c1556 c1557
private def c1559 : Certificate 15 105 := .bad {1,5,12}
private def c1560 : Certificate 15 105 := .bad {1,5,12}
private def c1561 : Certificate 15 105 := .split 12 c1558 c1559 c1560
private def c1562 : Certificate 15 105 := .bad {0,4,11}
private def c1563 : Certificate 15 105 := .bad {0,4,11}
private def c1564 : Certificate 15 105 := .split 11 c1561 c1562 c1563
private def c1565 : Certificate 15 105 := .split 9 c1550 c1551 c1564
private def c1566 : Certificate 15 105 := .split 8 c1548 c1549 c1565
private def c1567 : Certificate 15 105 := .split 7 c1546 c1547 c1566
private def c1568 : Certificate 15 105 := .split 5 c1544 c1545 c1567
private def c1569 : Certificate 15 105 := .split 4 c1482 c1543 c1568
private def c1570 : Certificate 15 105 := .bad {0,3,6}
private def c1571 : Certificate 15 105 := .split 6 c1457 c1569 c1570
private def c1572 : Certificate 15 105 := .bad {0,3,6}
private def c1573 : Certificate 15 105 := .bad {0,3,6}
private def c1574 : Certificate 15 105 := .bad {3,4,5}
private def c1575 : Certificate 15 105 := .bad {1,5,8}
private def c1576 : Certificate 15 105 := .bad {3,4,9}
private def c1577 : Certificate 15 105 := .bad {3,4,13}
private def c1578 : Certificate 15 105 := .bad {6,7,14}
private def c1579 : Certificate 15 105 := .leaf 65
private def c1580 : Certificate 15 105 := .bad {6,7,14}
private def c1581 : Certificate 15 105 := .split 14 c1578 c1579 c1580
private def c1582 : Certificate 15 105 := .bad {3,4,13}
private def c1583 : Certificate 15 105 := .split 13 c1577 c1581 c1582
private def c1584 : Certificate 15 105 := .bad {10,11,12}
private def c1585 : Certificate 15 105 := .bad {10,11,12}
private def c1586 : Certificate 15 105 := .split 12 c1583 c1584 c1585
private def c1587 : Certificate 15 105 := .bad {0,4,11}
private def c1588 : Certificate 15 105 := .bad {0,4,11}
private def c1589 : Certificate 15 105 := .split 11 c1586 c1587 c1588
private def c1590 : Certificate 15 105 := .bad {3,4,9}
private def c1591 : Certificate 15 105 := .split 9 c1576 c1589 c1590
private def c1592 : Certificate 15 105 := .bad {1,5,8}
private def c1593 : Certificate 15 105 := .split 8 c1575 c1591 c1592
private def c1594 : Certificate 15 105 := .bad {0,4,7}
private def c1595 : Certificate 15 105 := .bad {0,4,7}
private def c1596 : Certificate 15 105 := .split 7 c1593 c1594 c1595
private def c1597 : Certificate 15 105 := .bad {3,4,5}
private def c1598 : Certificate 15 105 := .split 5 c1574 c1596 c1597
private def c1599 : Certificate 15 105 := .bad {3,4,5}
private def c1600 : Certificate 15 105 := .bad {0,4,7}
private def c1601 : Certificate 15 105 := .bad {1,5,8}
private def c1602 : Certificate 15 105 := .bad {3,4,9}
private def c1603 : Certificate 15 105 := .bad {3,4,13}
private def c1604 : Certificate 15 105 := .bad {3,4,13}
private def c1605 : Certificate 15 105 := .bad {6,7,14}
private def c1606 : Certificate 15 105 := .bad {6,7,14}
private def c1607 : Certificate 15 105 := .leaf 44
private def c1608 : Certificate 15 105 := .bad {10,11,12}
private def c1609 : Certificate 15 105 := .bad {10,11,12}
private def c1610 : Certificate 15 105 := .split 12 c1607 c1608 c1609
private def c1611 : Certificate 15 105 := .bad {10,11,12}
private def c1612 : Certificate 15 105 := .leaf 89
private def c1613 : Certificate 15 105 := .bad {10,11,12}
private def c1614 : Certificate 15 105 := .split 12 c1611 c1612 c1613
private def c1615 : Certificate 15 105 := .bad {10,11,12}
private def c1616 : Certificate 15 105 := .bad {10,11,12}
private def c1617 : Certificate 15 105 := .leaf 104
private def c1618 : Certificate 15 105 := .split 12 c1615 c1616 c1617
private def c1619 : Certificate 15 105 := .split 11 c1610 c1614 c1618
private def c1620 : Certificate 15 105 := .split 14 c1605 c1606 c1619
private def c1621 : Certificate 15 105 := .split 13 c1603 c1604 c1620
private def c1622 : Certificate 15 105 := .bad {3,4,9}
private def c1623 : Certificate 15 105 := .split 9 c1602 c1621 c1622
private def c1624 : Certificate 15 105 := .bad {1,5,8}
private def c1625 : Certificate 15 105 := .split 8 c1601 c1623 c1624
private def c1626 : Certificate 15 105 := .bad {0,4,7}
private def c1627 : Certificate 15 105 := .split 7 c1600 c1625 c1626
private def c1628 : Certificate 15 105 := .bad {3,4,5}
private def c1629 : Certificate 15 105 := .split 5 c1599 c1627 c1628
private def c1630 : Certificate 15 105 := .bad {0,4,7}
private def c1631 : Certificate 15 105 := .bad {0,4,7}
private def c1632 : Certificate 15 105 := .leaf 46
private def c1633 : Certificate 15 105 := .bad {3,5,9}
private def c1634 : Certificate 15 105 := .bad {3,5,9}
private def c1635 : Certificate 15 105 := .split 9 c1632 c1633 c1634
private def c1636 : Certificate 15 105 := .bad {1,5,8}
private def c1637 : Certificate 15 105 := .bad {1,5,8}
private def c1638 : Certificate 15 105 := .split 8 c1635 c1636 c1637
private def c1639 : Certificate 15 105 := .bad {1,5,8}
private def c1640 : Certificate 15 105 := .bad {3,5,9}
private def c1641 : Certificate 15 105 := .leaf 25
private def c1642 : Certificate 15 105 := .bad {3,5,9}
private def c1643 : Certificate 15 105 := .split 9 c1640 c1641 c1642
private def c1644 : Certificate 15 105 := .bad {1,5,8}
private def c1645 : Certificate 15 105 := .split 8 c1639 c1643 c1644
private def c1646 : Certificate 15 105 := .bad {1,5,8}
private def c1647 : Certificate 15 105 := .bad {1,5,8}
private def c1648 : Certificate 15 105 := .bad {3,5,9}
private def c1649 : Certificate 15 105 := .bad {3,5,9}
private def c1650 : Certificate 15 105 := .leaf 7
private def c1651 : Certificate 15 105 := .split 9 c1648 c1649 c1650
private def c1652 : Certificate 15 105 := .split 8 c1646 c1647 c1651
private def c1653 : Certificate 15 105 := .split 5 c1638 c1645 c1652
private def c1654 : Certificate 15 105 := .bad {6,7,14}
private def c1655 : Certificate 15 105 := .bad {6,7,14}
private def c1656 : Certificate 15 105 := .split 14 c1653 c1654 c1655
private def c1657 : Certificate 15 105 := .bad {3,4,13}
private def c1658 : Certificate 15 105 := .bad {3,4,13}
private def c1659 : Certificate 15 105 := .split 13 c1656 c1657 c1658
private def c1660 : Certificate 15 105 := .bad {10,11,12}
private def c1661 : Certificate 15 105 := .bad {10,11,12}
private def c1662 : Certificate 15 105 := .split 12 c1659 c1660 c1661
private def c1663 : Certificate 15 105 := .bad {0,4,11}
private def c1664 : Certificate 15 105 := .bad {0,4,11}
private def c1665 : Certificate 15 105 := .split 11 c1662 c1663 c1664
private def c1666 : Certificate 15 105 := .split 7 c1630 c1631 c1665
private def c1667 : Certificate 15 105 := .split 4 c1598 c1629 c1666
private def c1668 : Certificate 15 105 := .split 6 c1572 c1573 c1667
private def c1669 : Certificate 15 105 := .split 3 c1456 c1571 c1668
private def c1670 : Certificate 15 105 := .bad {0,1,10}
private def c1671 : Certificate 15 105 := .bad {0,1,10}
private def c1672 : Certificate 15 105 := .split 10 c1669 c1670 c1671
private def c1673 : Certificate 15 105 := .split 1 c1232 c1359 c1672
private def c1674 : Certificate 15 105 := .split 0 c537 c1105 c1673

def SixHole2Certificate : Certificate 15 105 := c1674

private def p1674 : Fin 15 → Option (Fin 3) := fun _ => none
private def p537 : Fin 15 → Option (Fin 3) := Function.update p1674 0 (some 0)
private def p318 : Fin 15 → Option (Fin 3) := Function.update p537 1 (some 0)
private def p315 : Fin 15 → Option (Fin 3) := Function.update p318 3 (some 0)
private def p228 : Fin 15 → Option (Fin 3) := Function.update p315 4 (some 0)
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

private def p271 : Fin 15 → Option (Fin 3) := Function.update p315 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked271 : checkCertificateUsing sixRows domain allow p271 c271 = true := by
  decide +kernel

private def p314 : Fin 15 → Option (Fin 3) := Function.update p315 4 (some 2)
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
private def p360 : Fin 15 → Option (Fin 3) := Function.update p423 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked360 : checkCertificateUsing sixRows domain allow p360 c360 = true := by
  decide +kernel

private def p397 : Fin 15 → Option (Fin 3) := Function.update p423 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked397 : checkCertificateUsing sixRows domain allow p397 c397 = true := by
  decide +kernel

private def p422 : Fin 15 → Option (Fin 3) := Function.update p423 4 (some 2)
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
private def p470 : Fin 15 → Option (Fin 3) := Function.update p533 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked470 : checkCertificateUsing sixRows domain allow p470 c470 = true := by
  decide +kernel

private def p495 : Fin 15 → Option (Fin 3) := Function.update p533 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked495 : checkCertificateUsing sixRows domain allow p495 c495 = true := by
  decide +kernel

private def p532 : Fin 15 → Option (Fin 3) := Function.update p533 4 (some 2)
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

private def p1105 : Fin 15 → Option (Fin 3) := Function.update p1674 0 (some 1)
private def p664 : Fin 15 → Option (Fin 3) := Function.update p1105 1 (some 0)
private def p538 : Fin 15 → Option (Fin 3) := Function.update p664 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked538 : checkCertificateUsing sixRows domain allow p538 c538 = true := by
  decide +kernel

private def p539 : Fin 15 → Option (Fin 3) := Function.update p664 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked539 : checkCertificateUsing sixRows domain allow p539 c539 = true := by
  decide +kernel

private def p663 : Fin 15 → Option (Fin 3) := Function.update p664 3 (some 2)
private def p540 : Fin 15 → Option (Fin 3) := Function.update p663 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked540 : checkCertificateUsing sixRows domain allow p540 c540 = true := by
  decide +kernel

private def p661 : Fin 15 → Option (Fin 3) := Function.update p663 6 (some 1)
private def p541 : Fin 15 → Option (Fin 3) := Function.update p661 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked541 : checkCertificateUsing sixRows domain allow p541 c541 = true := by
  decide +kernel

private def p659 : Fin 15 → Option (Fin 3) := Function.update p661 10 (some 1)
private def p566 : Fin 15 → Option (Fin 3) := Function.update p659 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked566 : checkCertificateUsing sixRows domain allow p566 c566 = true := by
  decide +kernel

private def p591 : Fin 15 → Option (Fin 3) := Function.update p659 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked591 : checkCertificateUsing sixRows domain allow p591 c591 = true := by
  decide +kernel

private def p658 : Fin 15 → Option (Fin 3) := Function.update p659 4 (some 2)
private def p592 : Fin 15 → Option (Fin 3) := Function.update p658 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked592 : checkCertificateUsing sixRows domain allow p592 c592 = true := by
  decide +kernel

private def p656 : Fin 15 → Option (Fin 3) := Function.update p658 11 (some 1)
private def p653 : Fin 15 → Option (Fin 3) := Function.update p656 13 (some 0)
private def p620 : Fin 15 → Option (Fin 3) := Function.update p653 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked620 : checkCertificateUsing sixRows domain allow p620 c620 = true := by
  decide +kernel

private def p636 : Fin 15 → Option (Fin 3) := Function.update p653 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked636 : checkCertificateUsing sixRows domain allow p636 c636 = true := by
  decide +kernel

private def p652 : Fin 15 → Option (Fin 3) := Function.update p653 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked652 : checkCertificateUsing sixRows domain allow p652 c652 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked653 : checkCertificateUsing sixRows domain allow p653 c653 = true := by
  change (checkCertificateUsing sixRows domain allow p620 c620 && checkCertificateUsing sixRows domain allow p636 c636 && checkCertificateUsing sixRows domain allow p652 c652) = true
  simp only [checked620, checked636, checked652] <;> rfl

private def p654 : Fin 15 → Option (Fin 3) := Function.update p656 13 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked654 : checkCertificateUsing sixRows domain allow p654 c654 = true := by
  decide +kernel

private def p655 : Fin 15 → Option (Fin 3) := Function.update p656 13 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked655 : checkCertificateUsing sixRows domain allow p655 c655 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked656 : checkCertificateUsing sixRows domain allow p656 c656 = true := by
  change (checkCertificateUsing sixRows domain allow p653 c653 && checkCertificateUsing sixRows domain allow p654 c654 && checkCertificateUsing sixRows domain allow p655 c655) = true
  simp only [checked653, checked654, checked655] <;> rfl

private def p657 : Fin 15 → Option (Fin 3) := Function.update p658 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked657 : checkCertificateUsing sixRows domain allow p657 c657 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked658 : checkCertificateUsing sixRows domain allow p658 c658 = true := by
  change (checkCertificateUsing sixRows domain allow p592 c592 && checkCertificateUsing sixRows domain allow p656 c656 && checkCertificateUsing sixRows domain allow p657 c657) = true
  simp only [checked592, checked656, checked657] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked659 : checkCertificateUsing sixRows domain allow p659 c659 = true := by
  change (checkCertificateUsing sixRows domain allow p566 c566 && checkCertificateUsing sixRows domain allow p591 c591 && checkCertificateUsing sixRows domain allow p658 c658) = true
  simp only [checked566, checked591, checked658] <;> rfl

private def p660 : Fin 15 → Option (Fin 3) := Function.update p661 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked660 : checkCertificateUsing sixRows domain allow p660 c660 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked661 : checkCertificateUsing sixRows domain allow p661 c661 = true := by
  change (checkCertificateUsing sixRows domain allow p541 c541 && checkCertificateUsing sixRows domain allow p659 c659 && checkCertificateUsing sixRows domain allow p660 c660) = true
  simp only [checked541, checked659, checked660] <;> rfl

private def p662 : Fin 15 → Option (Fin 3) := Function.update p663 6 (some 2)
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

private def p977 : Fin 15 → Option (Fin 3) := Function.update p1105 1 (some 1)
private def p974 : Fin 15 → Option (Fin 3) := Function.update p977 6 (some 0)
private def p761 : Fin 15 → Option (Fin 3) := Function.update p974 3 (some 0)
private def p758 : Fin 15 → Option (Fin 3) := Function.update p761 10 (some 0)
private def p701 : Fin 15 → Option (Fin 3) := Function.update p758 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked701 : checkCertificateUsing sixRows domain allow p701 c701 = true := by
  decide +kernel

private def p726 : Fin 15 → Option (Fin 3) := Function.update p758 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked726 : checkCertificateUsing sixRows domain allow p726 c726 = true := by
  decide +kernel

private def p757 : Fin 15 → Option (Fin 3) := Function.update p758 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked757 : checkCertificateUsing sixRows domain allow p757 c757 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked758 : checkCertificateUsing sixRows domain allow p758 c758 = true := by
  change (checkCertificateUsing sixRows domain allow p701 c701 && checkCertificateUsing sixRows domain allow p726 c726 && checkCertificateUsing sixRows domain allow p757 c757) = true
  simp only [checked701, checked726, checked757] <;> rfl

private def p759 : Fin 15 → Option (Fin 3) := Function.update p761 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked759 : checkCertificateUsing sixRows domain allow p759 c759 = true := by
  decide +kernel

private def p760 : Fin 15 → Option (Fin 3) := Function.update p761 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked760 : checkCertificateUsing sixRows domain allow p760 c760 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked761 : checkCertificateUsing sixRows domain allow p761 c761 = true := by
  change (checkCertificateUsing sixRows domain allow p758 c758 && checkCertificateUsing sixRows domain allow p759 c759 && checkCertificateUsing sixRows domain allow p760 c760) = true
  simp only [checked758, checked759, checked760] <;> rfl

private def p858 : Fin 15 → Option (Fin 3) := Function.update p974 3 (some 1)
private def p762 : Fin 15 → Option (Fin 3) := Function.update p858 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked762 : checkCertificateUsing sixRows domain allow p762 c762 = true := by
  decide +kernel

private def p763 : Fin 15 → Option (Fin 3) := Function.update p858 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked763 : checkCertificateUsing sixRows domain allow p763 c763 = true := by
  decide +kernel

private def p857 : Fin 15 → Option (Fin 3) := Function.update p858 10 (some 2)
private def p788 : Fin 15 → Option (Fin 3) := Function.update p857 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked788 : checkCertificateUsing sixRows domain allow p788 c788 = true := by
  decide +kernel

private def p825 : Fin 15 → Option (Fin 3) := Function.update p857 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked825 : checkCertificateUsing sixRows domain allow p825 c825 = true := by
  decide +kernel

private def p856 : Fin 15 → Option (Fin 3) := Function.update p857 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked856 : checkCertificateUsing sixRows domain allow p856 c856 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked857 : checkCertificateUsing sixRows domain allow p857 c857 = true := by
  change (checkCertificateUsing sixRows domain allow p788 c788 && checkCertificateUsing sixRows domain allow p825 c825 && checkCertificateUsing sixRows domain allow p856 c856) = true
  simp only [checked788, checked825, checked856] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked858 : checkCertificateUsing sixRows domain allow p858 c858 = true := by
  change (checkCertificateUsing sixRows domain allow p762 c762 && checkCertificateUsing sixRows domain allow p763 c763 && checkCertificateUsing sixRows domain allow p857 c857) = true
  simp only [checked762, checked763, checked857] <;> rfl

private def p973 : Fin 15 → Option (Fin 3) := Function.update p974 3 (some 2)
private def p859 : Fin 15 → Option (Fin 3) := Function.update p973 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked859 : checkCertificateUsing sixRows domain allow p859 c859 = true := by
  decide +kernel

private def p971 : Fin 15 → Option (Fin 3) := Function.update p973 10 (some 1)
private def p884 : Fin 15 → Option (Fin 3) := Function.update p971 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked884 : checkCertificateUsing sixRows domain allow p884 c884 = true := by
  decide +kernel

private def p909 : Fin 15 → Option (Fin 3) := Function.update p971 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked909 : checkCertificateUsing sixRows domain allow p909 c909 = true := by
  decide +kernel

private def p970 : Fin 15 → Option (Fin 3) := Function.update p971 4 (some 2)
private def p910 : Fin 15 → Option (Fin 3) := Function.update p970 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked910 : checkCertificateUsing sixRows domain allow p910 c910 = true := by
  decide +kernel

private def p968 : Fin 15 → Option (Fin 3) := Function.update p970 11 (some 1)
private def p965 : Fin 15 → Option (Fin 3) := Function.update p968 13 (some 0)
private def p926 : Fin 15 → Option (Fin 3) := Function.update p965 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked926 : checkCertificateUsing sixRows domain allow p926 c926 = true := by
  decide +kernel

private def p942 : Fin 15 → Option (Fin 3) := Function.update p965 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked942 : checkCertificateUsing sixRows domain allow p942 c942 = true := by
  decide +kernel

private def p964 : Fin 15 → Option (Fin 3) := Function.update p965 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked964 : checkCertificateUsing sixRows domain allow p964 c964 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked965 : checkCertificateUsing sixRows domain allow p965 c965 = true := by
  change (checkCertificateUsing sixRows domain allow p926 c926 && checkCertificateUsing sixRows domain allow p942 c942 && checkCertificateUsing sixRows domain allow p964 c964) = true
  simp only [checked926, checked942, checked964] <;> rfl

private def p966 : Fin 15 → Option (Fin 3) := Function.update p968 13 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked966 : checkCertificateUsing sixRows domain allow p966 c966 = true := by
  decide +kernel

private def p967 : Fin 15 → Option (Fin 3) := Function.update p968 13 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked967 : checkCertificateUsing sixRows domain allow p967 c967 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked968 : checkCertificateUsing sixRows domain allow p968 c968 = true := by
  change (checkCertificateUsing sixRows domain allow p965 c965 && checkCertificateUsing sixRows domain allow p966 c966 && checkCertificateUsing sixRows domain allow p967 c967) = true
  simp only [checked965, checked966, checked967] <;> rfl

private def p969 : Fin 15 → Option (Fin 3) := Function.update p970 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked969 : checkCertificateUsing sixRows domain allow p969 c969 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked970 : checkCertificateUsing sixRows domain allow p970 c970 = true := by
  change (checkCertificateUsing sixRows domain allow p910 c910 && checkCertificateUsing sixRows domain allow p968 c968 && checkCertificateUsing sixRows domain allow p969 c969) = true
  simp only [checked910, checked968, checked969] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked971 : checkCertificateUsing sixRows domain allow p971 c971 = true := by
  change (checkCertificateUsing sixRows domain allow p884 c884 && checkCertificateUsing sixRows domain allow p909 c909 && checkCertificateUsing sixRows domain allow p970 c970) = true
  simp only [checked884, checked909, checked970] <;> rfl

private def p972 : Fin 15 → Option (Fin 3) := Function.update p973 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked972 : checkCertificateUsing sixRows domain allow p972 c972 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked973 : checkCertificateUsing sixRows domain allow p973 c973 = true := by
  change (checkCertificateUsing sixRows domain allow p859 c859 && checkCertificateUsing sixRows domain allow p971 c971 && checkCertificateUsing sixRows domain allow p972 c972) = true
  simp only [checked859, checked971, checked972] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked974 : checkCertificateUsing sixRows domain allow p974 c974 = true := by
  change (checkCertificateUsing sixRows domain allow p761 c761 && checkCertificateUsing sixRows domain allow p858 c858 && checkCertificateUsing sixRows domain allow p973 c973) = true
  simp only [checked761, checked858, checked973] <;> rfl

private def p975 : Fin 15 → Option (Fin 3) := Function.update p977 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked975 : checkCertificateUsing sixRows domain allow p975 c975 = true := by
  decide +kernel

private def p976 : Fin 15 → Option (Fin 3) := Function.update p977 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked976 : checkCertificateUsing sixRows domain allow p976 c976 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked977 : checkCertificateUsing sixRows domain allow p977 c977 = true := by
  change (checkCertificateUsing sixRows domain allow p974 c974 && checkCertificateUsing sixRows domain allow p975 c975 && checkCertificateUsing sixRows domain allow p976 c976) = true
  simp only [checked974, checked975, checked976] <;> rfl

private def p1104 : Fin 15 → Option (Fin 3) := Function.update p1105 1 (some 2)
private def p978 : Fin 15 → Option (Fin 3) := Function.update p1104 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked978 : checkCertificateUsing sixRows domain allow p978 c978 = true := by
  decide +kernel

private def p979 : Fin 15 → Option (Fin 3) := Function.update p1104 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked979 : checkCertificateUsing sixRows domain allow p979 c979 = true := by
  decide +kernel

private def p1103 : Fin 15 → Option (Fin 3) := Function.update p1104 3 (some 2)
private def p980 : Fin 15 → Option (Fin 3) := Function.update p1103 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked980 : checkCertificateUsing sixRows domain allow p980 c980 = true := by
  decide +kernel

private def p981 : Fin 15 → Option (Fin 3) := Function.update p1103 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked981 : checkCertificateUsing sixRows domain allow p981 c981 = true := by
  decide +kernel

private def p1102 : Fin 15 → Option (Fin 3) := Function.update p1103 6 (some 2)
private def p982 : Fin 15 → Option (Fin 3) := Function.update p1102 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked982 : checkCertificateUsing sixRows domain allow p982 c982 = true := by
  decide +kernel

private def p1100 : Fin 15 → Option (Fin 3) := Function.update p1102 10 (some 1)
private def p1007 : Fin 15 → Option (Fin 3) := Function.update p1100 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1007 : checkCertificateUsing sixRows domain allow p1007 c1007 = true := by
  decide +kernel

private def p1032 : Fin 15 → Option (Fin 3) := Function.update p1100 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1032 : checkCertificateUsing sixRows domain allow p1032 c1032 = true := by
  decide +kernel

private def p1099 : Fin 15 → Option (Fin 3) := Function.update p1100 4 (some 2)
private def p1033 : Fin 15 → Option (Fin 3) := Function.update p1099 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1033 : checkCertificateUsing sixRows domain allow p1033 c1033 = true := by
  decide +kernel

private def p1097 : Fin 15 → Option (Fin 3) := Function.update p1099 11 (some 1)
private def p1094 : Fin 15 → Option (Fin 3) := Function.update p1097 13 (some 0)
private def p1049 : Fin 15 → Option (Fin 3) := Function.update p1094 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1049 : checkCertificateUsing sixRows domain allow p1049 c1049 = true := by
  decide +kernel

private def p1077 : Fin 15 → Option (Fin 3) := Function.update p1094 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1077 : checkCertificateUsing sixRows domain allow p1077 c1077 = true := by
  decide +kernel

private def p1093 : Fin 15 → Option (Fin 3) := Function.update p1094 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1093 : checkCertificateUsing sixRows domain allow p1093 c1093 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1094 : checkCertificateUsing sixRows domain allow p1094 c1094 = true := by
  change (checkCertificateUsing sixRows domain allow p1049 c1049 && checkCertificateUsing sixRows domain allow p1077 c1077 && checkCertificateUsing sixRows domain allow p1093 c1093) = true
  simp only [checked1049, checked1077, checked1093] <;> rfl

private def p1095 : Fin 15 → Option (Fin 3) := Function.update p1097 13 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1095 : checkCertificateUsing sixRows domain allow p1095 c1095 = true := by
  decide +kernel

private def p1096 : Fin 15 → Option (Fin 3) := Function.update p1097 13 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1096 : checkCertificateUsing sixRows domain allow p1096 c1096 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1097 : checkCertificateUsing sixRows domain allow p1097 c1097 = true := by
  change (checkCertificateUsing sixRows domain allow p1094 c1094 && checkCertificateUsing sixRows domain allow p1095 c1095 && checkCertificateUsing sixRows domain allow p1096 c1096) = true
  simp only [checked1094, checked1095, checked1096] <;> rfl

private def p1098 : Fin 15 → Option (Fin 3) := Function.update p1099 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1098 : checkCertificateUsing sixRows domain allow p1098 c1098 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1099 : checkCertificateUsing sixRows domain allow p1099 c1099 = true := by
  change (checkCertificateUsing sixRows domain allow p1033 c1033 && checkCertificateUsing sixRows domain allow p1097 c1097 && checkCertificateUsing sixRows domain allow p1098 c1098) = true
  simp only [checked1033, checked1097, checked1098] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1100 : checkCertificateUsing sixRows domain allow p1100 c1100 = true := by
  change (checkCertificateUsing sixRows domain allow p1007 c1007 && checkCertificateUsing sixRows domain allow p1032 c1032 && checkCertificateUsing sixRows domain allow p1099 c1099) = true
  simp only [checked1007, checked1032, checked1099] <;> rfl

private def p1101 : Fin 15 → Option (Fin 3) := Function.update p1102 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1101 : checkCertificateUsing sixRows domain allow p1101 c1101 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1102 : checkCertificateUsing sixRows domain allow p1102 c1102 = true := by
  change (checkCertificateUsing sixRows domain allow p982 c982 && checkCertificateUsing sixRows domain allow p1100 c1100 && checkCertificateUsing sixRows domain allow p1101 c1101) = true
  simp only [checked982, checked1100, checked1101] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1103 : checkCertificateUsing sixRows domain allow p1103 c1103 = true := by
  change (checkCertificateUsing sixRows domain allow p980 c980 && checkCertificateUsing sixRows domain allow p981 c981 && checkCertificateUsing sixRows domain allow p1102 c1102) = true
  simp only [checked980, checked981, checked1102] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1104 : checkCertificateUsing sixRows domain allow p1104 c1104 = true := by
  change (checkCertificateUsing sixRows domain allow p978 c978 && checkCertificateUsing sixRows domain allow p979 c979 && checkCertificateUsing sixRows domain allow p1103 c1103) = true
  simp only [checked978, checked979, checked1103] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1105 : checkCertificateUsing sixRows domain allow p1105 c1105 = true := by
  change (checkCertificateUsing sixRows domain allow p664 c664 && checkCertificateUsing sixRows domain allow p977 c977 && checkCertificateUsing sixRows domain allow p1104 c1104) = true
  simp only [checked664, checked977, checked1104] <;> rfl

private def p1673 : Fin 15 → Option (Fin 3) := Function.update p1674 0 (some 2)
private def p1232 : Fin 15 → Option (Fin 3) := Function.update p1673 1 (some 0)
private def p1106 : Fin 15 → Option (Fin 3) := Function.update p1232 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1106 : checkCertificateUsing sixRows domain allow p1106 c1106 = true := by
  decide +kernel

private def p1230 : Fin 15 → Option (Fin 3) := Function.update p1232 3 (some 1)
private def p1107 : Fin 15 → Option (Fin 3) := Function.update p1230 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1107 : checkCertificateUsing sixRows domain allow p1107 c1107 = true := by
  decide +kernel

private def p1228 : Fin 15 → Option (Fin 3) := Function.update p1230 6 (some 1)
private def p1108 : Fin 15 → Option (Fin 3) := Function.update p1228 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1108 : checkCertificateUsing sixRows domain allow p1108 c1108 = true := by
  decide +kernel

private def p1226 : Fin 15 → Option (Fin 3) := Function.update p1228 10 (some 1)
private def p1133 : Fin 15 → Option (Fin 3) := Function.update p1226 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1133 : checkCertificateUsing sixRows domain allow p1133 c1133 = true := by
  decide +kernel

private def p1200 : Fin 15 → Option (Fin 3) := Function.update p1226 4 (some 1)
private def p1134 : Fin 15 → Option (Fin 3) := Function.update p1200 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1134 : checkCertificateUsing sixRows domain allow p1134 c1134 = true := by
  decide +kernel

private def p1198 : Fin 15 → Option (Fin 3) := Function.update p1200 7 (some 1)
private def p1195 : Fin 15 → Option (Fin 3) := Function.update p1198 9 (some 0)
private def p1162 : Fin 15 → Option (Fin 3) := Function.update p1195 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1162 : checkCertificateUsing sixRows domain allow p1162 c1162 = true := by
  decide +kernel

private def p1178 : Fin 15 → Option (Fin 3) := Function.update p1195 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1178 : checkCertificateUsing sixRows domain allow p1178 c1178 = true := by
  decide +kernel

private def p1194 : Fin 15 → Option (Fin 3) := Function.update p1195 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1194 : checkCertificateUsing sixRows domain allow p1194 c1194 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1195 : checkCertificateUsing sixRows domain allow p1195 c1195 = true := by
  change (checkCertificateUsing sixRows domain allow p1162 c1162 && checkCertificateUsing sixRows domain allow p1178 c1178 && checkCertificateUsing sixRows domain allow p1194 c1194) = true
  simp only [checked1162, checked1178, checked1194] <;> rfl

private def p1196 : Fin 15 → Option (Fin 3) := Function.update p1198 9 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1196 : checkCertificateUsing sixRows domain allow p1196 c1196 = true := by
  decide +kernel

private def p1197 : Fin 15 → Option (Fin 3) := Function.update p1198 9 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1197 : checkCertificateUsing sixRows domain allow p1197 c1197 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1198 : checkCertificateUsing sixRows domain allow p1198 c1198 = true := by
  change (checkCertificateUsing sixRows domain allow p1195 c1195 && checkCertificateUsing sixRows domain allow p1196 c1196 && checkCertificateUsing sixRows domain allow p1197 c1197) = true
  simp only [checked1195, checked1196, checked1197] <;> rfl

private def p1199 : Fin 15 → Option (Fin 3) := Function.update p1200 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1199 : checkCertificateUsing sixRows domain allow p1199 c1199 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1200 : checkCertificateUsing sixRows domain allow p1200 c1200 = true := by
  change (checkCertificateUsing sixRows domain allow p1134 c1134 && checkCertificateUsing sixRows domain allow p1198 c1198 && checkCertificateUsing sixRows domain allow p1199 c1199) = true
  simp only [checked1134, checked1198, checked1199] <;> rfl

private def p1225 : Fin 15 → Option (Fin 3) := Function.update p1226 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1225 : checkCertificateUsing sixRows domain allow p1225 c1225 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1226 : checkCertificateUsing sixRows domain allow p1226 c1226 = true := by
  change (checkCertificateUsing sixRows domain allow p1133 c1133 && checkCertificateUsing sixRows domain allow p1200 c1200 && checkCertificateUsing sixRows domain allow p1225 c1225) = true
  simp only [checked1133, checked1200, checked1225] <;> rfl

private def p1227 : Fin 15 → Option (Fin 3) := Function.update p1228 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1227 : checkCertificateUsing sixRows domain allow p1227 c1227 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1228 : checkCertificateUsing sixRows domain allow p1228 c1228 = true := by
  change (checkCertificateUsing sixRows domain allow p1108 c1108 && checkCertificateUsing sixRows domain allow p1226 c1226 && checkCertificateUsing sixRows domain allow p1227 c1227) = true
  simp only [checked1108, checked1226, checked1227] <;> rfl

private def p1229 : Fin 15 → Option (Fin 3) := Function.update p1230 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1229 : checkCertificateUsing sixRows domain allow p1229 c1229 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1230 : checkCertificateUsing sixRows domain allow p1230 c1230 = true := by
  change (checkCertificateUsing sixRows domain allow p1107 c1107 && checkCertificateUsing sixRows domain allow p1228 c1228 && checkCertificateUsing sixRows domain allow p1229 c1229) = true
  simp only [checked1107, checked1228, checked1229] <;> rfl

private def p1231 : Fin 15 → Option (Fin 3) := Function.update p1232 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1231 : checkCertificateUsing sixRows domain allow p1231 c1231 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1232 : checkCertificateUsing sixRows domain allow p1232 c1232 = true := by
  change (checkCertificateUsing sixRows domain allow p1106 c1106 && checkCertificateUsing sixRows domain allow p1230 c1230 && checkCertificateUsing sixRows domain allow p1231 c1231) = true
  simp only [checked1106, checked1230, checked1231] <;> rfl

private def p1359 : Fin 15 → Option (Fin 3) := Function.update p1673 1 (some 1)
private def p1233 : Fin 15 → Option (Fin 3) := Function.update p1359 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1233 : checkCertificateUsing sixRows domain allow p1233 c1233 = true := by
  decide +kernel

private def p1357 : Fin 15 → Option (Fin 3) := Function.update p1359 3 (some 1)
private def p1234 : Fin 15 → Option (Fin 3) := Function.update p1357 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1234 : checkCertificateUsing sixRows domain allow p1234 c1234 = true := by
  decide +kernel

private def p1355 : Fin 15 → Option (Fin 3) := Function.update p1357 6 (some 1)
private def p1235 : Fin 15 → Option (Fin 3) := Function.update p1355 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1235 : checkCertificateUsing sixRows domain allow p1235 c1235 = true := by
  decide +kernel

private def p1236 : Fin 15 → Option (Fin 3) := Function.update p1355 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1236 : checkCertificateUsing sixRows domain allow p1236 c1236 = true := by
  decide +kernel

private def p1354 : Fin 15 → Option (Fin 3) := Function.update p1355 10 (some 2)
private def p1261 : Fin 15 → Option (Fin 3) := Function.update p1354 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1261 : checkCertificateUsing sixRows domain allow p1261 c1261 = true := by
  decide +kernel

private def p1328 : Fin 15 → Option (Fin 3) := Function.update p1354 4 (some 1)
private def p1262 : Fin 15 → Option (Fin 3) := Function.update p1328 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1262 : checkCertificateUsing sixRows domain allow p1262 c1262 = true := by
  decide +kernel

private def p1326 : Fin 15 → Option (Fin 3) := Function.update p1328 7 (some 1)
private def p1323 : Fin 15 → Option (Fin 3) := Function.update p1326 9 (some 0)
private def p1278 : Fin 15 → Option (Fin 3) := Function.update p1323 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1278 : checkCertificateUsing sixRows domain allow p1278 c1278 = true := by
  decide +kernel

private def p1294 : Fin 15 → Option (Fin 3) := Function.update p1323 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1294 : checkCertificateUsing sixRows domain allow p1294 c1294 = true := by
  decide +kernel

private def p1322 : Fin 15 → Option (Fin 3) := Function.update p1323 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1322 : checkCertificateUsing sixRows domain allow p1322 c1322 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1323 : checkCertificateUsing sixRows domain allow p1323 c1323 = true := by
  change (checkCertificateUsing sixRows domain allow p1278 c1278 && checkCertificateUsing sixRows domain allow p1294 c1294 && checkCertificateUsing sixRows domain allow p1322 c1322) = true
  simp only [checked1278, checked1294, checked1322] <;> rfl

private def p1324 : Fin 15 → Option (Fin 3) := Function.update p1326 9 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1324 : checkCertificateUsing sixRows domain allow p1324 c1324 = true := by
  decide +kernel

private def p1325 : Fin 15 → Option (Fin 3) := Function.update p1326 9 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1325 : checkCertificateUsing sixRows domain allow p1325 c1325 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1326 : checkCertificateUsing sixRows domain allow p1326 c1326 = true := by
  change (checkCertificateUsing sixRows domain allow p1323 c1323 && checkCertificateUsing sixRows domain allow p1324 c1324 && checkCertificateUsing sixRows domain allow p1325 c1325) = true
  simp only [checked1323, checked1324, checked1325] <;> rfl

private def p1327 : Fin 15 → Option (Fin 3) := Function.update p1328 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1327 : checkCertificateUsing sixRows domain allow p1327 c1327 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1328 : checkCertificateUsing sixRows domain allow p1328 c1328 = true := by
  change (checkCertificateUsing sixRows domain allow p1262 c1262 && checkCertificateUsing sixRows domain allow p1326 c1326 && checkCertificateUsing sixRows domain allow p1327 c1327) = true
  simp only [checked1262, checked1326, checked1327] <;> rfl

private def p1353 : Fin 15 → Option (Fin 3) := Function.update p1354 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1353 : checkCertificateUsing sixRows domain allow p1353 c1353 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1354 : checkCertificateUsing sixRows domain allow p1354 c1354 = true := by
  change (checkCertificateUsing sixRows domain allow p1261 c1261 && checkCertificateUsing sixRows domain allow p1328 c1328 && checkCertificateUsing sixRows domain allow p1353 c1353) = true
  simp only [checked1261, checked1328, checked1353] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1355 : checkCertificateUsing sixRows domain allow p1355 c1355 = true := by
  change (checkCertificateUsing sixRows domain allow p1235 c1235 && checkCertificateUsing sixRows domain allow p1236 c1236 && checkCertificateUsing sixRows domain allow p1354 c1354) = true
  simp only [checked1235, checked1236, checked1354] <;> rfl

private def p1356 : Fin 15 → Option (Fin 3) := Function.update p1357 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1356 : checkCertificateUsing sixRows domain allow p1356 c1356 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1357 : checkCertificateUsing sixRows domain allow p1357 c1357 = true := by
  change (checkCertificateUsing sixRows domain allow p1234 c1234 && checkCertificateUsing sixRows domain allow p1355 c1355 && checkCertificateUsing sixRows domain allow p1356 c1356) = true
  simp only [checked1234, checked1355, checked1356] <;> rfl

private def p1358 : Fin 15 → Option (Fin 3) := Function.update p1359 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1358 : checkCertificateUsing sixRows domain allow p1358 c1358 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1359 : checkCertificateUsing sixRows domain allow p1359 c1359 = true := by
  change (checkCertificateUsing sixRows domain allow p1233 c1233 && checkCertificateUsing sixRows domain allow p1357 c1357 && checkCertificateUsing sixRows domain allow p1358 c1358) = true
  simp only [checked1233, checked1357, checked1358] <;> rfl

private def p1672 : Fin 15 → Option (Fin 3) := Function.update p1673 1 (some 2)
private def p1669 : Fin 15 → Option (Fin 3) := Function.update p1672 10 (some 0)
private def p1456 : Fin 15 → Option (Fin 3) := Function.update p1669 3 (some 0)
private def p1453 : Fin 15 → Option (Fin 3) := Function.update p1456 6 (some 0)
private def p1396 : Fin 15 → Option (Fin 3) := Function.update p1453 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1396 : checkCertificateUsing sixRows domain allow p1396 c1396 = true := by
  decide +kernel

private def p1427 : Fin 15 → Option (Fin 3) := Function.update p1453 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1427 : checkCertificateUsing sixRows domain allow p1427 c1427 = true := by
  decide +kernel

private def p1452 : Fin 15 → Option (Fin 3) := Function.update p1453 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1452 : checkCertificateUsing sixRows domain allow p1452 c1452 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1453 : checkCertificateUsing sixRows domain allow p1453 c1453 = true := by
  change (checkCertificateUsing sixRows domain allow p1396 c1396 && checkCertificateUsing sixRows domain allow p1427 c1427 && checkCertificateUsing sixRows domain allow p1452 c1452) = true
  simp only [checked1396, checked1427, checked1452] <;> rfl

private def p1454 : Fin 15 → Option (Fin 3) := Function.update p1456 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1454 : checkCertificateUsing sixRows domain allow p1454 c1454 = true := by
  decide +kernel

private def p1455 : Fin 15 → Option (Fin 3) := Function.update p1456 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1455 : checkCertificateUsing sixRows domain allow p1455 c1455 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1456 : checkCertificateUsing sixRows domain allow p1456 c1456 = true := by
  change (checkCertificateUsing sixRows domain allow p1453 c1453 && checkCertificateUsing sixRows domain allow p1454 c1454 && checkCertificateUsing sixRows domain allow p1455 c1455) = true
  simp only [checked1453, checked1454, checked1455] <;> rfl

private def p1571 : Fin 15 → Option (Fin 3) := Function.update p1669 3 (some 1)
private def p1457 : Fin 15 → Option (Fin 3) := Function.update p1571 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1457 : checkCertificateUsing sixRows domain allow p1457 c1457 = true := by
  decide +kernel

private def p1569 : Fin 15 → Option (Fin 3) := Function.update p1571 6 (some 1)
private def p1482 : Fin 15 → Option (Fin 3) := Function.update p1569 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1482 : checkCertificateUsing sixRows domain allow p1482 c1482 = true := by
  decide +kernel

private def p1543 : Fin 15 → Option (Fin 3) := Function.update p1569 4 (some 1)
private def p1483 : Fin 15 → Option (Fin 3) := Function.update p1543 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1483 : checkCertificateUsing sixRows domain allow p1483 c1483 = true := by
  decide +kernel

private def p1541 : Fin 15 → Option (Fin 3) := Function.update p1543 7 (some 1)
private def p1538 : Fin 15 → Option (Fin 3) := Function.update p1541 9 (some 0)
private def p1499 : Fin 15 → Option (Fin 3) := Function.update p1538 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1499 : checkCertificateUsing sixRows domain allow p1499 c1499 = true := by
  decide +kernel

private def p1521 : Fin 15 → Option (Fin 3) := Function.update p1538 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1521 : checkCertificateUsing sixRows domain allow p1521 c1521 = true := by
  decide +kernel

private def p1537 : Fin 15 → Option (Fin 3) := Function.update p1538 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1537 : checkCertificateUsing sixRows domain allow p1537 c1537 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1538 : checkCertificateUsing sixRows domain allow p1538 c1538 = true := by
  change (checkCertificateUsing sixRows domain allow p1499 c1499 && checkCertificateUsing sixRows domain allow p1521 c1521 && checkCertificateUsing sixRows domain allow p1537 c1537) = true
  simp only [checked1499, checked1521, checked1537] <;> rfl

private def p1539 : Fin 15 → Option (Fin 3) := Function.update p1541 9 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1539 : checkCertificateUsing sixRows domain allow p1539 c1539 = true := by
  decide +kernel

private def p1540 : Fin 15 → Option (Fin 3) := Function.update p1541 9 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1540 : checkCertificateUsing sixRows domain allow p1540 c1540 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1541 : checkCertificateUsing sixRows domain allow p1541 c1541 = true := by
  change (checkCertificateUsing sixRows domain allow p1538 c1538 && checkCertificateUsing sixRows domain allow p1539 c1539 && checkCertificateUsing sixRows domain allow p1540 c1540) = true
  simp only [checked1538, checked1539, checked1540] <;> rfl

private def p1542 : Fin 15 → Option (Fin 3) := Function.update p1543 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1542 : checkCertificateUsing sixRows domain allow p1542 c1542 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1543 : checkCertificateUsing sixRows domain allow p1543 c1543 = true := by
  change (checkCertificateUsing sixRows domain allow p1483 c1483 && checkCertificateUsing sixRows domain allow p1541 c1541 && checkCertificateUsing sixRows domain allow p1542 c1542) = true
  simp only [checked1483, checked1541, checked1542] <;> rfl

private def p1568 : Fin 15 → Option (Fin 3) := Function.update p1569 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1568 : checkCertificateUsing sixRows domain allow p1568 c1568 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1569 : checkCertificateUsing sixRows domain allow p1569 c1569 = true := by
  change (checkCertificateUsing sixRows domain allow p1482 c1482 && checkCertificateUsing sixRows domain allow p1543 c1543 && checkCertificateUsing sixRows domain allow p1568 c1568) = true
  simp only [checked1482, checked1543, checked1568] <;> rfl

private def p1570 : Fin 15 → Option (Fin 3) := Function.update p1571 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1570 : checkCertificateUsing sixRows domain allow p1570 c1570 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1571 : checkCertificateUsing sixRows domain allow p1571 c1571 = true := by
  change (checkCertificateUsing sixRows domain allow p1457 c1457 && checkCertificateUsing sixRows domain allow p1569 c1569 && checkCertificateUsing sixRows domain allow p1570 c1570) = true
  simp only [checked1457, checked1569, checked1570] <;> rfl

private def p1668 : Fin 15 → Option (Fin 3) := Function.update p1669 3 (some 2)
private def p1572 : Fin 15 → Option (Fin 3) := Function.update p1668 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1572 : checkCertificateUsing sixRows domain allow p1572 c1572 = true := by
  decide +kernel

private def p1573 : Fin 15 → Option (Fin 3) := Function.update p1668 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1573 : checkCertificateUsing sixRows domain allow p1573 c1573 = true := by
  decide +kernel

private def p1667 : Fin 15 → Option (Fin 3) := Function.update p1668 6 (some 2)
private def p1598 : Fin 15 → Option (Fin 3) := Function.update p1667 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1598 : checkCertificateUsing sixRows domain allow p1598 c1598 = true := by
  decide +kernel

private def p1629 : Fin 15 → Option (Fin 3) := Function.update p1667 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1629 : checkCertificateUsing sixRows domain allow p1629 c1629 = true := by
  decide +kernel

private def p1666 : Fin 15 → Option (Fin 3) := Function.update p1667 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1666 : checkCertificateUsing sixRows domain allow p1666 c1666 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1667 : checkCertificateUsing sixRows domain allow p1667 c1667 = true := by
  change (checkCertificateUsing sixRows domain allow p1598 c1598 && checkCertificateUsing sixRows domain allow p1629 c1629 && checkCertificateUsing sixRows domain allow p1666 c1666) = true
  simp only [checked1598, checked1629, checked1666] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1668 : checkCertificateUsing sixRows domain allow p1668 c1668 = true := by
  change (checkCertificateUsing sixRows domain allow p1572 c1572 && checkCertificateUsing sixRows domain allow p1573 c1573 && checkCertificateUsing sixRows domain allow p1667 c1667) = true
  simp only [checked1572, checked1573, checked1667] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1669 : checkCertificateUsing sixRows domain allow p1669 c1669 = true := by
  change (checkCertificateUsing sixRows domain allow p1456 c1456 && checkCertificateUsing sixRows domain allow p1571 c1571 && checkCertificateUsing sixRows domain allow p1668 c1668) = true
  simp only [checked1456, checked1571, checked1668] <;> rfl

private def p1670 : Fin 15 → Option (Fin 3) := Function.update p1672 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1670 : checkCertificateUsing sixRows domain allow p1670 c1670 = true := by
  decide +kernel

private def p1671 : Fin 15 → Option (Fin 3) := Function.update p1672 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1671 : checkCertificateUsing sixRows domain allow p1671 c1671 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1672 : checkCertificateUsing sixRows domain allow p1672 c1672 = true := by
  change (checkCertificateUsing sixRows domain allow p1669 c1669 && checkCertificateUsing sixRows domain allow p1670 c1670 && checkCertificateUsing sixRows domain allow p1671 c1671) = true
  simp only [checked1669, checked1670, checked1671] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1673 : checkCertificateUsing sixRows domain allow p1673 c1673 = true := by
  change (checkCertificateUsing sixRows domain allow p1232 c1232 && checkCertificateUsing sixRows domain allow p1359 c1359 && checkCertificateUsing sixRows domain allow p1672 c1672) = true
  simp only [checked1232, checked1359, checked1672] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1674 : checkCertificateUsing sixRows domain allow p1674 c1674 = true := by
  change (checkCertificateUsing sixRows domain allow p537 c537 && checkCertificateUsing sixRows domain allow p1105 c1105 && checkCertificateUsing sixRows domain allow p1673 c1673) = true
  simp only [checked537, checked1105, checked1673] <;> rfl

theorem SixHole2_checked :
    checkCertificate sixRows {0,1,3,4,5,6,7,8,9,10,11,12,13,14} SixHole2Constraints
      (fun _ => none) SixHole2Certificate = true := by
  rw [SixHole2Constraints, checkCertificate_triples]
  exact checked1674

end LinearQuartets
