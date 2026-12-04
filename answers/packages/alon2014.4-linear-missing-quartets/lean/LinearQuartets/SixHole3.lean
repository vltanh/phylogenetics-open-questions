module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,2,4,5,6,7,8,9,10,11,12,13,14}
@[expose] def SixHole3Constraints : Finset (Finset (Fin 15)) := triples ({0,1,2,4,5,6,7,8,9,10,11,12,13,14} : Finset (Fin 15))
private def allow (S : Finset (Fin 15)) : Bool := decide (S ⊆ domain ∧ S.card = 3)

private def c0 : Certificate 15 105 := .leaf 52
private def c1 : Certificate 15 105 := .bad {6,9,14}
private def c2 : Certificate 15 105 := .bad {6,9,14}
private def c3 : Certificate 15 105 := .split 14 c0 c1 c2
private def c4 : Certificate 15 105 := .bad {4,9,13}
private def c5 : Certificate 15 105 := .bad {4,9,13}
private def c6 : Certificate 15 105 := .split 13 c3 c4 c5
private def c7 : Certificate 15 105 := .bad {4,9,13}
private def c8 : Certificate 15 105 := .bad {6,9,14}
private def c9 : Certificate 15 105 := .leaf 67
private def c10 : Certificate 15 105 := .bad {6,9,14}
private def c11 : Certificate 15 105 := .split 14 c8 c9 c10
private def c12 : Certificate 15 105 := .bad {4,9,13}
private def c13 : Certificate 15 105 := .split 13 c7 c11 c12
private def c14 : Certificate 15 105 := .bad {4,9,13}
private def c15 : Certificate 15 105 := .bad {4,9,13}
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
private def c36 : Certificate 15 105 := .bad {4,9,13}
private def c37 : Certificate 15 105 := .bad {4,9,13}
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
private def c58 : Certificate 15 105 := .bad {4,9,13}
private def c59 : Certificate 15 105 := .bad {4,9,13}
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
private def c79 : Certificate 15 105 := .bad {4,9,13}
private def c80 : Certificate 15 105 := .bad {6,7,14}
private def c81 : Certificate 15 105 := .leaf 63
private def c82 : Certificate 15 105 := .bad {6,7,14}
private def c83 : Certificate 15 105 := .split 14 c80 c81 c82
private def c84 : Certificate 15 105 := .bad {4,9,13}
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
private def c116 : Certificate 15 105 := .bad {4,9,13}
private def c117 : Certificate 15 105 := .bad {4,9,13}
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
private def c132 : Certificate 15 105 := .bad {4,9,13}
private def c133 : Certificate 15 105 := .bad {4,9,13}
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
private def c151 : Certificate 15 105 := .bad {4,9,13}
private def c152 : Certificate 15 105 := .bad {6,7,14}
private def c153 : Certificate 15 105 := .leaf 70
private def c154 : Certificate 15 105 := .bad {6,7,14}
private def c155 : Certificate 15 105 := .split 14 c152 c153 c154
private def c156 : Certificate 15 105 := .bad {4,9,13}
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
private def c171 : Certificate 15 105 := .bad {4,9,13}
private def c172 : Certificate 15 105 := .bad {6,7,14}
private def c173 : Certificate 15 105 := .bad {6,7,14}
private def c174 : Certificate 15 105 := .leaf 85
private def c175 : Certificate 15 105 := .split 14 c172 c173 c174
private def c176 : Certificate 15 105 := .bad {4,9,13}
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
private def c189 : Certificate 15 105 := .bad {4,9,13}
private def c190 : Certificate 15 105 := .bad {4,9,13}
private def c191 : Certificate 15 105 := .split 13 c188 c189 c190
private def c192 : Certificate 15 105 := .bad {1,8,12}
private def c193 : Certificate 15 105 := .bad {1,8,12}
private def c194 : Certificate 15 105 := .split 12 c191 c192 c193
private def c195 : Certificate 15 105 := .bad {6,8,9}
private def c196 : Certificate 15 105 := .bad {6,8,9}
private def c197 : Certificate 15 105 := .split 9 c194 c195 c196
private def c198 : Certificate 15 105 := .bad {6,8,9}
private def c199 : Certificate 15 105 := .bad {1,8,12}
private def c200 : Certificate 15 105 := .bad {4,9,13}
private def c201 : Certificate 15 105 := .leaf 34
private def c202 : Certificate 15 105 := .bad {4,9,13}
private def c203 : Certificate 15 105 := .split 13 c200 c201 c202
private def c204 : Certificate 15 105 := .bad {1,8,12}
private def c205 : Certificate 15 105 := .split 12 c199 c203 c204
private def c206 : Certificate 15 105 := .bad {6,8,9}
private def c207 : Certificate 15 105 := .split 9 c198 c205 c206
private def c208 : Certificate 15 105 := .bad {6,8,9}
private def c209 : Certificate 15 105 := .bad {6,8,9}
private def c210 : Certificate 15 105 := .bad {1,8,12}
private def c211 : Certificate 15 105 := .bad {1,8,12}
private def c212 : Certificate 15 105 := .bad {4,9,13}
private def c213 : Certificate 15 105 := .bad {4,9,13}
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
private def c229 : Certificate 15 105 := .bad {0,2,4}
private def c230 : Certificate 15 105 := .bad {0,2,4}
private def c231 : Certificate 15 105 := .split 4 c228 c229 c230
private def c232 : Certificate 15 105 := .bad {0,2,4}
private def c233 : Certificate 15 105 := .bad {1,2,5}
private def c234 : Certificate 15 105 := .bad {0,2,7}
private def c235 : Certificate 15 105 := .bad {0,2,7}
private def c236 : Certificate 15 105 := .bad {1,2,8}
private def c237 : Certificate 15 105 := .bad {1,2,8}
private def c238 : Certificate 15 105 := .bad {7,8,9}
private def c239 : Certificate 15 105 := .bad {7,8,9}
private def c240 : Certificate 15 105 := .bad {0,2,11}
private def c241 : Certificate 15 105 := .bad {0,2,11}
private def c242 : Certificate 15 105 := .bad {1,2,12}
private def c243 : Certificate 15 105 := .bad {1,2,12}
private def c244 : Certificate 15 105 := .bad {4,5,13}
private def c245 : Certificate 15 105 := .bad {4,5,13}
private def c246 : Certificate 15 105 := .bad {6,7,14}
private def c247 : Certificate 15 105 := .bad {6,7,14}
private def c248 : Certificate 15 105 := .leaf 90
private def c249 : Certificate 15 105 := .split 14 c246 c247 c248
private def c250 : Certificate 15 105 := .bad {0,6,10}
private def c251 : Certificate 15 105 := .bad {0,6,10}
private def c252 : Certificate 15 105 := .split 10 c249 c250 c251
private def c253 : Certificate 15 105 := .bad {0,6,10}
private def c254 : Certificate 15 105 := .bad {6,7,14}
private def c255 : Certificate 15 105 := .leaf 92
private def c256 : Certificate 15 105 := .bad {6,7,14}
private def c257 : Certificate 15 105 := .split 14 c254 c255 c256
private def c258 : Certificate 15 105 := .bad {0,6,10}
private def c259 : Certificate 15 105 := .split 10 c253 c257 c258
private def c260 : Certificate 15 105 := .bad {0,6,10}
private def c261 : Certificate 15 105 := .bad {0,6,10}
private def c262 : Certificate 15 105 := .leaf 91
private def c263 : Certificate 15 105 := .bad {6,7,14}
private def c264 : Certificate 15 105 := .bad {6,7,14}
private def c265 : Certificate 15 105 := .split 14 c262 c263 c264
private def c266 : Certificate 15 105 := .split 10 c260 c261 c265
private def c267 : Certificate 15 105 := .split 6 c252 c259 c266
private def c268 : Certificate 15 105 := .split 13 c244 c245 c267
private def c269 : Certificate 15 105 := .split 12 c242 c243 c268
private def c270 : Certificate 15 105 := .split 11 c240 c241 c269
private def c271 : Certificate 15 105 := .split 9 c238 c239 c270
private def c272 : Certificate 15 105 := .split 8 c236 c237 c271
private def c273 : Certificate 15 105 := .split 7 c234 c235 c272
private def c274 : Certificate 15 105 := .bad {1,2,5}
private def c275 : Certificate 15 105 := .split 5 c233 c273 c274
private def c276 : Certificate 15 105 := .bad {0,2,4}
private def c277 : Certificate 15 105 := .split 4 c232 c275 c276
private def c278 : Certificate 15 105 := .bad {0,2,4}
private def c279 : Certificate 15 105 := .bad {0,2,4}
private def c280 : Certificate 15 105 := .bad {1,2,5}
private def c281 : Certificate 15 105 := .bad {1,2,5}
private def c282 : Certificate 15 105 := .bad {0,2,7}
private def c283 : Certificate 15 105 := .bad {0,2,7}
private def c284 : Certificate 15 105 := .bad {1,2,8}
private def c285 : Certificate 15 105 := .bad {1,2,8}
private def c286 : Certificate 15 105 := .bad {4,5,9}
private def c287 : Certificate 15 105 := .bad {4,5,9}
private def c288 : Certificate 15 105 := .bad {0,2,11}
private def c289 : Certificate 15 105 := .bad {0,2,11}
private def c290 : Certificate 15 105 := .bad {1,2,12}
private def c291 : Certificate 15 105 := .bad {1,2,12}
private def c292 : Certificate 15 105 := .bad {11,12,13}
private def c293 : Certificate 15 105 := .bad {11,12,13}
private def c294 : Certificate 15 105 := .bad {6,7,14}
private def c295 : Certificate 15 105 := .bad {6,7,14}
private def c296 : Certificate 15 105 := .leaf 0
private def c297 : Certificate 15 105 := .split 14 c294 c295 c296
private def c298 : Certificate 15 105 := .bad {0,6,10}
private def c299 : Certificate 15 105 := .bad {0,6,10}
private def c300 : Certificate 15 105 := .split 10 c297 c298 c299
private def c301 : Certificate 15 105 := .bad {0,6,10}
private def c302 : Certificate 15 105 := .bad {6,7,14}
private def c303 : Certificate 15 105 := .leaf 2
private def c304 : Certificate 15 105 := .bad {6,7,14}
private def c305 : Certificate 15 105 := .split 14 c302 c303 c304
private def c306 : Certificate 15 105 := .bad {0,6,10}
private def c307 : Certificate 15 105 := .split 10 c301 c305 c306
private def c308 : Certificate 15 105 := .bad {0,6,10}
private def c309 : Certificate 15 105 := .bad {0,6,10}
private def c310 : Certificate 15 105 := .leaf 1
private def c311 : Certificate 15 105 := .bad {6,7,14}
private def c312 : Certificate 15 105 := .bad {6,7,14}
private def c313 : Certificate 15 105 := .split 14 c310 c311 c312
private def c314 : Certificate 15 105 := .split 10 c308 c309 c313
private def c315 : Certificate 15 105 := .split 6 c300 c307 c314
private def c316 : Certificate 15 105 := .split 13 c292 c293 c315
private def c317 : Certificate 15 105 := .split 12 c290 c291 c316
private def c318 : Certificate 15 105 := .split 11 c288 c289 c317
private def c319 : Certificate 15 105 := .split 9 c286 c287 c318
private def c320 : Certificate 15 105 := .split 8 c284 c285 c319
private def c321 : Certificate 15 105 := .split 7 c282 c283 c320
private def c322 : Certificate 15 105 := .split 5 c280 c281 c321
private def c323 : Certificate 15 105 := .split 4 c278 c279 c322
private def c324 : Certificate 15 105 := .split 2 c231 c277 c323
private def c325 : Certificate 15 105 := .bad {0,1,6}
private def c326 : Certificate 15 105 := .bad {0,1,6}
private def c327 : Certificate 15 105 := .bad {0,1,10}
private def c328 : Certificate 15 105 := .bad {0,1,10}
private def c329 : Certificate 15 105 := .bad {1,2,5}
private def c330 : Certificate 15 105 := .bad {1,2,5}
private def c331 : Certificate 15 105 := .bad {1,2,8}
private def c332 : Certificate 15 105 := .bad {4,5,9}
private def c333 : Certificate 15 105 := .bad {1,2,12}
private def c334 : Certificate 15 105 := .bad {4,5,13}
private def c335 : Certificate 15 105 := .bad {6,7,14}
private def c336 : Certificate 15 105 := .leaf 69
private def c337 : Certificate 15 105 := .bad {6,7,14}
private def c338 : Certificate 15 105 := .split 14 c335 c336 c337
private def c339 : Certificate 15 105 := .bad {0,7,11}
private def c340 : Certificate 15 105 := .bad {0,7,11}
private def c341 : Certificate 15 105 := .split 11 c338 c339 c340
private def c342 : Certificate 15 105 := .bad {0,7,11}
private def c343 : Certificate 15 105 := .bad {6,7,14}
private def c344 : Certificate 15 105 := .bad {6,7,14}
private def c345 : Certificate 15 105 := .leaf 84
private def c346 : Certificate 15 105 := .split 14 c343 c344 c345
private def c347 : Certificate 15 105 := .bad {0,7,11}
private def c348 : Certificate 15 105 := .split 11 c342 c346 c347
private def c349 : Certificate 15 105 := .bad {0,7,11}
private def c350 : Certificate 15 105 := .bad {0,7,11}
private def c351 : Certificate 15 105 := .leaf 33
private def c352 : Certificate 15 105 := .bad {6,7,14}
private def c353 : Certificate 15 105 := .bad {6,7,14}
private def c354 : Certificate 15 105 := .split 14 c351 c352 c353
private def c355 : Certificate 15 105 := .split 11 c349 c350 c354
private def c356 : Certificate 15 105 := .split 7 c341 c348 c355
private def c357 : Certificate 15 105 := .bad {4,5,13}
private def c358 : Certificate 15 105 := .split 13 c334 c356 c357
private def c359 : Certificate 15 105 := .bad {1,2,12}
private def c360 : Certificate 15 105 := .split 12 c333 c358 c359
private def c361 : Certificate 15 105 := .bad {4,5,9}
private def c362 : Certificate 15 105 := .split 9 c332 c360 c361
private def c363 : Certificate 15 105 := .bad {1,2,8}
private def c364 : Certificate 15 105 := .split 8 c331 c362 c363
private def c365 : Certificate 15 105 := .split 5 c329 c330 c364
private def c366 : Certificate 15 105 := .bad {0,2,4}
private def c367 : Certificate 15 105 := .bad {0,2,4}
private def c368 : Certificate 15 105 := .split 4 c365 c366 c367
private def c369 : Certificate 15 105 := .bad {0,2,4}
private def c370 : Certificate 15 105 := .bad {0,2,7}
private def c371 : Certificate 15 105 := .bad {0,2,7}
private def c372 : Certificate 15 105 := .bad {0,2,11}
private def c373 : Certificate 15 105 := .bad {0,2,11}
private def c374 : Certificate 15 105 := .leaf 57
private def c375 : Certificate 15 105 := .bad {4,5,13}
private def c376 : Certificate 15 105 := .bad {4,5,13}
private def c377 : Certificate 15 105 := .split 13 c374 c375 c376
private def c378 : Certificate 15 105 := .bad {1,5,12}
private def c379 : Certificate 15 105 := .bad {1,5,12}
private def c380 : Certificate 15 105 := .split 12 c377 c378 c379
private def c381 : Certificate 15 105 := .bad {1,5,12}
private def c382 : Certificate 15 105 := .bad {1,5,12}
private def c383 : Certificate 15 105 := .bad {4,5,13}
private def c384 : Certificate 15 105 := .bad {4,5,13}
private def c385 : Certificate 15 105 := .leaf 96
private def c386 : Certificate 15 105 := .split 13 c383 c384 c385
private def c387 : Certificate 15 105 := .split 12 c381 c382 c386
private def c388 : Certificate 15 105 := .bad {1,5,12}
private def c389 : Certificate 15 105 := .bad {4,5,13}
private def c390 : Certificate 15 105 := .leaf 36
private def c391 : Certificate 15 105 := .bad {4,5,13}
private def c392 : Certificate 15 105 := .split 13 c389 c390 c391
private def c393 : Certificate 15 105 := .bad {1,5,12}
private def c394 : Certificate 15 105 := .split 12 c388 c392 c393
private def c395 : Certificate 15 105 := .split 5 c380 c387 c394
private def c396 : Certificate 15 105 := .bad {6,7,14}
private def c397 : Certificate 15 105 := .bad {6,7,14}
private def c398 : Certificate 15 105 := .split 14 c395 c396 c397
private def c399 : Certificate 15 105 := .split 11 c372 c373 c398
private def c400 : Certificate 15 105 := .bad {6,8,9}
private def c401 : Certificate 15 105 := .bad {6,8,9}
private def c402 : Certificate 15 105 := .split 9 c399 c400 c401
private def c403 : Certificate 15 105 := .bad {1,2,8}
private def c404 : Certificate 15 105 := .bad {1,2,8}
private def c405 : Certificate 15 105 := .split 8 c402 c403 c404
private def c406 : Certificate 15 105 := .split 7 c370 c371 c405
private def c407 : Certificate 15 105 := .bad {0,2,4}
private def c408 : Certificate 15 105 := .split 4 c369 c406 c407
private def c409 : Certificate 15 105 := .bad {0,2,4}
private def c410 : Certificate 15 105 := .bad {0,2,4}
private def c411 : Certificate 15 105 := .bad {1,2,5}
private def c412 : Certificate 15 105 := .bad {1,2,5}
private def c413 : Certificate 15 105 := .bad {0,2,7}
private def c414 : Certificate 15 105 := .bad {0,2,7}
private def c415 : Certificate 15 105 := .bad {1,2,8}
private def c416 : Certificate 15 105 := .bad {1,2,8}
private def c417 : Certificate 15 105 := .bad {4,5,9}
private def c418 : Certificate 15 105 := .bad {4,5,9}
private def c419 : Certificate 15 105 := .bad {0,2,11}
private def c420 : Certificate 15 105 := .bad {0,2,11}
private def c421 : Certificate 15 105 := .bad {1,2,12}
private def c422 : Certificate 15 105 := .bad {10,12,13}
private def c423 : Certificate 15 105 := .leaf 5
private def c424 : Certificate 15 105 := .bad {6,7,14}
private def c425 : Certificate 15 105 := .bad {6,7,14}
private def c426 : Certificate 15 105 := .split 14 c423 c424 c425
private def c427 : Certificate 15 105 := .bad {10,12,13}
private def c428 : Certificate 15 105 := .split 13 c422 c426 c427
private def c429 : Certificate 15 105 := .bad {1,2,12}
private def c430 : Certificate 15 105 := .split 12 c421 c428 c429
private def c431 : Certificate 15 105 := .split 11 c419 c420 c430
private def c432 : Certificate 15 105 := .split 9 c417 c418 c431
private def c433 : Certificate 15 105 := .split 8 c415 c416 c432
private def c434 : Certificate 15 105 := .split 7 c413 c414 c433
private def c435 : Certificate 15 105 := .split 5 c411 c412 c434
private def c436 : Certificate 15 105 := .split 4 c409 c410 c435
private def c437 : Certificate 15 105 := .split 2 c368 c408 c436
private def c438 : Certificate 15 105 := .split 10 c327 c328 c437
private def c439 : Certificate 15 105 := .split 6 c325 c326 c438
private def c440 : Certificate 15 105 := .bad {0,1,6}
private def c441 : Certificate 15 105 := .bad {0,1,6}
private def c442 : Certificate 15 105 := .bad {0,1,10}
private def c443 : Certificate 15 105 := .bad {0,1,10}
private def c444 : Certificate 15 105 := .bad {1,2,5}
private def c445 : Certificate 15 105 := .bad {1,2,8}
private def c446 : Certificate 15 105 := .bad {4,5,9}
private def c447 : Certificate 15 105 := .bad {1,2,12}
private def c448 : Certificate 15 105 := .bad {4,5,13}
private def c449 : Certificate 15 105 := .bad {6,7,14}
private def c450 : Certificate 15 105 := .leaf 71
private def c451 : Certificate 15 105 := .bad {6,7,14}
private def c452 : Certificate 15 105 := .split 14 c449 c450 c451
private def c453 : Certificate 15 105 := .bad {0,7,11}
private def c454 : Certificate 15 105 := .bad {0,7,11}
private def c455 : Certificate 15 105 := .split 11 c452 c453 c454
private def c456 : Certificate 15 105 := .bad {0,7,11}
private def c457 : Certificate 15 105 := .bad {6,7,14}
private def c458 : Certificate 15 105 := .bad {6,7,14}
private def c459 : Certificate 15 105 := .leaf 86
private def c460 : Certificate 15 105 := .split 14 c457 c458 c459
private def c461 : Certificate 15 105 := .bad {0,7,11}
private def c462 : Certificate 15 105 := .split 11 c456 c460 c461
private def c463 : Certificate 15 105 := .bad {0,7,11}
private def c464 : Certificate 15 105 := .bad {0,7,11}
private def c465 : Certificate 15 105 := .leaf 35
private def c466 : Certificate 15 105 := .bad {6,7,14}
private def c467 : Certificate 15 105 := .bad {6,7,14}
private def c468 : Certificate 15 105 := .split 14 c465 c466 c467
private def c469 : Certificate 15 105 := .split 11 c463 c464 c468
private def c470 : Certificate 15 105 := .split 7 c455 c462 c469
private def c471 : Certificate 15 105 := .bad {4,5,13}
private def c472 : Certificate 15 105 := .split 13 c448 c470 c471
private def c473 : Certificate 15 105 := .bad {1,2,12}
private def c474 : Certificate 15 105 := .split 12 c447 c472 c473
private def c475 : Certificate 15 105 := .bad {4,5,9}
private def c476 : Certificate 15 105 := .split 9 c446 c474 c475
private def c477 : Certificate 15 105 := .bad {1,2,8}
private def c478 : Certificate 15 105 := .split 8 c445 c476 c477
private def c479 : Certificate 15 105 := .bad {1,2,5}
private def c480 : Certificate 15 105 := .split 5 c444 c478 c479
private def c481 : Certificate 15 105 := .bad {0,2,4}
private def c482 : Certificate 15 105 := .bad {0,2,4}
private def c483 : Certificate 15 105 := .split 4 c480 c481 c482
private def c484 : Certificate 15 105 := .bad {0,2,4}
private def c485 : Certificate 15 105 := .bad {1,2,5}
private def c486 : Certificate 15 105 := .bad {0,2,7}
private def c487 : Certificate 15 105 := .bad {0,2,7}
private def c488 : Certificate 15 105 := .bad {1,2,8}
private def c489 : Certificate 15 105 := .bad {6,8,9}
private def c490 : Certificate 15 105 := .bad {0,2,11}
private def c491 : Certificate 15 105 := .bad {0,2,11}
private def c492 : Certificate 15 105 := .bad {1,2,12}
private def c493 : Certificate 15 105 := .bad {1,2,12}
private def c494 : Certificate 15 105 := .bad {4,5,13}
private def c495 : Certificate 15 105 := .bad {4,5,13}
private def c496 : Certificate 15 105 := .leaf 95
private def c497 : Certificate 15 105 := .bad {6,7,14}
private def c498 : Certificate 15 105 := .bad {6,7,14}
private def c499 : Certificate 15 105 := .split 14 c496 c497 c498
private def c500 : Certificate 15 105 := .split 13 c494 c495 c499
private def c501 : Certificate 15 105 := .split 12 c492 c493 c500
private def c502 : Certificate 15 105 := .split 11 c490 c491 c501
private def c503 : Certificate 15 105 := .bad {6,8,9}
private def c504 : Certificate 15 105 := .split 9 c489 c502 c503
private def c505 : Certificate 15 105 := .bad {1,2,8}
private def c506 : Certificate 15 105 := .split 8 c488 c504 c505
private def c507 : Certificate 15 105 := .split 7 c486 c487 c506
private def c508 : Certificate 15 105 := .bad {1,2,5}
private def c509 : Certificate 15 105 := .split 5 c485 c507 c508
private def c510 : Certificate 15 105 := .bad {0,2,4}
private def c511 : Certificate 15 105 := .split 4 c484 c509 c510
private def c512 : Certificate 15 105 := .bad {0,2,4}
private def c513 : Certificate 15 105 := .bad {0,2,4}
private def c514 : Certificate 15 105 := .bad {0,2,7}
private def c515 : Certificate 15 105 := .bad {0,2,7}
private def c516 : Certificate 15 105 := .bad {0,2,11}
private def c517 : Certificate 15 105 := .bad {0,2,11}
private def c518 : Certificate 15 105 := .leaf 45
private def c519 : Certificate 15 105 := .bad {4,5,9}
private def c520 : Certificate 15 105 := .bad {4,5,9}
private def c521 : Certificate 15 105 := .split 9 c518 c519 c520
private def c522 : Certificate 15 105 := .bad {1,5,8}
private def c523 : Certificate 15 105 := .bad {1,5,8}
private def c524 : Certificate 15 105 := .split 8 c521 c522 c523
private def c525 : Certificate 15 105 := .bad {1,5,8}
private def c526 : Certificate 15 105 := .bad {4,5,9}
private def c527 : Certificate 15 105 := .leaf 24
private def c528 : Certificate 15 105 := .bad {4,5,9}
private def c529 : Certificate 15 105 := .split 9 c526 c527 c528
private def c530 : Certificate 15 105 := .bad {1,5,8}
private def c531 : Certificate 15 105 := .split 8 c525 c529 c530
private def c532 : Certificate 15 105 := .bad {1,5,8}
private def c533 : Certificate 15 105 := .bad {1,5,8}
private def c534 : Certificate 15 105 := .bad {4,5,9}
private def c535 : Certificate 15 105 := .bad {4,5,9}
private def c536 : Certificate 15 105 := .leaf 6
private def c537 : Certificate 15 105 := .split 9 c534 c535 c536
private def c538 : Certificate 15 105 := .split 8 c532 c533 c537
private def c539 : Certificate 15 105 := .split 5 c524 c531 c538
private def c540 : Certificate 15 105 := .bad {6,7,14}
private def c541 : Certificate 15 105 := .bad {6,7,14}
private def c542 : Certificate 15 105 := .split 14 c539 c540 c541
private def c543 : Certificate 15 105 := .bad {10,12,13}
private def c544 : Certificate 15 105 := .bad {10,12,13}
private def c545 : Certificate 15 105 := .split 13 c542 c543 c544
private def c546 : Certificate 15 105 := .bad {1,2,12}
private def c547 : Certificate 15 105 := .bad {1,2,12}
private def c548 : Certificate 15 105 := .split 12 c545 c546 c547
private def c549 : Certificate 15 105 := .split 11 c516 c517 c548
private def c550 : Certificate 15 105 := .split 7 c514 c515 c549
private def c551 : Certificate 15 105 := .split 4 c512 c513 c550
private def c552 : Certificate 15 105 := .split 2 c483 c511 c551
private def c553 : Certificate 15 105 := .split 10 c442 c443 c552
private def c554 : Certificate 15 105 := .split 6 c440 c441 c553
private def c555 : Certificate 15 105 := .split 1 c324 c439 c554
private def c556 : Certificate 15 105 := .bad {0,1,6}
private def c557 : Certificate 15 105 := .bad {0,1,10}
private def c558 : Certificate 15 105 := .bad {0,2,4}
private def c559 : Certificate 15 105 := .bad {0,2,4}
private def c560 : Certificate 15 105 := .bad {0,2,7}
private def c561 : Certificate 15 105 := .bad {0,2,11}
private def c562 : Certificate 15 105 := .leaf 54
private def c563 : Certificate 15 105 := .bad {6,8,14}
private def c564 : Certificate 15 105 := .bad {6,8,14}
private def c565 : Certificate 15 105 := .split 14 c562 c563 c564
private def c566 : Certificate 15 105 := .bad {1,8,12}
private def c567 : Certificate 15 105 := .bad {1,8,12}
private def c568 : Certificate 15 105 := .split 12 c565 c566 c567
private def c569 : Certificate 15 105 := .bad {1,8,12}
private def c570 : Certificate 15 105 := .bad {6,8,14}
private def c571 : Certificate 15 105 := .bad {6,8,14}
private def c572 : Certificate 15 105 := .leaf 81
private def c573 : Certificate 15 105 := .split 14 c570 c571 c572
private def c574 : Certificate 15 105 := .bad {1,8,12}
private def c575 : Certificate 15 105 := .split 12 c569 c573 c574
private def c576 : Certificate 15 105 := .bad {1,8,12}
private def c577 : Certificate 15 105 := .bad {1,8,12}
private def c578 : Certificate 15 105 := .bad {6,8,14}
private def c579 : Certificate 15 105 := .leaf 30
private def c580 : Certificate 15 105 := .bad {6,8,14}
private def c581 : Certificate 15 105 := .split 14 c578 c579 c580
private def c582 : Certificate 15 105 := .split 12 c576 c577 c581
private def c583 : Certificate 15 105 := .split 8 c568 c575 c582
private def c584 : Certificate 15 105 := .bad {4,5,13}
private def c585 : Certificate 15 105 := .bad {4,5,13}
private def c586 : Certificate 15 105 := .split 13 c583 c584 c585
private def c587 : Certificate 15 105 := .bad {0,2,11}
private def c588 : Certificate 15 105 := .split 11 c561 c586 c587
private def c589 : Certificate 15 105 := .bad {4,5,9}
private def c590 : Certificate 15 105 := .bad {4,5,9}
private def c591 : Certificate 15 105 := .split 9 c588 c589 c590
private def c592 : Certificate 15 105 := .bad {0,2,7}
private def c593 : Certificate 15 105 := .split 7 c560 c591 c592
private def c594 : Certificate 15 105 := .bad {1,2,5}
private def c595 : Certificate 15 105 := .bad {1,2,5}
private def c596 : Certificate 15 105 := .split 5 c593 c594 c595
private def c597 : Certificate 15 105 := .split 4 c558 c559 c596
private def c598 : Certificate 15 105 := .bad {1,2,5}
private def c599 : Certificate 15 105 := .bad {1,2,8}
private def c600 : Certificate 15 105 := .bad {1,2,8}
private def c601 : Certificate 15 105 := .bad {6,7,9}
private def c602 : Certificate 15 105 := .bad {1,2,12}
private def c603 : Certificate 15 105 := .bad {1,2,12}
private def c604 : Certificate 15 105 := .bad {6,7,14}
private def c605 : Certificate 15 105 := .bad {4,5,13}
private def c606 : Certificate 15 105 := .leaf 72
private def c607 : Certificate 15 105 := .bad {4,5,13}
private def c608 : Certificate 15 105 := .split 13 c605 c606 c607
private def c609 : Certificate 15 105 := .bad {0,4,11}
private def c610 : Certificate 15 105 := .bad {0,4,11}
private def c611 : Certificate 15 105 := .split 11 c608 c609 c610
private def c612 : Certificate 15 105 := .bad {0,4,11}
private def c613 : Certificate 15 105 := .bad {0,4,11}
private def c614 : Certificate 15 105 := .bad {4,5,13}
private def c615 : Certificate 15 105 := .bad {4,5,13}
private def c616 : Certificate 15 105 := .leaf 99
private def c617 : Certificate 15 105 := .split 13 c614 c615 c616
private def c618 : Certificate 15 105 := .split 11 c612 c613 c617
private def c619 : Certificate 15 105 := .bad {0,4,11}
private def c620 : Certificate 15 105 := .leaf 39
private def c621 : Certificate 15 105 := .bad {4,5,13}
private def c622 : Certificate 15 105 := .bad {4,5,13}
private def c623 : Certificate 15 105 := .split 13 c620 c621 c622
private def c624 : Certificate 15 105 := .bad {0,4,11}
private def c625 : Certificate 15 105 := .split 11 c619 c623 c624
private def c626 : Certificate 15 105 := .split 4 c611 c618 c625
private def c627 : Certificate 15 105 := .bad {6,7,14}
private def c628 : Certificate 15 105 := .split 14 c604 c626 c627
private def c629 : Certificate 15 105 := .split 12 c602 c603 c628
private def c630 : Certificate 15 105 := .bad {6,7,9}
private def c631 : Certificate 15 105 := .split 9 c601 c629 c630
private def c632 : Certificate 15 105 := .split 8 c599 c600 c631
private def c633 : Certificate 15 105 := .bad {0,2,7}
private def c634 : Certificate 15 105 := .bad {0,2,7}
private def c635 : Certificate 15 105 := .split 7 c632 c633 c634
private def c636 : Certificate 15 105 := .bad {1,2,5}
private def c637 : Certificate 15 105 := .split 5 c598 c635 c636
private def c638 : Certificate 15 105 := .bad {0,2,4}
private def c639 : Certificate 15 105 := .bad {0,2,4}
private def c640 : Certificate 15 105 := .bad {1,2,5}
private def c641 : Certificate 15 105 := .bad {1,2,5}
private def c642 : Certificate 15 105 := .bad {0,2,7}
private def c643 : Certificate 15 105 := .bad {0,2,7}
private def c644 : Certificate 15 105 := .bad {1,2,8}
private def c645 : Certificate 15 105 := .bad {1,2,8}
private def c646 : Certificate 15 105 := .bad {4,5,9}
private def c647 : Certificate 15 105 := .bad {4,5,9}
private def c648 : Certificate 15 105 := .bad {0,2,11}
private def c649 : Certificate 15 105 := .bad {1,2,12}
private def c650 : Certificate 15 105 := .bad {1,2,12}
private def c651 : Certificate 15 105 := .bad {6,7,14}
private def c652 : Certificate 15 105 := .leaf 4
private def c653 : Certificate 15 105 := .bad {6,7,14}
private def c654 : Certificate 15 105 := .split 14 c651 c652 c653
private def c655 : Certificate 15 105 := .bad {10,11,13}
private def c656 : Certificate 15 105 := .bad {10,11,13}
private def c657 : Certificate 15 105 := .split 13 c654 c655 c656
private def c658 : Certificate 15 105 := .split 12 c649 c650 c657
private def c659 : Certificate 15 105 := .bad {0,2,11}
private def c660 : Certificate 15 105 := .split 11 c648 c658 c659
private def c661 : Certificate 15 105 := .split 9 c646 c647 c660
private def c662 : Certificate 15 105 := .split 8 c644 c645 c661
private def c663 : Certificate 15 105 := .split 7 c642 c643 c662
private def c664 : Certificate 15 105 := .split 5 c640 c641 c663
private def c665 : Certificate 15 105 := .split 4 c638 c639 c664
private def c666 : Certificate 15 105 := .split 2 c597 c637 c665
private def c667 : Certificate 15 105 := .bad {0,1,10}
private def c668 : Certificate 15 105 := .split 10 c557 c666 c667
private def c669 : Certificate 15 105 := .bad {0,1,6}
private def c670 : Certificate 15 105 := .split 6 c556 c668 c669
private def c671 : Certificate 15 105 := .bad {0,2,4}
private def c672 : Certificate 15 105 := .bad {0,2,4}
private def c673 : Certificate 15 105 := .bad {1,2,5}
private def c674 : Certificate 15 105 := .bad {1,2,5}
private def c675 : Certificate 15 105 := .bad {0,2,7}
private def c676 : Certificate 15 105 := .bad {1,2,8}
private def c677 : Certificate 15 105 := .bad {4,5,9}
private def c678 : Certificate 15 105 := .bad {4,5,9}
private def c679 : Certificate 15 105 := .bad {0,2,11}
private def c680 : Certificate 15 105 := .bad {1,2,12}
private def c681 : Certificate 15 105 := .bad {6,7,14}
private def c682 : Certificate 15 105 := .bad {6,7,14}
private def c683 : Certificate 15 105 := .bad {10,11,13}
private def c684 : Certificate 15 105 := .bad {10,11,13}
private def c685 : Certificate 15 105 := .leaf 75
private def c686 : Certificate 15 105 := .split 13 c683 c684 c685
private def c687 : Certificate 15 105 := .leaf 76
private def c688 : Certificate 15 105 := .bad {10,11,13}
private def c689 : Certificate 15 105 := .bad {10,11,13}
private def c690 : Certificate 15 105 := .split 13 c687 c688 c689
private def c691 : Certificate 15 105 := .bad {10,11,13}
private def c692 : Certificate 15 105 := .leaf 77
private def c693 : Certificate 15 105 := .bad {10,11,13}
private def c694 : Certificate 15 105 := .split 13 c691 c692 c693
private def c695 : Certificate 15 105 := .split 10 c686 c690 c694
private def c696 : Certificate 15 105 := .split 14 c681 c682 c695
private def c697 : Certificate 15 105 := .bad {1,2,12}
private def c698 : Certificate 15 105 := .split 12 c680 c696 c697
private def c699 : Certificate 15 105 := .bad {0,2,11}
private def c700 : Certificate 15 105 := .split 11 c679 c698 c699
private def c701 : Certificate 15 105 := .split 9 c677 c678 c700
private def c702 : Certificate 15 105 := .bad {1,2,8}
private def c703 : Certificate 15 105 := .split 8 c676 c701 c702
private def c704 : Certificate 15 105 := .bad {0,2,7}
private def c705 : Certificate 15 105 := .split 7 c675 c703 c704
private def c706 : Certificate 15 105 := .split 5 c673 c674 c705
private def c707 : Certificate 15 105 := .split 4 c671 c672 c706
private def c708 : Certificate 15 105 := .leaf 53
private def c709 : Certificate 15 105 := .bad {6,9,14}
private def c710 : Certificate 15 105 := .bad {6,9,14}
private def c711 : Certificate 15 105 := .split 14 c708 c709 c710
private def c712 : Certificate 15 105 := .bad {4,9,13}
private def c713 : Certificate 15 105 := .bad {4,9,13}
private def c714 : Certificate 15 105 := .split 13 c711 c712 c713
private def c715 : Certificate 15 105 := .bad {4,9,13}
private def c716 : Certificate 15 105 := .bad {6,9,14}
private def c717 : Certificate 15 105 := .leaf 68
private def c718 : Certificate 15 105 := .bad {6,9,14}
private def c719 : Certificate 15 105 := .split 14 c716 c717 c718
private def c720 : Certificate 15 105 := .bad {4,9,13}
private def c721 : Certificate 15 105 := .split 13 c715 c719 c720
private def c722 : Certificate 15 105 := .bad {4,9,13}
private def c723 : Certificate 15 105 := .bad {4,9,13}
private def c724 : Certificate 15 105 := .bad {6,9,14}
private def c725 : Certificate 15 105 := .bad {6,9,14}
private def c726 : Certificate 15 105 := .leaf 29
private def c727 : Certificate 15 105 := .split 14 c724 c725 c726
private def c728 : Certificate 15 105 := .split 13 c722 c723 c727
private def c729 : Certificate 15 105 := .split 9 c714 c721 c728
private def c730 : Certificate 15 105 := .bad {10,11,12}
private def c731 : Certificate 15 105 := .bad {10,11,12}
private def c732 : Certificate 15 105 := .split 10 c729 c730 c731
private def c733 : Certificate 15 105 := .bad {1,5,12}
private def c734 : Certificate 15 105 := .bad {1,5,12}
private def c735 : Certificate 15 105 := .split 12 c732 c733 c734
private def c736 : Certificate 15 105 := .bad {4,5,9}
private def c737 : Certificate 15 105 := .bad {1,5,12}
private def c738 : Certificate 15 105 := .bad {1,5,12}
private def c739 : Certificate 15 105 := .bad {10,11,12}
private def c740 : Certificate 15 105 := .bad {4,5,13}
private def c741 : Certificate 15 105 := .bad {6,9,14}
private def c742 : Certificate 15 105 := .leaf 73
private def c743 : Certificate 15 105 := .bad {6,9,14}
private def c744 : Certificate 15 105 := .split 14 c741 c742 c743
private def c745 : Certificate 15 105 := .bad {4,5,13}
private def c746 : Certificate 15 105 := .split 13 c740 c744 c745
private def c747 : Certificate 15 105 := .bad {10,11,12}
private def c748 : Certificate 15 105 := .split 10 c739 c746 c747
private def c749 : Certificate 15 105 := .split 12 c737 c738 c748
private def c750 : Certificate 15 105 := .bad {4,5,9}
private def c751 : Certificate 15 105 := .split 9 c736 c749 c750
private def c752 : Certificate 15 105 := .bad {4,5,9}
private def c753 : Certificate 15 105 := .bad {1,5,12}
private def c754 : Certificate 15 105 := .bad {10,11,12}
private def c755 : Certificate 15 105 := .bad {10,11,12}
private def c756 : Certificate 15 105 := .bad {4,5,13}
private def c757 : Certificate 15 105 := .bad {6,9,14}
private def c758 : Certificate 15 105 := .leaf 64
private def c759 : Certificate 15 105 := .bad {6,9,14}
private def c760 : Certificate 15 105 := .split 14 c757 c758 c759
private def c761 : Certificate 15 105 := .bad {4,5,13}
private def c762 : Certificate 15 105 := .split 13 c756 c760 c761
private def c763 : Certificate 15 105 := .split 10 c754 c755 c762
private def c764 : Certificate 15 105 := .bad {1,5,12}
private def c765 : Certificate 15 105 := .split 12 c753 c763 c764
private def c766 : Certificate 15 105 := .bad {4,5,9}
private def c767 : Certificate 15 105 := .split 9 c752 c765 c766
private def c768 : Certificate 15 105 := .split 5 c735 c751 c767
private def c769 : Certificate 15 105 := .bad {0,4,11}
private def c770 : Certificate 15 105 := .bad {0,4,11}
private def c771 : Certificate 15 105 := .split 11 c768 c769 c770
private def c772 : Certificate 15 105 := .bad {0,4,11}
private def c773 : Certificate 15 105 := .bad {0,4,11}
private def c774 : Certificate 15 105 := .bad {10,11,12}
private def c775 : Certificate 15 105 := .bad {10,11,12}
private def c776 : Certificate 15 105 := .leaf 58
private def c777 : Certificate 15 105 := .bad {6,9,14}
private def c778 : Certificate 15 105 := .bad {6,9,14}
private def c779 : Certificate 15 105 := .split 14 c776 c777 c778
private def c780 : Certificate 15 105 := .bad {4,5,13}
private def c781 : Certificate 15 105 := .bad {4,5,13}
private def c782 : Certificate 15 105 := .split 13 c779 c780 c781
private def c783 : Certificate 15 105 := .split 10 c774 c775 c782
private def c784 : Certificate 15 105 := .bad {1,5,12}
private def c785 : Certificate 15 105 := .bad {1,5,12}
private def c786 : Certificate 15 105 := .split 12 c783 c784 c785
private def c787 : Certificate 15 105 := .bad {4,5,9}
private def c788 : Certificate 15 105 := .bad {4,5,9}
private def c789 : Certificate 15 105 := .split 9 c786 c787 c788
private def c790 : Certificate 15 105 := .bad {1,5,12}
private def c791 : Certificate 15 105 := .bad {1,5,12}
private def c792 : Certificate 15 105 := .bad {4,5,13}
private def c793 : Certificate 15 105 := .bad {4,5,13}
private def c794 : Certificate 15 105 := .bad {10,11,14}
private def c795 : Certificate 15 105 := .bad {10,11,14}
private def c796 : Certificate 15 105 := .leaf 97
private def c797 : Certificate 15 105 := .split 10 c794 c795 c796
private def c798 : Certificate 15 105 := .bad {6,9,14}
private def c799 : Certificate 15 105 := .bad {6,9,14}
private def c800 : Certificate 15 105 := .split 14 c797 c798 c799
private def c801 : Certificate 15 105 := .bad {6,9,14}
private def c802 : Certificate 15 105 := .bad {10,11,14}
private def c803 : Certificate 15 105 := .leaf 100
private def c804 : Certificate 15 105 := .bad {10,11,14}
private def c805 : Certificate 15 105 := .split 10 c802 c803 c804
private def c806 : Certificate 15 105 := .bad {6,9,14}
private def c807 : Certificate 15 105 := .split 14 c801 c805 c806
private def c808 : Certificate 15 105 := .bad {6,9,14}
private def c809 : Certificate 15 105 := .bad {6,9,14}
private def c810 : Certificate 15 105 := .leaf 93
private def c811 : Certificate 15 105 := .bad {10,11,14}
private def c812 : Certificate 15 105 := .bad {10,11,14}
private def c813 : Certificate 15 105 := .split 10 c810 c811 c812
private def c814 : Certificate 15 105 := .split 14 c808 c809 c813
private def c815 : Certificate 15 105 := .split 9 c800 c807 c814
private def c816 : Certificate 15 105 := .split 13 c792 c793 c815
private def c817 : Certificate 15 105 := .split 12 c790 c791 c816
private def c818 : Certificate 15 105 := .bad {1,5,12}
private def c819 : Certificate 15 105 := .bad {10,11,12}
private def c820 : Certificate 15 105 := .bad {10,11,12}
private def c821 : Certificate 15 105 := .bad {4,5,13}
private def c822 : Certificate 15 105 := .leaf 37
private def c823 : Certificate 15 105 := .bad {6,9,14}
private def c824 : Certificate 15 105 := .bad {6,9,14}
private def c825 : Certificate 15 105 := .split 14 c822 c823 c824
private def c826 : Certificate 15 105 := .bad {4,5,13}
private def c827 : Certificate 15 105 := .split 13 c821 c825 c826
private def c828 : Certificate 15 105 := .split 10 c819 c820 c827
private def c829 : Certificate 15 105 := .bad {1,5,12}
private def c830 : Certificate 15 105 := .split 12 c818 c828 c829
private def c831 : Certificate 15 105 := .bad {4,5,9}
private def c832 : Certificate 15 105 := .bad {4,5,9}
private def c833 : Certificate 15 105 := .split 9 c830 c831 c832
private def c834 : Certificate 15 105 := .split 5 c789 c817 c833
private def c835 : Certificate 15 105 := .split 11 c772 c773 c834
private def c836 : Certificate 15 105 := .bad {0,4,11}
private def c837 : Certificate 15 105 := .bad {10,11,12}
private def c838 : Certificate 15 105 := .leaf 49
private def c839 : Certificate 15 105 := .bad {6,9,14}
private def c840 : Certificate 15 105 := .bad {6,9,14}
private def c841 : Certificate 15 105 := .split 14 c838 c839 c840
private def c842 : Certificate 15 105 := .bad {4,5,13}
private def c843 : Certificate 15 105 := .bad {4,5,13}
private def c844 : Certificate 15 105 := .split 13 c841 c842 c843
private def c845 : Certificate 15 105 := .bad {10,11,12}
private def c846 : Certificate 15 105 := .split 10 c837 c844 c845
private def c847 : Certificate 15 105 := .bad {1,5,12}
private def c848 : Certificate 15 105 := .bad {1,5,12}
private def c849 : Certificate 15 105 := .split 12 c846 c847 c848
private def c850 : Certificate 15 105 := .bad {4,5,9}
private def c851 : Certificate 15 105 := .bad {4,5,9}
private def c852 : Certificate 15 105 := .split 9 c849 c850 c851
private def c853 : Certificate 15 105 := .bad {4,5,9}
private def c854 : Certificate 15 105 := .bad {1,5,12}
private def c855 : Certificate 15 105 := .bad {1,5,12}
private def c856 : Certificate 15 105 := .bad {10,11,12}
private def c857 : Certificate 15 105 := .bad {6,9,14}
private def c858 : Certificate 15 105 := .leaf 40
private def c859 : Certificate 15 105 := .bad {6,9,14}
private def c860 : Certificate 15 105 := .split 14 c857 c858 c859
private def c861 : Certificate 15 105 := .bad {4,5,13}
private def c862 : Certificate 15 105 := .bad {4,5,13}
private def c863 : Certificate 15 105 := .split 13 c860 c861 c862
private def c864 : Certificate 15 105 := .bad {10,11,12}
private def c865 : Certificate 15 105 := .split 10 c856 c863 c864
private def c866 : Certificate 15 105 := .split 12 c854 c855 c865
private def c867 : Certificate 15 105 := .bad {4,5,9}
private def c868 : Certificate 15 105 := .split 9 c853 c866 c867
private def c869 : Certificate 15 105 := .bad {4,5,9}
private def c870 : Certificate 15 105 := .bad {4,5,9}
private def c871 : Certificate 15 105 := .bad {1,5,12}
private def c872 : Certificate 15 105 := .bad {6,9,14}
private def c873 : Certificate 15 105 := .bad {6,9,14}
private def c874 : Certificate 15 105 := .bad {10,11,13}
private def c875 : Certificate 15 105 := .bad {10,11,13}
private def c876 : Certificate 15 105 := .leaf 18
private def c877 : Certificate 15 105 := .split 13 c874 c875 c876
private def c878 : Certificate 15 105 := .leaf 19
private def c879 : Certificate 15 105 := .bad {10,11,13}
private def c880 : Certificate 15 105 := .bad {10,11,13}
private def c881 : Certificate 15 105 := .split 13 c878 c879 c880
private def c882 : Certificate 15 105 := .bad {10,11,13}
private def c883 : Certificate 15 105 := .leaf 20
private def c884 : Certificate 15 105 := .bad {10,11,13}
private def c885 : Certificate 15 105 := .split 13 c882 c883 c884
private def c886 : Certificate 15 105 := .split 10 c877 c881 c885
private def c887 : Certificate 15 105 := .split 14 c872 c873 c886
private def c888 : Certificate 15 105 := .bad {1,5,12}
private def c889 : Certificate 15 105 := .split 12 c871 c887 c888
private def c890 : Certificate 15 105 := .split 9 c869 c870 c889
private def c891 : Certificate 15 105 := .split 5 c852 c868 c890
private def c892 : Certificate 15 105 := .bad {0,4,11}
private def c893 : Certificate 15 105 := .split 11 c836 c891 c892
private def c894 : Certificate 15 105 := .split 4 c771 c835 c893
private def c895 : Certificate 15 105 := .bad {1,2,8}
private def c896 : Certificate 15 105 := .bad {1,2,8}
private def c897 : Certificate 15 105 := .split 8 c894 c895 c896
private def c898 : Certificate 15 105 := .bad {0,2,7}
private def c899 : Certificate 15 105 := .bad {0,2,7}
private def c900 : Certificate 15 105 := .split 7 c897 c898 c899
private def c901 : Certificate 15 105 := .bad {0,2,4}
private def c902 : Certificate 15 105 := .bad {0,2,4}
private def c903 : Certificate 15 105 := .bad {1,2,5}
private def c904 : Certificate 15 105 := .bad {1,2,5}
private def c905 : Certificate 15 105 := .bad {0,2,7}
private def c906 : Certificate 15 105 := .bad {0,2,7}
private def c907 : Certificate 15 105 := .bad {1,2,8}
private def c908 : Certificate 15 105 := .bad {1,2,8}
private def c909 : Certificate 15 105 := .bad {4,5,9}
private def c910 : Certificate 15 105 := .bad {4,5,9}
private def c911 : Certificate 15 105 := .bad {0,2,11}
private def c912 : Certificate 15 105 := .bad {1,2,12}
private def c913 : Certificate 15 105 := .bad {6,7,14}
private def c914 : Certificate 15 105 := .bad {6,7,14}
private def c915 : Certificate 15 105 := .bad {10,11,13}
private def c916 : Certificate 15 105 := .bad {10,11,13}
private def c917 : Certificate 15 105 := .leaf 12
private def c918 : Certificate 15 105 := .split 13 c915 c916 c917
private def c919 : Certificate 15 105 := .leaf 13
private def c920 : Certificate 15 105 := .bad {10,11,13}
private def c921 : Certificate 15 105 := .bad {10,11,13}
private def c922 : Certificate 15 105 := .split 13 c919 c920 c921
private def c923 : Certificate 15 105 := .bad {10,11,13}
private def c924 : Certificate 15 105 := .leaf 14
private def c925 : Certificate 15 105 := .bad {10,11,13}
private def c926 : Certificate 15 105 := .split 13 c923 c924 c925
private def c927 : Certificate 15 105 := .split 10 c918 c922 c926
private def c928 : Certificate 15 105 := .split 14 c913 c914 c927
private def c929 : Certificate 15 105 := .bad {1,2,12}
private def c930 : Certificate 15 105 := .split 12 c912 c928 c929
private def c931 : Certificate 15 105 := .bad {0,2,11}
private def c932 : Certificate 15 105 := .split 11 c911 c930 c931
private def c933 : Certificate 15 105 := .split 9 c909 c910 c932
private def c934 : Certificate 15 105 := .split 8 c907 c908 c933
private def c935 : Certificate 15 105 := .split 7 c905 c906 c934
private def c936 : Certificate 15 105 := .split 5 c903 c904 c935
private def c937 : Certificate 15 105 := .split 4 c901 c902 c936
private def c938 : Certificate 15 105 := .split 2 c707 c900 c937
private def c939 : Certificate 15 105 := .bad {0,1,6}
private def c940 : Certificate 15 105 := .bad {0,1,6}
private def c941 : Certificate 15 105 := .split 6 c938 c939 c940
private def c942 : Certificate 15 105 := .bad {0,1,6}
private def c943 : Certificate 15 105 := .bad {0,1,6}
private def c944 : Certificate 15 105 := .bad {0,1,10}
private def c945 : Certificate 15 105 := .bad {0,2,4}
private def c946 : Certificate 15 105 := .bad {0,2,4}
private def c947 : Certificate 15 105 := .bad {1,2,5}
private def c948 : Certificate 15 105 := .bad {0,2,7}
private def c949 : Certificate 15 105 := .bad {1,2,8}
private def c950 : Certificate 15 105 := .bad {4,5,9}
private def c951 : Certificate 15 105 := .bad {0,2,11}
private def c952 : Certificate 15 105 := .bad {1,2,12}
private def c953 : Certificate 15 105 := .bad {6,7,14}
private def c954 : Certificate 15 105 := .bad {6,7,14}
private def c955 : Certificate 15 105 := .leaf 80
private def c956 : Certificate 15 105 := .split 14 c953 c954 c955
private def c957 : Certificate 15 105 := .bad {4,5,13}
private def c958 : Certificate 15 105 := .bad {4,5,13}
private def c959 : Certificate 15 105 := .split 13 c956 c957 c958
private def c960 : Certificate 15 105 := .bad {1,2,12}
private def c961 : Certificate 15 105 := .split 12 c952 c959 c960
private def c962 : Certificate 15 105 := .bad {0,2,11}
private def c963 : Certificate 15 105 := .split 11 c951 c961 c962
private def c964 : Certificate 15 105 := .bad {4,5,9}
private def c965 : Certificate 15 105 := .split 9 c950 c963 c964
private def c966 : Certificate 15 105 := .bad {1,2,8}
private def c967 : Certificate 15 105 := .split 8 c949 c965 c966
private def c968 : Certificate 15 105 := .bad {0,2,7}
private def c969 : Certificate 15 105 := .split 7 c948 c967 c968
private def c970 : Certificate 15 105 := .bad {1,2,5}
private def c971 : Certificate 15 105 := .split 5 c947 c969 c970
private def c972 : Certificate 15 105 := .split 4 c945 c946 c971
private def c973 : Certificate 15 105 := .bad {1,2,5}
private def c974 : Certificate 15 105 := .bad {1,2,8}
private def c975 : Certificate 15 105 := .bad {6,7,9}
private def c976 : Certificate 15 105 := .bad {1,2,12}
private def c977 : Certificate 15 105 := .bad {1,2,12}
private def c978 : Certificate 15 105 := .bad {6,7,14}
private def c979 : Certificate 15 105 := .bad {4,5,13}
private def c980 : Certificate 15 105 := .leaf 74
private def c981 : Certificate 15 105 := .bad {4,5,13}
private def c982 : Certificate 15 105 := .split 13 c979 c980 c981
private def c983 : Certificate 15 105 := .bad {0,4,11}
private def c984 : Certificate 15 105 := .bad {0,4,11}
private def c985 : Certificate 15 105 := .split 11 c982 c983 c984
private def c986 : Certificate 15 105 := .bad {0,4,11}
private def c987 : Certificate 15 105 := .bad {0,4,11}
private def c988 : Certificate 15 105 := .bad {4,5,13}
private def c989 : Certificate 15 105 := .bad {4,5,13}
private def c990 : Certificate 15 105 := .leaf 101
private def c991 : Certificate 15 105 := .split 13 c988 c989 c990
private def c992 : Certificate 15 105 := .split 11 c986 c987 c991
private def c993 : Certificate 15 105 := .bad {0,4,11}
private def c994 : Certificate 15 105 := .leaf 41
private def c995 : Certificate 15 105 := .bad {4,5,13}
private def c996 : Certificate 15 105 := .bad {4,5,13}
private def c997 : Certificate 15 105 := .split 13 c994 c995 c996
private def c998 : Certificate 15 105 := .bad {0,4,11}
private def c999 : Certificate 15 105 := .split 11 c993 c997 c998
private def c1000 : Certificate 15 105 := .split 4 c985 c992 c999
private def c1001 : Certificate 15 105 := .bad {6,7,14}
private def c1002 : Certificate 15 105 := .split 14 c978 c1000 c1001
private def c1003 : Certificate 15 105 := .split 12 c976 c977 c1002
private def c1004 : Certificate 15 105 := .bad {6,7,9}
private def c1005 : Certificate 15 105 := .split 9 c975 c1003 c1004
private def c1006 : Certificate 15 105 := .bad {1,2,8}
private def c1007 : Certificate 15 105 := .split 8 c974 c1005 c1006
private def c1008 : Certificate 15 105 := .bad {0,2,7}
private def c1009 : Certificate 15 105 := .bad {0,2,7}
private def c1010 : Certificate 15 105 := .split 7 c1007 c1008 c1009
private def c1011 : Certificate 15 105 := .bad {1,2,5}
private def c1012 : Certificate 15 105 := .split 5 c973 c1010 c1011
private def c1013 : Certificate 15 105 := .bad {0,2,4}
private def c1014 : Certificate 15 105 := .bad {0,2,4}
private def c1015 : Certificate 15 105 := .bad {0,2,7}
private def c1016 : Certificate 15 105 := .bad {0,2,7}
private def c1017 : Certificate 15 105 := .bad {0,2,11}
private def c1018 : Certificate 15 105 := .leaf 47
private def c1019 : Certificate 15 105 := .bad {4,5,9}
private def c1020 : Certificate 15 105 := .bad {4,5,9}
private def c1021 : Certificate 15 105 := .split 9 c1018 c1019 c1020
private def c1022 : Certificate 15 105 := .bad {1,5,8}
private def c1023 : Certificate 15 105 := .bad {1,5,8}
private def c1024 : Certificate 15 105 := .split 8 c1021 c1022 c1023
private def c1025 : Certificate 15 105 := .bad {1,5,8}
private def c1026 : Certificate 15 105 := .bad {4,5,9}
private def c1027 : Certificate 15 105 := .leaf 26
private def c1028 : Certificate 15 105 := .bad {4,5,9}
private def c1029 : Certificate 15 105 := .split 9 c1026 c1027 c1028
private def c1030 : Certificate 15 105 := .bad {1,5,8}
private def c1031 : Certificate 15 105 := .split 8 c1025 c1029 c1030
private def c1032 : Certificate 15 105 := .bad {1,5,8}
private def c1033 : Certificate 15 105 := .bad {1,5,8}
private def c1034 : Certificate 15 105 := .bad {4,5,9}
private def c1035 : Certificate 15 105 := .bad {4,5,9}
private def c1036 : Certificate 15 105 := .leaf 8
private def c1037 : Certificate 15 105 := .split 9 c1034 c1035 c1036
private def c1038 : Certificate 15 105 := .split 8 c1032 c1033 c1037
private def c1039 : Certificate 15 105 := .split 5 c1024 c1031 c1038
private def c1040 : Certificate 15 105 := .bad {6,7,14}
private def c1041 : Certificate 15 105 := .bad {6,7,14}
private def c1042 : Certificate 15 105 := .split 14 c1039 c1040 c1041
private def c1043 : Certificate 15 105 := .bad {10,11,13}
private def c1044 : Certificate 15 105 := .bad {10,11,13}
private def c1045 : Certificate 15 105 := .split 13 c1042 c1043 c1044
private def c1046 : Certificate 15 105 := .bad {1,2,12}
private def c1047 : Certificate 15 105 := .bad {1,2,12}
private def c1048 : Certificate 15 105 := .split 12 c1045 c1046 c1047
private def c1049 : Certificate 15 105 := .bad {0,2,11}
private def c1050 : Certificate 15 105 := .split 11 c1017 c1048 c1049
private def c1051 : Certificate 15 105 := .split 7 c1015 c1016 c1050
private def c1052 : Certificate 15 105 := .split 4 c1013 c1014 c1051
private def c1053 : Certificate 15 105 := .split 2 c972 c1012 c1052
private def c1054 : Certificate 15 105 := .bad {0,1,10}
private def c1055 : Certificate 15 105 := .split 10 c944 c1053 c1054
private def c1056 : Certificate 15 105 := .split 6 c942 c943 c1055
private def c1057 : Certificate 15 105 := .split 1 c670 c941 c1056
private def c1058 : Certificate 15 105 := .bad {0,1,6}
private def c1059 : Certificate 15 105 := .bad {0,1,10}
private def c1060 : Certificate 15 105 := .bad {0,2,4}
private def c1061 : Certificate 15 105 := .bad {0,2,7}
private def c1062 : Certificate 15 105 := .bad {0,2,11}
private def c1063 : Certificate 15 105 := .leaf 56
private def c1064 : Certificate 15 105 := .bad {6,8,14}
private def c1065 : Certificate 15 105 := .bad {6,8,14}
private def c1066 : Certificate 15 105 := .split 14 c1063 c1064 c1065
private def c1067 : Certificate 15 105 := .bad {1,8,12}
private def c1068 : Certificate 15 105 := .bad {1,8,12}
private def c1069 : Certificate 15 105 := .split 12 c1066 c1067 c1068
private def c1070 : Certificate 15 105 := .bad {1,8,12}
private def c1071 : Certificate 15 105 := .bad {6,8,14}
private def c1072 : Certificate 15 105 := .bad {6,8,14}
private def c1073 : Certificate 15 105 := .leaf 83
private def c1074 : Certificate 15 105 := .split 14 c1071 c1072 c1073
private def c1075 : Certificate 15 105 := .bad {1,8,12}
private def c1076 : Certificate 15 105 := .split 12 c1070 c1074 c1075
private def c1077 : Certificate 15 105 := .bad {1,8,12}
private def c1078 : Certificate 15 105 := .bad {1,8,12}
private def c1079 : Certificate 15 105 := .bad {6,8,14}
private def c1080 : Certificate 15 105 := .leaf 32
private def c1081 : Certificate 15 105 := .bad {6,8,14}
private def c1082 : Certificate 15 105 := .split 14 c1079 c1080 c1081
private def c1083 : Certificate 15 105 := .split 12 c1077 c1078 c1082
private def c1084 : Certificate 15 105 := .split 8 c1069 c1076 c1083
private def c1085 : Certificate 15 105 := .bad {4,5,13}
private def c1086 : Certificate 15 105 := .bad {4,5,13}
private def c1087 : Certificate 15 105 := .split 13 c1084 c1085 c1086
private def c1088 : Certificate 15 105 := .bad {0,2,11}
private def c1089 : Certificate 15 105 := .split 11 c1062 c1087 c1088
private def c1090 : Certificate 15 105 := .bad {4,5,9}
private def c1091 : Certificate 15 105 := .bad {4,5,9}
private def c1092 : Certificate 15 105 := .split 9 c1089 c1090 c1091
private def c1093 : Certificate 15 105 := .bad {0,2,7}
private def c1094 : Certificate 15 105 := .split 7 c1061 c1092 c1093
private def c1095 : Certificate 15 105 := .bad {1,2,5}
private def c1096 : Certificate 15 105 := .bad {1,2,5}
private def c1097 : Certificate 15 105 := .split 5 c1094 c1095 c1096
private def c1098 : Certificate 15 105 := .bad {0,2,4}
private def c1099 : Certificate 15 105 := .split 4 c1060 c1097 c1098
private def c1100 : Certificate 15 105 := .bad {0,2,4}
private def c1101 : Certificate 15 105 := .bad {1,2,5}
private def c1102 : Certificate 15 105 := .bad {0,2,7}
private def c1103 : Certificate 15 105 := .bad {1,2,8}
private def c1104 : Certificate 15 105 := .bad {1,2,8}
private def c1105 : Certificate 15 105 := .bad {0,2,11}
private def c1106 : Certificate 15 105 := .bad {0,2,11}
private def c1107 : Certificate 15 105 := .bad {1,2,12}
private def c1108 : Certificate 15 105 := .bad {1,2,12}
private def c1109 : Certificate 15 105 := .bad {4,5,13}
private def c1110 : Certificate 15 105 := .bad {4,5,13}
private def c1111 : Certificate 15 105 := .bad {6,8,14}
private def c1112 : Certificate 15 105 := .leaf 94
private def c1113 : Certificate 15 105 := .bad {6,8,14}
private def c1114 : Certificate 15 105 := .split 14 c1111 c1112 c1113
private def c1115 : Certificate 15 105 := .split 13 c1109 c1110 c1114
private def c1116 : Certificate 15 105 := .split 12 c1107 c1108 c1115
private def c1117 : Certificate 15 105 := .split 11 c1105 c1106 c1116
private def c1118 : Certificate 15 105 := .bad {6,7,9}
private def c1119 : Certificate 15 105 := .bad {6,7,9}
private def c1120 : Certificate 15 105 := .split 9 c1117 c1118 c1119
private def c1121 : Certificate 15 105 := .split 8 c1103 c1104 c1120
private def c1122 : Certificate 15 105 := .bad {0,2,7}
private def c1123 : Certificate 15 105 := .split 7 c1102 c1121 c1122
private def c1124 : Certificate 15 105 := .bad {1,2,5}
private def c1125 : Certificate 15 105 := .split 5 c1101 c1123 c1124
private def c1126 : Certificate 15 105 := .bad {0,2,4}
private def c1127 : Certificate 15 105 := .split 4 c1100 c1125 c1126
private def c1128 : Certificate 15 105 := .bad {1,2,5}
private def c1129 : Certificate 15 105 := .bad {1,2,5}
private def c1130 : Certificate 15 105 := .bad {1,2,8}
private def c1131 : Certificate 15 105 := .bad {1,2,8}
private def c1132 : Certificate 15 105 := .bad {1,2,12}
private def c1133 : Certificate 15 105 := .bad {1,2,12}
private def c1134 : Certificate 15 105 := .bad {10,11,13}
private def c1135 : Certificate 15 105 := .bad {6,8,14}
private def c1136 : Certificate 15 105 := .bad {4,5,9}
private def c1137 : Certificate 15 105 := .leaf 60
private def c1138 : Certificate 15 105 := .bad {4,5,9}
private def c1139 : Certificate 15 105 := .split 9 c1136 c1137 c1138
private def c1140 : Certificate 15 105 := .bad {0,4,7}
private def c1141 : Certificate 15 105 := .bad {0,4,7}
private def c1142 : Certificate 15 105 := .split 7 c1139 c1140 c1141
private def c1143 : Certificate 15 105 := .bad {0,4,7}
private def c1144 : Certificate 15 105 := .leaf 21
private def c1145 : Certificate 15 105 := .bad {4,5,9}
private def c1146 : Certificate 15 105 := .bad {4,5,9}
private def c1147 : Certificate 15 105 := .split 9 c1144 c1145 c1146
private def c1148 : Certificate 15 105 := .bad {0,4,7}
private def c1149 : Certificate 15 105 := .split 7 c1143 c1147 c1148
private def c1150 : Certificate 15 105 := .bad {0,4,7}
private def c1151 : Certificate 15 105 := .bad {0,4,7}
private def c1152 : Certificate 15 105 := .bad {4,5,9}
private def c1153 : Certificate 15 105 := .bad {4,5,9}
private def c1154 : Certificate 15 105 := .leaf 9
private def c1155 : Certificate 15 105 := .split 9 c1152 c1153 c1154
private def c1156 : Certificate 15 105 := .split 7 c1150 c1151 c1155
private def c1157 : Certificate 15 105 := .split 4 c1142 c1149 c1156
private def c1158 : Certificate 15 105 := .bad {6,8,14}
private def c1159 : Certificate 15 105 := .split 14 c1135 c1157 c1158
private def c1160 : Certificate 15 105 := .bad {10,11,13}
private def c1161 : Certificate 15 105 := .split 13 c1134 c1159 c1160
private def c1162 : Certificate 15 105 := .split 12 c1132 c1133 c1161
private def c1163 : Certificate 15 105 := .bad {0,2,11}
private def c1164 : Certificate 15 105 := .bad {0,2,11}
private def c1165 : Certificate 15 105 := .split 11 c1162 c1163 c1164
private def c1166 : Certificate 15 105 := .split 8 c1130 c1131 c1165
private def c1167 : Certificate 15 105 := .split 5 c1128 c1129 c1166
private def c1168 : Certificate 15 105 := .split 2 c1099 c1127 c1167
private def c1169 : Certificate 15 105 := .bad {0,1,10}
private def c1170 : Certificate 15 105 := .split 10 c1059 c1168 c1169
private def c1171 : Certificate 15 105 := .bad {0,1,6}
private def c1172 : Certificate 15 105 := .split 6 c1058 c1170 c1171
private def c1173 : Certificate 15 105 := .bad {0,1,6}
private def c1174 : Certificate 15 105 := .bad {0,1,10}
private def c1175 : Certificate 15 105 := .bad {0,1,10}
private def c1176 : Certificate 15 105 := .bad {0,2,4}
private def c1177 : Certificate 15 105 := .bad {1,2,5}
private def c1178 : Certificate 15 105 := .bad {1,2,5}
private def c1179 : Certificate 15 105 := .bad {0,2,7}
private def c1180 : Certificate 15 105 := .bad {1,2,8}
private def c1181 : Certificate 15 105 := .bad {0,2,11}
private def c1182 : Certificate 15 105 := .bad {1,2,12}
private def c1183 : Certificate 15 105 := .bad {4,5,13}
private def c1184 : Certificate 15 105 := .bad {6,8,14}
private def c1185 : Certificate 15 105 := .bad {6,8,14}
private def c1186 : Certificate 15 105 := .leaf 79
private def c1187 : Certificate 15 105 := .split 14 c1184 c1185 c1186
private def c1188 : Certificate 15 105 := .bad {4,5,13}
private def c1189 : Certificate 15 105 := .split 13 c1183 c1187 c1188
private def c1190 : Certificate 15 105 := .bad {1,2,12}
private def c1191 : Certificate 15 105 := .split 12 c1182 c1189 c1190
private def c1192 : Certificate 15 105 := .bad {0,2,11}
private def c1193 : Certificate 15 105 := .split 11 c1181 c1191 c1192
private def c1194 : Certificate 15 105 := .bad {4,5,9}
private def c1195 : Certificate 15 105 := .bad {4,5,9}
private def c1196 : Certificate 15 105 := .split 9 c1193 c1194 c1195
private def c1197 : Certificate 15 105 := .bad {1,2,8}
private def c1198 : Certificate 15 105 := .split 8 c1180 c1196 c1197
private def c1199 : Certificate 15 105 := .bad {0,2,7}
private def c1200 : Certificate 15 105 := .split 7 c1179 c1198 c1199
private def c1201 : Certificate 15 105 := .split 5 c1177 c1178 c1200
private def c1202 : Certificate 15 105 := .bad {0,2,4}
private def c1203 : Certificate 15 105 := .split 4 c1176 c1201 c1202
private def c1204 : Certificate 15 105 := .bad {0,2,4}
private def c1205 : Certificate 15 105 := .bad {0,2,7}
private def c1206 : Certificate 15 105 := .bad {0,2,11}
private def c1207 : Certificate 15 105 := .bad {0,2,11}
private def c1208 : Certificate 15 105 := .leaf 59
private def c1209 : Certificate 15 105 := .bad {4,5,13}
private def c1210 : Certificate 15 105 := .bad {4,5,13}
private def c1211 : Certificate 15 105 := .split 13 c1208 c1209 c1210
private def c1212 : Certificate 15 105 := .bad {1,5,12}
private def c1213 : Certificate 15 105 := .bad {1,5,12}
private def c1214 : Certificate 15 105 := .split 12 c1211 c1212 c1213
private def c1215 : Certificate 15 105 := .bad {1,5,12}
private def c1216 : Certificate 15 105 := .bad {1,5,12}
private def c1217 : Certificate 15 105 := .bad {4,5,13}
private def c1218 : Certificate 15 105 := .bad {4,5,13}
private def c1219 : Certificate 15 105 := .leaf 98
private def c1220 : Certificate 15 105 := .split 13 c1217 c1218 c1219
private def c1221 : Certificate 15 105 := .split 12 c1215 c1216 c1220
private def c1222 : Certificate 15 105 := .bad {1,5,12}
private def c1223 : Certificate 15 105 := .bad {4,5,13}
private def c1224 : Certificate 15 105 := .leaf 38
private def c1225 : Certificate 15 105 := .bad {4,5,13}
private def c1226 : Certificate 15 105 := .split 13 c1223 c1224 c1225
private def c1227 : Certificate 15 105 := .bad {1,5,12}
private def c1228 : Certificate 15 105 := .split 12 c1222 c1226 c1227
private def c1229 : Certificate 15 105 := .split 5 c1214 c1221 c1228
private def c1230 : Certificate 15 105 := .bad {6,8,14}
private def c1231 : Certificate 15 105 := .bad {6,8,14}
private def c1232 : Certificate 15 105 := .split 14 c1229 c1230 c1231
private def c1233 : Certificate 15 105 := .split 11 c1206 c1207 c1232
private def c1234 : Certificate 15 105 := .bad {6,7,9}
private def c1235 : Certificate 15 105 := .bad {6,7,9}
private def c1236 : Certificate 15 105 := .split 9 c1233 c1234 c1235
private def c1237 : Certificate 15 105 := .bad {1,2,8}
private def c1238 : Certificate 15 105 := .bad {1,2,8}
private def c1239 : Certificate 15 105 := .split 8 c1236 c1237 c1238
private def c1240 : Certificate 15 105 := .bad {0,2,7}
private def c1241 : Certificate 15 105 := .split 7 c1205 c1239 c1240
private def c1242 : Certificate 15 105 := .bad {0,2,4}
private def c1243 : Certificate 15 105 := .split 4 c1204 c1241 c1242
private def c1244 : Certificate 15 105 := .bad {1,2,5}
private def c1245 : Certificate 15 105 := .bad {1,2,5}
private def c1246 : Certificate 15 105 := .bad {1,2,8}
private def c1247 : Certificate 15 105 := .bad {1,2,8}
private def c1248 : Certificate 15 105 := .bad {1,2,12}
private def c1249 : Certificate 15 105 := .bad {10,11,13}
private def c1250 : Certificate 15 105 := .bad {6,8,14}
private def c1251 : Certificate 15 105 := .bad {4,5,9}
private def c1252 : Certificate 15 105 := .leaf 62
private def c1253 : Certificate 15 105 := .bad {4,5,9}
private def c1254 : Certificate 15 105 := .split 9 c1251 c1252 c1253
private def c1255 : Certificate 15 105 := .bad {0,4,7}
private def c1256 : Certificate 15 105 := .bad {0,4,7}
private def c1257 : Certificate 15 105 := .split 7 c1254 c1255 c1256
private def c1258 : Certificate 15 105 := .bad {0,4,7}
private def c1259 : Certificate 15 105 := .leaf 23
private def c1260 : Certificate 15 105 := .bad {4,5,9}
private def c1261 : Certificate 15 105 := .bad {4,5,9}
private def c1262 : Certificate 15 105 := .split 9 c1259 c1260 c1261
private def c1263 : Certificate 15 105 := .bad {0,4,7}
private def c1264 : Certificate 15 105 := .split 7 c1258 c1262 c1263
private def c1265 : Certificate 15 105 := .bad {0,4,7}
private def c1266 : Certificate 15 105 := .bad {0,4,7}
private def c1267 : Certificate 15 105 := .bad {4,5,9}
private def c1268 : Certificate 15 105 := .bad {4,5,9}
private def c1269 : Certificate 15 105 := .leaf 11
private def c1270 : Certificate 15 105 := .split 9 c1267 c1268 c1269
private def c1271 : Certificate 15 105 := .split 7 c1265 c1266 c1270
private def c1272 : Certificate 15 105 := .split 4 c1257 c1264 c1271
private def c1273 : Certificate 15 105 := .bad {6,8,14}
private def c1274 : Certificate 15 105 := .split 14 c1250 c1272 c1273
private def c1275 : Certificate 15 105 := .bad {10,11,13}
private def c1276 : Certificate 15 105 := .split 13 c1249 c1274 c1275
private def c1277 : Certificate 15 105 := .bad {1,2,12}
private def c1278 : Certificate 15 105 := .split 12 c1248 c1276 c1277
private def c1279 : Certificate 15 105 := .bad {0,2,11}
private def c1280 : Certificate 15 105 := .bad {0,2,11}
private def c1281 : Certificate 15 105 := .split 11 c1278 c1279 c1280
private def c1282 : Certificate 15 105 := .split 8 c1246 c1247 c1281
private def c1283 : Certificate 15 105 := .split 5 c1244 c1245 c1282
private def c1284 : Certificate 15 105 := .split 2 c1203 c1243 c1283
private def c1285 : Certificate 15 105 := .split 10 c1174 c1175 c1284
private def c1286 : Certificate 15 105 := .bad {0,1,6}
private def c1287 : Certificate 15 105 := .split 6 c1173 c1285 c1286
private def c1288 : Certificate 15 105 := .bad {0,2,4}
private def c1289 : Certificate 15 105 := .bad {1,2,5}
private def c1290 : Certificate 15 105 := .bad {0,2,7}
private def c1291 : Certificate 15 105 := .bad {1,2,8}
private def c1292 : Certificate 15 105 := .bad {0,2,11}
private def c1293 : Certificate 15 105 := .bad {1,2,12}
private def c1294 : Certificate 15 105 := .bad {4,5,13}
private def c1295 : Certificate 15 105 := .bad {4,5,13}
private def c1296 : Certificate 15 105 := .bad {7,8,14}
private def c1297 : Certificate 15 105 := .bad {7,8,14}
private def c1298 : Certificate 15 105 := .bad {6,7,9}
private def c1299 : Certificate 15 105 := .bad {6,7,9}
private def c1300 : Certificate 15 105 := .leaf 87
private def c1301 : Certificate 15 105 := .split 9 c1298 c1299 c1300
private def c1302 : Certificate 15 105 := .leaf 88
private def c1303 : Certificate 15 105 := .bad {6,7,9}
private def c1304 : Certificate 15 105 := .bad {6,7,9}
private def c1305 : Certificate 15 105 := .split 9 c1302 c1303 c1304
private def c1306 : Certificate 15 105 := .bad {6,7,9}
private def c1307 : Certificate 15 105 := .leaf 89
private def c1308 : Certificate 15 105 := .bad {6,7,9}
private def c1309 : Certificate 15 105 := .split 9 c1306 c1307 c1308
private def c1310 : Certificate 15 105 := .split 6 c1301 c1305 c1309
private def c1311 : Certificate 15 105 := .split 14 c1296 c1297 c1310
private def c1312 : Certificate 15 105 := .split 13 c1294 c1295 c1311
private def c1313 : Certificate 15 105 := .bad {1,2,12}
private def c1314 : Certificate 15 105 := .split 12 c1293 c1312 c1313
private def c1315 : Certificate 15 105 := .bad {0,2,11}
private def c1316 : Certificate 15 105 := .split 11 c1292 c1314 c1315
private def c1317 : Certificate 15 105 := .bad {1,2,8}
private def c1318 : Certificate 15 105 := .split 8 c1291 c1316 c1317
private def c1319 : Certificate 15 105 := .bad {0,2,7}
private def c1320 : Certificate 15 105 := .split 7 c1290 c1318 c1319
private def c1321 : Certificate 15 105 := .bad {1,2,5}
private def c1322 : Certificate 15 105 := .split 5 c1289 c1320 c1321
private def c1323 : Certificate 15 105 := .bad {0,2,4}
private def c1324 : Certificate 15 105 := .split 4 c1288 c1322 c1323
private def c1325 : Certificate 15 105 := .bad {0,2,4}
private def c1326 : Certificate 15 105 := .bad {1,2,5}
private def c1327 : Certificate 15 105 := .bad {0,2,7}
private def c1328 : Certificate 15 105 := .bad {1,2,8}
private def c1329 : Certificate 15 105 := .bad {0,2,11}
private def c1330 : Certificate 15 105 := .bad {0,2,11}
private def c1331 : Certificate 15 105 := .bad {1,2,12}
private def c1332 : Certificate 15 105 := .bad {1,2,12}
private def c1333 : Certificate 15 105 := .bad {4,5,13}
private def c1334 : Certificate 15 105 := .bad {4,5,13}
private def c1335 : Certificate 15 105 := .bad {7,8,14}
private def c1336 : Certificate 15 105 := .bad {7,8,14}
private def c1337 : Certificate 15 105 := .bad {6,7,9}
private def c1338 : Certificate 15 105 := .bad {6,7,9}
private def c1339 : Certificate 15 105 := .leaf 102
private def c1340 : Certificate 15 105 := .split 9 c1337 c1338 c1339
private def c1341 : Certificate 15 105 := .leaf 103
private def c1342 : Certificate 15 105 := .bad {6,7,9}
private def c1343 : Certificate 15 105 := .bad {6,7,9}
private def c1344 : Certificate 15 105 := .split 9 c1341 c1342 c1343
private def c1345 : Certificate 15 105 := .bad {6,7,9}
private def c1346 : Certificate 15 105 := .leaf 104
private def c1347 : Certificate 15 105 := .bad {6,7,9}
private def c1348 : Certificate 15 105 := .split 9 c1345 c1346 c1347
private def c1349 : Certificate 15 105 := .split 6 c1340 c1344 c1348
private def c1350 : Certificate 15 105 := .split 14 c1335 c1336 c1349
private def c1351 : Certificate 15 105 := .split 13 c1333 c1334 c1350
private def c1352 : Certificate 15 105 := .split 12 c1331 c1332 c1351
private def c1353 : Certificate 15 105 := .split 11 c1329 c1330 c1352
private def c1354 : Certificate 15 105 := .bad {1,2,8}
private def c1355 : Certificate 15 105 := .split 8 c1328 c1353 c1354
private def c1356 : Certificate 15 105 := .bad {0,2,7}
private def c1357 : Certificate 15 105 := .split 7 c1327 c1355 c1356
private def c1358 : Certificate 15 105 := .bad {1,2,5}
private def c1359 : Certificate 15 105 := .split 5 c1326 c1357 c1358
private def c1360 : Certificate 15 105 := .bad {0,2,4}
private def c1361 : Certificate 15 105 := .split 4 c1325 c1359 c1360
private def c1362 : Certificate 15 105 := .leaf 51
private def c1363 : Certificate 15 105 := .bad {6,9,14}
private def c1364 : Certificate 15 105 := .bad {6,9,14}
private def c1365 : Certificate 15 105 := .split 14 c1362 c1363 c1364
private def c1366 : Certificate 15 105 := .bad {4,9,13}
private def c1367 : Certificate 15 105 := .bad {4,9,13}
private def c1368 : Certificate 15 105 := .split 13 c1365 c1366 c1367
private def c1369 : Certificate 15 105 := .bad {4,9,13}
private def c1370 : Certificate 15 105 := .bad {6,9,14}
private def c1371 : Certificate 15 105 := .leaf 66
private def c1372 : Certificate 15 105 := .bad {6,9,14}
private def c1373 : Certificate 15 105 := .split 14 c1370 c1371 c1372
private def c1374 : Certificate 15 105 := .bad {4,9,13}
private def c1375 : Certificate 15 105 := .split 13 c1369 c1373 c1374
private def c1376 : Certificate 15 105 := .bad {4,9,13}
private def c1377 : Certificate 15 105 := .bad {4,9,13}
private def c1378 : Certificate 15 105 := .bad {6,9,14}
private def c1379 : Certificate 15 105 := .bad {6,9,14}
private def c1380 : Certificate 15 105 := .leaf 27
private def c1381 : Certificate 15 105 := .split 14 c1378 c1379 c1380
private def c1382 : Certificate 15 105 := .split 13 c1376 c1377 c1381
private def c1383 : Certificate 15 105 := .split 9 c1368 c1375 c1382
private def c1384 : Certificate 15 105 := .bad {6,7,8}
private def c1385 : Certificate 15 105 := .bad {6,7,8}
private def c1386 : Certificate 15 105 := .split 6 c1383 c1384 c1385
private def c1387 : Certificate 15 105 := .bad {1,5,8}
private def c1388 : Certificate 15 105 := .bad {1,5,8}
private def c1389 : Certificate 15 105 := .split 8 c1386 c1387 c1388
private def c1390 : Certificate 15 105 := .bad {1,5,8}
private def c1391 : Certificate 15 105 := .bad {6,7,8}
private def c1392 : Certificate 15 105 := .bad {6,7,8}
private def c1393 : Certificate 15 105 := .bad {4,5,9}
private def c1394 : Certificate 15 105 := .bad {4,5,13}
private def c1395 : Certificate 15 105 := .bad {6,7,14}
private def c1396 : Certificate 15 105 := .leaf 65
private def c1397 : Certificate 15 105 := .bad {6,7,14}
private def c1398 : Certificate 15 105 := .split 14 c1395 c1396 c1397
private def c1399 : Certificate 15 105 := .bad {4,5,13}
private def c1400 : Certificate 15 105 := .split 13 c1394 c1398 c1399
private def c1401 : Certificate 15 105 := .bad {4,5,9}
private def c1402 : Certificate 15 105 := .split 9 c1393 c1400 c1401
private def c1403 : Certificate 15 105 := .split 6 c1391 c1392 c1402
private def c1404 : Certificate 15 105 := .bad {1,5,8}
private def c1405 : Certificate 15 105 := .split 8 c1390 c1403 c1404
private def c1406 : Certificate 15 105 := .bad {1,5,8}
private def c1407 : Certificate 15 105 := .bad {1,5,8}
private def c1408 : Certificate 15 105 := .bad {6,7,8}
private def c1409 : Certificate 15 105 := .bad {4,5,9}
private def c1410 : Certificate 15 105 := .bad {4,5,13}
private def c1411 : Certificate 15 105 := .bad {6,7,14}
private def c1412 : Certificate 15 105 := .leaf 61
private def c1413 : Certificate 15 105 := .bad {6,7,14}
private def c1414 : Certificate 15 105 := .split 14 c1411 c1412 c1413
private def c1415 : Certificate 15 105 := .bad {4,5,13}
private def c1416 : Certificate 15 105 := .split 13 c1410 c1414 c1415
private def c1417 : Certificate 15 105 := .bad {4,5,9}
private def c1418 : Certificate 15 105 := .split 9 c1409 c1416 c1417
private def c1419 : Certificate 15 105 := .bad {6,7,8}
private def c1420 : Certificate 15 105 := .split 6 c1408 c1418 c1419
private def c1421 : Certificate 15 105 := .split 8 c1406 c1407 c1420
private def c1422 : Certificate 15 105 := .split 5 c1389 c1405 c1421
private def c1423 : Certificate 15 105 := .bad {0,4,7}
private def c1424 : Certificate 15 105 := .bad {0,4,7}
private def c1425 : Certificate 15 105 := .split 7 c1422 c1423 c1424
private def c1426 : Certificate 15 105 := .bad {0,4,7}
private def c1427 : Certificate 15 105 := .bad {6,7,8}
private def c1428 : Certificate 15 105 := .leaf 50
private def c1429 : Certificate 15 105 := .bad {6,8,14}
private def c1430 : Certificate 15 105 := .bad {6,8,14}
private def c1431 : Certificate 15 105 := .split 14 c1428 c1429 c1430
private def c1432 : Certificate 15 105 := .bad {4,5,13}
private def c1433 : Certificate 15 105 := .bad {4,5,13}
private def c1434 : Certificate 15 105 := .split 13 c1431 c1432 c1433
private def c1435 : Certificate 15 105 := .bad {4,5,9}
private def c1436 : Certificate 15 105 := .bad {4,5,9}
private def c1437 : Certificate 15 105 := .split 9 c1434 c1435 c1436
private def c1438 : Certificate 15 105 := .bad {6,7,8}
private def c1439 : Certificate 15 105 := .split 6 c1427 c1437 c1438
private def c1440 : Certificate 15 105 := .bad {1,5,8}
private def c1441 : Certificate 15 105 := .bad {1,5,8}
private def c1442 : Certificate 15 105 := .split 8 c1439 c1440 c1441
private def c1443 : Certificate 15 105 := .bad {1,5,8}
private def c1444 : Certificate 15 105 := .bad {4,5,13}
private def c1445 : Certificate 15 105 := .bad {4,5,13}
private def c1446 : Certificate 15 105 := .bad {7,8,14}
private def c1447 : Certificate 15 105 := .bad {7,8,14}
private def c1448 : Certificate 15 105 := .bad {6,7,9}
private def c1449 : Certificate 15 105 := .bad {6,7,9}
private def c1450 : Certificate 15 105 := .leaf 42
private def c1451 : Certificate 15 105 := .split 9 c1448 c1449 c1450
private def c1452 : Certificate 15 105 := .leaf 43
private def c1453 : Certificate 15 105 := .bad {6,7,9}
private def c1454 : Certificate 15 105 := .bad {6,7,9}
private def c1455 : Certificate 15 105 := .split 9 c1452 c1453 c1454
private def c1456 : Certificate 15 105 := .bad {6,7,9}
private def c1457 : Certificate 15 105 := .leaf 44
private def c1458 : Certificate 15 105 := .bad {6,7,9}
private def c1459 : Certificate 15 105 := .split 9 c1456 c1457 c1458
private def c1460 : Certificate 15 105 := .split 6 c1451 c1455 c1459
private def c1461 : Certificate 15 105 := .split 14 c1446 c1447 c1460
private def c1462 : Certificate 15 105 := .split 13 c1444 c1445 c1461
private def c1463 : Certificate 15 105 := .bad {1,5,8}
private def c1464 : Certificate 15 105 := .split 8 c1443 c1462 c1463
private def c1465 : Certificate 15 105 := .bad {1,5,8}
private def c1466 : Certificate 15 105 := .bad {1,5,8}
private def c1467 : Certificate 15 105 := .bad {6,7,8}
private def c1468 : Certificate 15 105 := .bad {4,5,13}
private def c1469 : Certificate 15 105 := .bad {6,8,14}
private def c1470 : Certificate 15 105 := .leaf 22
private def c1471 : Certificate 15 105 := .bad {6,8,14}
private def c1472 : Certificate 15 105 := .split 14 c1469 c1470 c1471
private def c1473 : Certificate 15 105 := .bad {4,5,13}
private def c1474 : Certificate 15 105 := .split 13 c1468 c1472 c1473
private def c1475 : Certificate 15 105 := .bad {4,5,9}
private def c1476 : Certificate 15 105 := .bad {4,5,9}
private def c1477 : Certificate 15 105 := .split 9 c1474 c1475 c1476
private def c1478 : Certificate 15 105 := .bad {6,7,8}
private def c1479 : Certificate 15 105 := .split 6 c1467 c1477 c1478
private def c1480 : Certificate 15 105 := .split 8 c1465 c1466 c1479
private def c1481 : Certificate 15 105 := .split 5 c1442 c1464 c1480
private def c1482 : Certificate 15 105 := .bad {0,4,7}
private def c1483 : Certificate 15 105 := .split 7 c1426 c1481 c1482
private def c1484 : Certificate 15 105 := .bad {0,4,7}
private def c1485 : Certificate 15 105 := .bad {0,4,7}
private def c1486 : Certificate 15 105 := .bad {6,7,8}
private def c1487 : Certificate 15 105 := .bad {6,7,8}
private def c1488 : Certificate 15 105 := .leaf 46
private def c1489 : Certificate 15 105 := .bad {6,7,14}
private def c1490 : Certificate 15 105 := .bad {6,7,14}
private def c1491 : Certificate 15 105 := .split 14 c1488 c1489 c1490
private def c1492 : Certificate 15 105 := .bad {4,5,13}
private def c1493 : Certificate 15 105 := .bad {4,5,13}
private def c1494 : Certificate 15 105 := .split 13 c1491 c1492 c1493
private def c1495 : Certificate 15 105 := .bad {4,5,9}
private def c1496 : Certificate 15 105 := .bad {4,5,9}
private def c1497 : Certificate 15 105 := .split 9 c1494 c1495 c1496
private def c1498 : Certificate 15 105 := .split 6 c1486 c1487 c1497
private def c1499 : Certificate 15 105 := .bad {1,5,8}
private def c1500 : Certificate 15 105 := .bad {1,5,8}
private def c1501 : Certificate 15 105 := .split 8 c1498 c1499 c1500
private def c1502 : Certificate 15 105 := .bad {1,5,8}
private def c1503 : Certificate 15 105 := .bad {6,7,8}
private def c1504 : Certificate 15 105 := .bad {6,7,8}
private def c1505 : Certificate 15 105 := .bad {4,5,9}
private def c1506 : Certificate 15 105 := .leaf 25
private def c1507 : Certificate 15 105 := .bad {6,7,14}
private def c1508 : Certificate 15 105 := .bad {6,7,14}
private def c1509 : Certificate 15 105 := .split 14 c1506 c1507 c1508
private def c1510 : Certificate 15 105 := .bad {4,5,13}
private def c1511 : Certificate 15 105 := .bad {4,5,13}
private def c1512 : Certificate 15 105 := .split 13 c1509 c1510 c1511
private def c1513 : Certificate 15 105 := .bad {4,5,9}
private def c1514 : Certificate 15 105 := .split 9 c1505 c1512 c1513
private def c1515 : Certificate 15 105 := .split 6 c1503 c1504 c1514
private def c1516 : Certificate 15 105 := .bad {1,5,8}
private def c1517 : Certificate 15 105 := .split 8 c1502 c1515 c1516
private def c1518 : Certificate 15 105 := .bad {1,5,8}
private def c1519 : Certificate 15 105 := .bad {1,5,8}
private def c1520 : Certificate 15 105 := .bad {4,5,9}
private def c1521 : Certificate 15 105 := .bad {4,5,9}
private def c1522 : Certificate 15 105 := .bad {6,7,14}
private def c1523 : Certificate 15 105 := .bad {6,7,14}
private def c1524 : Certificate 15 105 := .bad {10,13,14}
private def c1525 : Certificate 15 105 := .bad {10,13,14}
private def c1526 : Certificate 15 105 := .leaf 3
private def c1527 : Certificate 15 105 := .split 13 c1524 c1525 c1526
private def c1528 : Certificate 15 105 := .split 14 c1522 c1523 c1527
private def c1529 : Certificate 15 105 := .bad {6,7,14}
private def c1530 : Certificate 15 105 := .bad {10,13,14}
private def c1531 : Certificate 15 105 := .leaf 10
private def c1532 : Certificate 15 105 := .bad {10,13,14}
private def c1533 : Certificate 15 105 := .split 13 c1530 c1531 c1532
private def c1534 : Certificate 15 105 := .bad {6,7,14}
private def c1535 : Certificate 15 105 := .split 14 c1529 c1533 c1534
private def c1536 : Certificate 15 105 := .leaf 7
private def c1537 : Certificate 15 105 := .bad {10,13,14}
private def c1538 : Certificate 15 105 := .bad {10,13,14}
private def c1539 : Certificate 15 105 := .split 13 c1536 c1537 c1538
private def c1540 : Certificate 15 105 := .bad {6,7,14}
private def c1541 : Certificate 15 105 := .bad {6,7,14}
private def c1542 : Certificate 15 105 := .split 14 c1539 c1540 c1541
private def c1543 : Certificate 15 105 := .split 6 c1528 c1535 c1542
private def c1544 : Certificate 15 105 := .split 9 c1520 c1521 c1543
private def c1545 : Certificate 15 105 := .split 8 c1518 c1519 c1544
private def c1546 : Certificate 15 105 := .split 5 c1501 c1517 c1545
private def c1547 : Certificate 15 105 := .split 7 c1484 c1485 c1546
private def c1548 : Certificate 15 105 := .split 4 c1425 c1483 c1547
private def c1549 : Certificate 15 105 := .bad {1,2,12}
private def c1550 : Certificate 15 105 := .bad {1,2,12}
private def c1551 : Certificate 15 105 := .split 12 c1548 c1549 c1550
private def c1552 : Certificate 15 105 := .bad {0,2,11}
private def c1553 : Certificate 15 105 := .bad {0,2,11}
private def c1554 : Certificate 15 105 := .split 11 c1551 c1552 c1553
private def c1555 : Certificate 15 105 := .split 2 c1324 c1361 c1554
private def c1556 : Certificate 15 105 := .bad {0,1,10}
private def c1557 : Certificate 15 105 := .bad {0,1,10}
private def c1558 : Certificate 15 105 := .split 10 c1555 c1556 c1557
private def c1559 : Certificate 15 105 := .split 1 c1172 c1287 c1558
private def c1560 : Certificate 15 105 := .split 0 c555 c1057 c1559

def SixHole3Certificate : Certificate 15 105 := c1560

private def p1560 : Fin 15 → Option (Fin 3) := fun _ => none
private def p555 : Fin 15 → Option (Fin 3) := Function.update p1560 0 (some 0)
private def p324 : Fin 15 → Option (Fin 3) := Function.update p555 1 (some 0)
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

private def p439 : Fin 15 → Option (Fin 3) := Function.update p555 1 (some 1)
private def p325 : Fin 15 → Option (Fin 3) := Function.update p439 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked325 : checkCertificateUsing sixRows domain allow p325 c325 = true := by
  decide +kernel

private def p326 : Fin 15 → Option (Fin 3) := Function.update p439 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked326 : checkCertificateUsing sixRows domain allow p326 c326 = true := by
  decide +kernel

private def p438 : Fin 15 → Option (Fin 3) := Function.update p439 6 (some 2)
private def p327 : Fin 15 → Option (Fin 3) := Function.update p438 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked327 : checkCertificateUsing sixRows domain allow p327 c327 = true := by
  decide +kernel

private def p328 : Fin 15 → Option (Fin 3) := Function.update p438 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked328 : checkCertificateUsing sixRows domain allow p328 c328 = true := by
  decide +kernel

private def p437 : Fin 15 → Option (Fin 3) := Function.update p438 10 (some 2)
private def p368 : Fin 15 → Option (Fin 3) := Function.update p437 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked368 : checkCertificateUsing sixRows domain allow p368 c368 = true := by
  decide +kernel

private def p408 : Fin 15 → Option (Fin 3) := Function.update p437 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked408 : checkCertificateUsing sixRows domain allow p408 c408 = true := by
  decide +kernel

private def p436 : Fin 15 → Option (Fin 3) := Function.update p437 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked436 : checkCertificateUsing sixRows domain allow p436 c436 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked437 : checkCertificateUsing sixRows domain allow p437 c437 = true := by
  change (checkCertificateUsing sixRows domain allow p368 c368 && checkCertificateUsing sixRows domain allow p408 c408 && checkCertificateUsing sixRows domain allow p436 c436) = true
  simp only [checked368, checked408, checked436] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked438 : checkCertificateUsing sixRows domain allow p438 c438 = true := by
  change (checkCertificateUsing sixRows domain allow p327 c327 && checkCertificateUsing sixRows domain allow p328 c328 && checkCertificateUsing sixRows domain allow p437 c437) = true
  simp only [checked327, checked328, checked437] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked439 : checkCertificateUsing sixRows domain allow p439 c439 = true := by
  change (checkCertificateUsing sixRows domain allow p325 c325 && checkCertificateUsing sixRows domain allow p326 c326 && checkCertificateUsing sixRows domain allow p438 c438) = true
  simp only [checked325, checked326, checked438] <;> rfl

private def p554 : Fin 15 → Option (Fin 3) := Function.update p555 1 (some 2)
private def p440 : Fin 15 → Option (Fin 3) := Function.update p554 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked440 : checkCertificateUsing sixRows domain allow p440 c440 = true := by
  decide +kernel

private def p441 : Fin 15 → Option (Fin 3) := Function.update p554 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked441 : checkCertificateUsing sixRows domain allow p441 c441 = true := by
  decide +kernel

private def p553 : Fin 15 → Option (Fin 3) := Function.update p554 6 (some 2)
private def p442 : Fin 15 → Option (Fin 3) := Function.update p553 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked442 : checkCertificateUsing sixRows domain allow p442 c442 = true := by
  decide +kernel

private def p443 : Fin 15 → Option (Fin 3) := Function.update p553 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked443 : checkCertificateUsing sixRows domain allow p443 c443 = true := by
  decide +kernel

private def p552 : Fin 15 → Option (Fin 3) := Function.update p553 10 (some 2)
private def p483 : Fin 15 → Option (Fin 3) := Function.update p552 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked483 : checkCertificateUsing sixRows domain allow p483 c483 = true := by
  decide +kernel

private def p511 : Fin 15 → Option (Fin 3) := Function.update p552 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked511 : checkCertificateUsing sixRows domain allow p511 c511 = true := by
  decide +kernel

private def p551 : Fin 15 → Option (Fin 3) := Function.update p552 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked551 : checkCertificateUsing sixRows domain allow p551 c551 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked552 : checkCertificateUsing sixRows domain allow p552 c552 = true := by
  change (checkCertificateUsing sixRows domain allow p483 c483 && checkCertificateUsing sixRows domain allow p511 c511 && checkCertificateUsing sixRows domain allow p551 c551) = true
  simp only [checked483, checked511, checked551] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked553 : checkCertificateUsing sixRows domain allow p553 c553 = true := by
  change (checkCertificateUsing sixRows domain allow p442 c442 && checkCertificateUsing sixRows domain allow p443 c443 && checkCertificateUsing sixRows domain allow p552 c552) = true
  simp only [checked442, checked443, checked552] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked554 : checkCertificateUsing sixRows domain allow p554 c554 = true := by
  change (checkCertificateUsing sixRows domain allow p440 c440 && checkCertificateUsing sixRows domain allow p441 c441 && checkCertificateUsing sixRows domain allow p553 c553) = true
  simp only [checked440, checked441, checked553] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked555 : checkCertificateUsing sixRows domain allow p555 c555 = true := by
  change (checkCertificateUsing sixRows domain allow p324 c324 && checkCertificateUsing sixRows domain allow p439 c439 && checkCertificateUsing sixRows domain allow p554 c554) = true
  simp only [checked324, checked439, checked554] <;> rfl

private def p1057 : Fin 15 → Option (Fin 3) := Function.update p1560 0 (some 1)
private def p670 : Fin 15 → Option (Fin 3) := Function.update p1057 1 (some 0)
private def p556 : Fin 15 → Option (Fin 3) := Function.update p670 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked556 : checkCertificateUsing sixRows domain allow p556 c556 = true := by
  decide +kernel

private def p668 : Fin 15 → Option (Fin 3) := Function.update p670 6 (some 1)
private def p557 : Fin 15 → Option (Fin 3) := Function.update p668 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked557 : checkCertificateUsing sixRows domain allow p557 c557 = true := by
  decide +kernel

private def p666 : Fin 15 → Option (Fin 3) := Function.update p668 10 (some 1)
private def p597 : Fin 15 → Option (Fin 3) := Function.update p666 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked597 : checkCertificateUsing sixRows domain allow p597 c597 = true := by
  decide +kernel

private def p637 : Fin 15 → Option (Fin 3) := Function.update p666 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked637 : checkCertificateUsing sixRows domain allow p637 c637 = true := by
  decide +kernel

private def p665 : Fin 15 → Option (Fin 3) := Function.update p666 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked665 : checkCertificateUsing sixRows domain allow p665 c665 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked666 : checkCertificateUsing sixRows domain allow p666 c666 = true := by
  change (checkCertificateUsing sixRows domain allow p597 c597 && checkCertificateUsing sixRows domain allow p637 c637 && checkCertificateUsing sixRows domain allow p665 c665) = true
  simp only [checked597, checked637, checked665] <;> rfl

private def p667 : Fin 15 → Option (Fin 3) := Function.update p668 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked667 : checkCertificateUsing sixRows domain allow p667 c667 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked668 : checkCertificateUsing sixRows domain allow p668 c668 = true := by
  change (checkCertificateUsing sixRows domain allow p557 c557 && checkCertificateUsing sixRows domain allow p666 c666 && checkCertificateUsing sixRows domain allow p667 c667) = true
  simp only [checked557, checked666, checked667] <;> rfl

private def p669 : Fin 15 → Option (Fin 3) := Function.update p670 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked669 : checkCertificateUsing sixRows domain allow p669 c669 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked670 : checkCertificateUsing sixRows domain allow p670 c670 = true := by
  change (checkCertificateUsing sixRows domain allow p556 c556 && checkCertificateUsing sixRows domain allow p668 c668 && checkCertificateUsing sixRows domain allow p669 c669) = true
  simp only [checked556, checked668, checked669] <;> rfl

private def p941 : Fin 15 → Option (Fin 3) := Function.update p1057 1 (some 1)
private def p938 : Fin 15 → Option (Fin 3) := Function.update p941 6 (some 0)
private def p707 : Fin 15 → Option (Fin 3) := Function.update p938 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked707 : checkCertificateUsing sixRows domain allow p707 c707 = true := by
  decide +kernel

private def p900 : Fin 15 → Option (Fin 3) := Function.update p938 2 (some 1)
private def p897 : Fin 15 → Option (Fin 3) := Function.update p900 7 (some 0)
private def p894 : Fin 15 → Option (Fin 3) := Function.update p897 8 (some 0)
private def p771 : Fin 15 → Option (Fin 3) := Function.update p894 4 (some 0)
private def p768 : Fin 15 → Option (Fin 3) := Function.update p771 11 (some 0)
private def p735 : Fin 15 → Option (Fin 3) := Function.update p768 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked735 : checkCertificateUsing sixRows domain allow p735 c735 = true := by
  decide +kernel

private def p751 : Fin 15 → Option (Fin 3) := Function.update p768 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked751 : checkCertificateUsing sixRows domain allow p751 c751 = true := by
  decide +kernel

private def p767 : Fin 15 → Option (Fin 3) := Function.update p768 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked767 : checkCertificateUsing sixRows domain allow p767 c767 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked768 : checkCertificateUsing sixRows domain allow p768 c768 = true := by
  change (checkCertificateUsing sixRows domain allow p735 c735 && checkCertificateUsing sixRows domain allow p751 c751 && checkCertificateUsing sixRows domain allow p767 c767) = true
  simp only [checked735, checked751, checked767] <;> rfl

private def p769 : Fin 15 → Option (Fin 3) := Function.update p771 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked769 : checkCertificateUsing sixRows domain allow p769 c769 = true := by
  decide +kernel

private def p770 : Fin 15 → Option (Fin 3) := Function.update p771 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked770 : checkCertificateUsing sixRows domain allow p770 c770 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked771 : checkCertificateUsing sixRows domain allow p771 c771 = true := by
  change (checkCertificateUsing sixRows domain allow p768 c768 && checkCertificateUsing sixRows domain allow p769 c769 && checkCertificateUsing sixRows domain allow p770 c770) = true
  simp only [checked768, checked769, checked770] <;> rfl

private def p835 : Fin 15 → Option (Fin 3) := Function.update p894 4 (some 1)
private def p772 : Fin 15 → Option (Fin 3) := Function.update p835 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked772 : checkCertificateUsing sixRows domain allow p772 c772 = true := by
  decide +kernel

private def p773 : Fin 15 → Option (Fin 3) := Function.update p835 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked773 : checkCertificateUsing sixRows domain allow p773 c773 = true := by
  decide +kernel

private def p834 : Fin 15 → Option (Fin 3) := Function.update p835 11 (some 2)
private def p789 : Fin 15 → Option (Fin 3) := Function.update p834 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked789 : checkCertificateUsing sixRows domain allow p789 c789 = true := by
  decide +kernel

private def p817 : Fin 15 → Option (Fin 3) := Function.update p834 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked817 : checkCertificateUsing sixRows domain allow p817 c817 = true := by
  decide +kernel

private def p833 : Fin 15 → Option (Fin 3) := Function.update p834 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked833 : checkCertificateUsing sixRows domain allow p833 c833 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked834 : checkCertificateUsing sixRows domain allow p834 c834 = true := by
  change (checkCertificateUsing sixRows domain allow p789 c789 && checkCertificateUsing sixRows domain allow p817 c817 && checkCertificateUsing sixRows domain allow p833 c833) = true
  simp only [checked789, checked817, checked833] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked835 : checkCertificateUsing sixRows domain allow p835 c835 = true := by
  change (checkCertificateUsing sixRows domain allow p772 c772 && checkCertificateUsing sixRows domain allow p773 c773 && checkCertificateUsing sixRows domain allow p834 c834) = true
  simp only [checked772, checked773, checked834] <;> rfl

private def p893 : Fin 15 → Option (Fin 3) := Function.update p894 4 (some 2)
private def p836 : Fin 15 → Option (Fin 3) := Function.update p893 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked836 : checkCertificateUsing sixRows domain allow p836 c836 = true := by
  decide +kernel

private def p891 : Fin 15 → Option (Fin 3) := Function.update p893 11 (some 1)
private def p852 : Fin 15 → Option (Fin 3) := Function.update p891 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked852 : checkCertificateUsing sixRows domain allow p852 c852 = true := by
  decide +kernel

private def p868 : Fin 15 → Option (Fin 3) := Function.update p891 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked868 : checkCertificateUsing sixRows domain allow p868 c868 = true := by
  decide +kernel

private def p890 : Fin 15 → Option (Fin 3) := Function.update p891 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked890 : checkCertificateUsing sixRows domain allow p890 c890 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked891 : checkCertificateUsing sixRows domain allow p891 c891 = true := by
  change (checkCertificateUsing sixRows domain allow p852 c852 && checkCertificateUsing sixRows domain allow p868 c868 && checkCertificateUsing sixRows domain allow p890 c890) = true
  simp only [checked852, checked868, checked890] <;> rfl

private def p892 : Fin 15 → Option (Fin 3) := Function.update p893 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked892 : checkCertificateUsing sixRows domain allow p892 c892 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked893 : checkCertificateUsing sixRows domain allow p893 c893 = true := by
  change (checkCertificateUsing sixRows domain allow p836 c836 && checkCertificateUsing sixRows domain allow p891 c891 && checkCertificateUsing sixRows domain allow p892 c892) = true
  simp only [checked836, checked891, checked892] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked894 : checkCertificateUsing sixRows domain allow p894 c894 = true := by
  change (checkCertificateUsing sixRows domain allow p771 c771 && checkCertificateUsing sixRows domain allow p835 c835 && checkCertificateUsing sixRows domain allow p893 c893) = true
  simp only [checked771, checked835, checked893] <;> rfl

private def p895 : Fin 15 → Option (Fin 3) := Function.update p897 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked895 : checkCertificateUsing sixRows domain allow p895 c895 = true := by
  decide +kernel

private def p896 : Fin 15 → Option (Fin 3) := Function.update p897 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked896 : checkCertificateUsing sixRows domain allow p896 c896 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked897 : checkCertificateUsing sixRows domain allow p897 c897 = true := by
  change (checkCertificateUsing sixRows domain allow p894 c894 && checkCertificateUsing sixRows domain allow p895 c895 && checkCertificateUsing sixRows domain allow p896 c896) = true
  simp only [checked894, checked895, checked896] <;> rfl

private def p898 : Fin 15 → Option (Fin 3) := Function.update p900 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked898 : checkCertificateUsing sixRows domain allow p898 c898 = true := by
  decide +kernel

private def p899 : Fin 15 → Option (Fin 3) := Function.update p900 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked899 : checkCertificateUsing sixRows domain allow p899 c899 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked900 : checkCertificateUsing sixRows domain allow p900 c900 = true := by
  change (checkCertificateUsing sixRows domain allow p897 c897 && checkCertificateUsing sixRows domain allow p898 c898 && checkCertificateUsing sixRows domain allow p899 c899) = true
  simp only [checked897, checked898, checked899] <;> rfl

private def p937 : Fin 15 → Option (Fin 3) := Function.update p938 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked937 : checkCertificateUsing sixRows domain allow p937 c937 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked938 : checkCertificateUsing sixRows domain allow p938 c938 = true := by
  change (checkCertificateUsing sixRows domain allow p707 c707 && checkCertificateUsing sixRows domain allow p900 c900 && checkCertificateUsing sixRows domain allow p937 c937) = true
  simp only [checked707, checked900, checked937] <;> rfl

private def p939 : Fin 15 → Option (Fin 3) := Function.update p941 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked939 : checkCertificateUsing sixRows domain allow p939 c939 = true := by
  decide +kernel

private def p940 : Fin 15 → Option (Fin 3) := Function.update p941 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked940 : checkCertificateUsing sixRows domain allow p940 c940 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked941 : checkCertificateUsing sixRows domain allow p941 c941 = true := by
  change (checkCertificateUsing sixRows domain allow p938 c938 && checkCertificateUsing sixRows domain allow p939 c939 && checkCertificateUsing sixRows domain allow p940 c940) = true
  simp only [checked938, checked939, checked940] <;> rfl

private def p1056 : Fin 15 → Option (Fin 3) := Function.update p1057 1 (some 2)
private def p942 : Fin 15 → Option (Fin 3) := Function.update p1056 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked942 : checkCertificateUsing sixRows domain allow p942 c942 = true := by
  decide +kernel

private def p943 : Fin 15 → Option (Fin 3) := Function.update p1056 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked943 : checkCertificateUsing sixRows domain allow p943 c943 = true := by
  decide +kernel

private def p1055 : Fin 15 → Option (Fin 3) := Function.update p1056 6 (some 2)
private def p944 : Fin 15 → Option (Fin 3) := Function.update p1055 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked944 : checkCertificateUsing sixRows domain allow p944 c944 = true := by
  decide +kernel

private def p1053 : Fin 15 → Option (Fin 3) := Function.update p1055 10 (some 1)
private def p972 : Fin 15 → Option (Fin 3) := Function.update p1053 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked972 : checkCertificateUsing sixRows domain allow p972 c972 = true := by
  decide +kernel

private def p1012 : Fin 15 → Option (Fin 3) := Function.update p1053 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1012 : checkCertificateUsing sixRows domain allow p1012 c1012 = true := by
  decide +kernel

private def p1052 : Fin 15 → Option (Fin 3) := Function.update p1053 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1052 : checkCertificateUsing sixRows domain allow p1052 c1052 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1053 : checkCertificateUsing sixRows domain allow p1053 c1053 = true := by
  change (checkCertificateUsing sixRows domain allow p972 c972 && checkCertificateUsing sixRows domain allow p1012 c1012 && checkCertificateUsing sixRows domain allow p1052 c1052) = true
  simp only [checked972, checked1012, checked1052] <;> rfl

private def p1054 : Fin 15 → Option (Fin 3) := Function.update p1055 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1054 : checkCertificateUsing sixRows domain allow p1054 c1054 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1055 : checkCertificateUsing sixRows domain allow p1055 c1055 = true := by
  change (checkCertificateUsing sixRows domain allow p944 c944 && checkCertificateUsing sixRows domain allow p1053 c1053 && checkCertificateUsing sixRows domain allow p1054 c1054) = true
  simp only [checked944, checked1053, checked1054] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1056 : checkCertificateUsing sixRows domain allow p1056 c1056 = true := by
  change (checkCertificateUsing sixRows domain allow p942 c942 && checkCertificateUsing sixRows domain allow p943 c943 && checkCertificateUsing sixRows domain allow p1055 c1055) = true
  simp only [checked942, checked943, checked1055] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1057 : checkCertificateUsing sixRows domain allow p1057 c1057 = true := by
  change (checkCertificateUsing sixRows domain allow p670 c670 && checkCertificateUsing sixRows domain allow p941 c941 && checkCertificateUsing sixRows domain allow p1056 c1056) = true
  simp only [checked670, checked941, checked1056] <;> rfl

private def p1559 : Fin 15 → Option (Fin 3) := Function.update p1560 0 (some 2)
private def p1172 : Fin 15 → Option (Fin 3) := Function.update p1559 1 (some 0)
private def p1058 : Fin 15 → Option (Fin 3) := Function.update p1172 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1058 : checkCertificateUsing sixRows domain allow p1058 c1058 = true := by
  decide +kernel

private def p1170 : Fin 15 → Option (Fin 3) := Function.update p1172 6 (some 1)
private def p1059 : Fin 15 → Option (Fin 3) := Function.update p1170 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1059 : checkCertificateUsing sixRows domain allow p1059 c1059 = true := by
  decide +kernel

private def p1168 : Fin 15 → Option (Fin 3) := Function.update p1170 10 (some 1)
private def p1099 : Fin 15 → Option (Fin 3) := Function.update p1168 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1099 : checkCertificateUsing sixRows domain allow p1099 c1099 = true := by
  decide +kernel

private def p1127 : Fin 15 → Option (Fin 3) := Function.update p1168 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1127 : checkCertificateUsing sixRows domain allow p1127 c1127 = true := by
  decide +kernel

private def p1167 : Fin 15 → Option (Fin 3) := Function.update p1168 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1167 : checkCertificateUsing sixRows domain allow p1167 c1167 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1168 : checkCertificateUsing sixRows domain allow p1168 c1168 = true := by
  change (checkCertificateUsing sixRows domain allow p1099 c1099 && checkCertificateUsing sixRows domain allow p1127 c1127 && checkCertificateUsing sixRows domain allow p1167 c1167) = true
  simp only [checked1099, checked1127, checked1167] <;> rfl

private def p1169 : Fin 15 → Option (Fin 3) := Function.update p1170 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1169 : checkCertificateUsing sixRows domain allow p1169 c1169 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1170 : checkCertificateUsing sixRows domain allow p1170 c1170 = true := by
  change (checkCertificateUsing sixRows domain allow p1059 c1059 && checkCertificateUsing sixRows domain allow p1168 c1168 && checkCertificateUsing sixRows domain allow p1169 c1169) = true
  simp only [checked1059, checked1168, checked1169] <;> rfl

private def p1171 : Fin 15 → Option (Fin 3) := Function.update p1172 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1171 : checkCertificateUsing sixRows domain allow p1171 c1171 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1172 : checkCertificateUsing sixRows domain allow p1172 c1172 = true := by
  change (checkCertificateUsing sixRows domain allow p1058 c1058 && checkCertificateUsing sixRows domain allow p1170 c1170 && checkCertificateUsing sixRows domain allow p1171 c1171) = true
  simp only [checked1058, checked1170, checked1171] <;> rfl

private def p1287 : Fin 15 → Option (Fin 3) := Function.update p1559 1 (some 1)
private def p1173 : Fin 15 → Option (Fin 3) := Function.update p1287 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1173 : checkCertificateUsing sixRows domain allow p1173 c1173 = true := by
  decide +kernel

private def p1285 : Fin 15 → Option (Fin 3) := Function.update p1287 6 (some 1)
private def p1174 : Fin 15 → Option (Fin 3) := Function.update p1285 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1174 : checkCertificateUsing sixRows domain allow p1174 c1174 = true := by
  decide +kernel

private def p1175 : Fin 15 → Option (Fin 3) := Function.update p1285 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1175 : checkCertificateUsing sixRows domain allow p1175 c1175 = true := by
  decide +kernel

private def p1284 : Fin 15 → Option (Fin 3) := Function.update p1285 10 (some 2)
private def p1203 : Fin 15 → Option (Fin 3) := Function.update p1284 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1203 : checkCertificateUsing sixRows domain allow p1203 c1203 = true := by
  decide +kernel

private def p1243 : Fin 15 → Option (Fin 3) := Function.update p1284 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1243 : checkCertificateUsing sixRows domain allow p1243 c1243 = true := by
  decide +kernel

private def p1283 : Fin 15 → Option (Fin 3) := Function.update p1284 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1283 : checkCertificateUsing sixRows domain allow p1283 c1283 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1284 : checkCertificateUsing sixRows domain allow p1284 c1284 = true := by
  change (checkCertificateUsing sixRows domain allow p1203 c1203 && checkCertificateUsing sixRows domain allow p1243 c1243 && checkCertificateUsing sixRows domain allow p1283 c1283) = true
  simp only [checked1203, checked1243, checked1283] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1285 : checkCertificateUsing sixRows domain allow p1285 c1285 = true := by
  change (checkCertificateUsing sixRows domain allow p1174 c1174 && checkCertificateUsing sixRows domain allow p1175 c1175 && checkCertificateUsing sixRows domain allow p1284 c1284) = true
  simp only [checked1174, checked1175, checked1284] <;> rfl

private def p1286 : Fin 15 → Option (Fin 3) := Function.update p1287 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1286 : checkCertificateUsing sixRows domain allow p1286 c1286 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1287 : checkCertificateUsing sixRows domain allow p1287 c1287 = true := by
  change (checkCertificateUsing sixRows domain allow p1173 c1173 && checkCertificateUsing sixRows domain allow p1285 c1285 && checkCertificateUsing sixRows domain allow p1286 c1286) = true
  simp only [checked1173, checked1285, checked1286] <;> rfl

private def p1558 : Fin 15 → Option (Fin 3) := Function.update p1559 1 (some 2)
private def p1555 : Fin 15 → Option (Fin 3) := Function.update p1558 10 (some 0)
private def p1324 : Fin 15 → Option (Fin 3) := Function.update p1555 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1324 : checkCertificateUsing sixRows domain allow p1324 c1324 = true := by
  decide +kernel

private def p1361 : Fin 15 → Option (Fin 3) := Function.update p1555 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1361 : checkCertificateUsing sixRows domain allow p1361 c1361 = true := by
  decide +kernel

private def p1554 : Fin 15 → Option (Fin 3) := Function.update p1555 2 (some 2)
private def p1551 : Fin 15 → Option (Fin 3) := Function.update p1554 11 (some 0)
private def p1548 : Fin 15 → Option (Fin 3) := Function.update p1551 12 (some 0)
private def p1425 : Fin 15 → Option (Fin 3) := Function.update p1548 4 (some 0)
private def p1422 : Fin 15 → Option (Fin 3) := Function.update p1425 7 (some 0)
private def p1389 : Fin 15 → Option (Fin 3) := Function.update p1422 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1389 : checkCertificateUsing sixRows domain allow p1389 c1389 = true := by
  decide +kernel

private def p1405 : Fin 15 → Option (Fin 3) := Function.update p1422 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1405 : checkCertificateUsing sixRows domain allow p1405 c1405 = true := by
  decide +kernel

private def p1421 : Fin 15 → Option (Fin 3) := Function.update p1422 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1421 : checkCertificateUsing sixRows domain allow p1421 c1421 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1422 : checkCertificateUsing sixRows domain allow p1422 c1422 = true := by
  change (checkCertificateUsing sixRows domain allow p1389 c1389 && checkCertificateUsing sixRows domain allow p1405 c1405 && checkCertificateUsing sixRows domain allow p1421 c1421) = true
  simp only [checked1389, checked1405, checked1421] <;> rfl

private def p1423 : Fin 15 → Option (Fin 3) := Function.update p1425 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1423 : checkCertificateUsing sixRows domain allow p1423 c1423 = true := by
  decide +kernel

private def p1424 : Fin 15 → Option (Fin 3) := Function.update p1425 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1424 : checkCertificateUsing sixRows domain allow p1424 c1424 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1425 : checkCertificateUsing sixRows domain allow p1425 c1425 = true := by
  change (checkCertificateUsing sixRows domain allow p1422 c1422 && checkCertificateUsing sixRows domain allow p1423 c1423 && checkCertificateUsing sixRows domain allow p1424 c1424) = true
  simp only [checked1422, checked1423, checked1424] <;> rfl

private def p1483 : Fin 15 → Option (Fin 3) := Function.update p1548 4 (some 1)
private def p1426 : Fin 15 → Option (Fin 3) := Function.update p1483 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1426 : checkCertificateUsing sixRows domain allow p1426 c1426 = true := by
  decide +kernel

private def p1481 : Fin 15 → Option (Fin 3) := Function.update p1483 7 (some 1)
private def p1442 : Fin 15 → Option (Fin 3) := Function.update p1481 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1442 : checkCertificateUsing sixRows domain allow p1442 c1442 = true := by
  decide +kernel

private def p1464 : Fin 15 → Option (Fin 3) := Function.update p1481 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1464 : checkCertificateUsing sixRows domain allow p1464 c1464 = true := by
  decide +kernel

private def p1480 : Fin 15 → Option (Fin 3) := Function.update p1481 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1480 : checkCertificateUsing sixRows domain allow p1480 c1480 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1481 : checkCertificateUsing sixRows domain allow p1481 c1481 = true := by
  change (checkCertificateUsing sixRows domain allow p1442 c1442 && checkCertificateUsing sixRows domain allow p1464 c1464 && checkCertificateUsing sixRows domain allow p1480 c1480) = true
  simp only [checked1442, checked1464, checked1480] <;> rfl

private def p1482 : Fin 15 → Option (Fin 3) := Function.update p1483 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1482 : checkCertificateUsing sixRows domain allow p1482 c1482 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1483 : checkCertificateUsing sixRows domain allow p1483 c1483 = true := by
  change (checkCertificateUsing sixRows domain allow p1426 c1426 && checkCertificateUsing sixRows domain allow p1481 c1481 && checkCertificateUsing sixRows domain allow p1482 c1482) = true
  simp only [checked1426, checked1481, checked1482] <;> rfl

private def p1547 : Fin 15 → Option (Fin 3) := Function.update p1548 4 (some 2)
private def p1484 : Fin 15 → Option (Fin 3) := Function.update p1547 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1484 : checkCertificateUsing sixRows domain allow p1484 c1484 = true := by
  decide +kernel

private def p1485 : Fin 15 → Option (Fin 3) := Function.update p1547 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1485 : checkCertificateUsing sixRows domain allow p1485 c1485 = true := by
  decide +kernel

private def p1546 : Fin 15 → Option (Fin 3) := Function.update p1547 7 (some 2)
private def p1501 : Fin 15 → Option (Fin 3) := Function.update p1546 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1501 : checkCertificateUsing sixRows domain allow p1501 c1501 = true := by
  decide +kernel

private def p1517 : Fin 15 → Option (Fin 3) := Function.update p1546 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1517 : checkCertificateUsing sixRows domain allow p1517 c1517 = true := by
  decide +kernel

private def p1545 : Fin 15 → Option (Fin 3) := Function.update p1546 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1545 : checkCertificateUsing sixRows domain allow p1545 c1545 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1546 : checkCertificateUsing sixRows domain allow p1546 c1546 = true := by
  change (checkCertificateUsing sixRows domain allow p1501 c1501 && checkCertificateUsing sixRows domain allow p1517 c1517 && checkCertificateUsing sixRows domain allow p1545 c1545) = true
  simp only [checked1501, checked1517, checked1545] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1547 : checkCertificateUsing sixRows domain allow p1547 c1547 = true := by
  change (checkCertificateUsing sixRows domain allow p1484 c1484 && checkCertificateUsing sixRows domain allow p1485 c1485 && checkCertificateUsing sixRows domain allow p1546 c1546) = true
  simp only [checked1484, checked1485, checked1546] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1548 : checkCertificateUsing sixRows domain allow p1548 c1548 = true := by
  change (checkCertificateUsing sixRows domain allow p1425 c1425 && checkCertificateUsing sixRows domain allow p1483 c1483 && checkCertificateUsing sixRows domain allow p1547 c1547) = true
  simp only [checked1425, checked1483, checked1547] <;> rfl

private def p1549 : Fin 15 → Option (Fin 3) := Function.update p1551 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1549 : checkCertificateUsing sixRows domain allow p1549 c1549 = true := by
  decide +kernel

private def p1550 : Fin 15 → Option (Fin 3) := Function.update p1551 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1550 : checkCertificateUsing sixRows domain allow p1550 c1550 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1551 : checkCertificateUsing sixRows domain allow p1551 c1551 = true := by
  change (checkCertificateUsing sixRows domain allow p1548 c1548 && checkCertificateUsing sixRows domain allow p1549 c1549 && checkCertificateUsing sixRows domain allow p1550 c1550) = true
  simp only [checked1548, checked1549, checked1550] <;> rfl

private def p1552 : Fin 15 → Option (Fin 3) := Function.update p1554 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1552 : checkCertificateUsing sixRows domain allow p1552 c1552 = true := by
  decide +kernel

private def p1553 : Fin 15 → Option (Fin 3) := Function.update p1554 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1553 : checkCertificateUsing sixRows domain allow p1553 c1553 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1554 : checkCertificateUsing sixRows domain allow p1554 c1554 = true := by
  change (checkCertificateUsing sixRows domain allow p1551 c1551 && checkCertificateUsing sixRows domain allow p1552 c1552 && checkCertificateUsing sixRows domain allow p1553 c1553) = true
  simp only [checked1551, checked1552, checked1553] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1555 : checkCertificateUsing sixRows domain allow p1555 c1555 = true := by
  change (checkCertificateUsing sixRows domain allow p1324 c1324 && checkCertificateUsing sixRows domain allow p1361 c1361 && checkCertificateUsing sixRows domain allow p1554 c1554) = true
  simp only [checked1324, checked1361, checked1554] <;> rfl

private def p1556 : Fin 15 → Option (Fin 3) := Function.update p1558 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1556 : checkCertificateUsing sixRows domain allow p1556 c1556 = true := by
  decide +kernel

private def p1557 : Fin 15 → Option (Fin 3) := Function.update p1558 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1557 : checkCertificateUsing sixRows domain allow p1557 c1557 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1558 : checkCertificateUsing sixRows domain allow p1558 c1558 = true := by
  change (checkCertificateUsing sixRows domain allow p1555 c1555 && checkCertificateUsing sixRows domain allow p1556 c1556 && checkCertificateUsing sixRows domain allow p1557 c1557) = true
  simp only [checked1555, checked1556, checked1557] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1559 : checkCertificateUsing sixRows domain allow p1559 c1559 = true := by
  change (checkCertificateUsing sixRows domain allow p1172 c1172 && checkCertificateUsing sixRows domain allow p1287 c1287 && checkCertificateUsing sixRows domain allow p1558 c1558) = true
  simp only [checked1172, checked1287, checked1558] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1560 : checkCertificateUsing sixRows domain allow p1560 c1560 = true := by
  change (checkCertificateUsing sixRows domain allow p555 c555 && checkCertificateUsing sixRows domain allow p1057 c1057 && checkCertificateUsing sixRows domain allow p1559 c1559) = true
  simp only [checked555, checked1057, checked1559] <;> rfl

theorem SixHole3_checked :
    checkCertificate sixRows {0,1,2,4,5,6,7,8,9,10,11,12,13,14} SixHole3Constraints
      (fun _ => none) SixHole3Certificate = true := by
  rw [SixHole3Constraints, checkCertificate_triples]
  exact checked1560

end LinearQuartets
