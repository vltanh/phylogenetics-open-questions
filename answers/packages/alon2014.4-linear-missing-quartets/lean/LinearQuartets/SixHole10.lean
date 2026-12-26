module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,2,3,4,5,6,7,8,9,11,12,13,14}
@[expose] def SixHole10Constraints : Finset (Finset (Fin 15)) := triples ({0,1,2,3,4,5,6,7,8,9,11,12,13,14} : Finset (Fin 15))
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
private def c70 : Certificate 15 105 := .bad {6,7,8}
private def c71 : Certificate 15 105 := .bad {6,7,8}
private def c72 : Certificate 15 105 := .bad {6,7,9}
private def c73 : Certificate 15 105 := .bad {1,8,12}
private def c74 : Certificate 15 105 := .bad {1,8,12}
private def c75 : Certificate 15 105 := .bad {3,9,13}
private def c76 : Certificate 15 105 := .bad {6,7,14}
private def c77 : Certificate 15 105 := .leaf 63
private def c78 : Certificate 15 105 := .bad {6,7,14}
private def c79 : Certificate 15 105 := .split 14 c76 c77 c78
private def c80 : Certificate 15 105 := .bad {3,9,13}
private def c81 : Certificate 15 105 := .split 13 c75 c79 c80
private def c82 : Certificate 15 105 := .split 12 c73 c74 c81
private def c83 : Certificate 15 105 := .bad {0,7,11}
private def c84 : Certificate 15 105 := .bad {0,7,11}
private def c85 : Certificate 15 105 := .split 11 c82 c83 c84
private def c86 : Certificate 15 105 := .bad {6,7,9}
private def c87 : Certificate 15 105 := .split 9 c72 c85 c86
private def c88 : Certificate 15 105 := .split 8 c70 c71 c87
private def c89 : Certificate 15 105 := .bad {0,7,11}
private def c90 : Certificate 15 105 := .leaf 55
private def c91 : Certificate 15 105 := .bad {6,8,14}
private def c92 : Certificate 15 105 := .bad {6,8,14}
private def c93 : Certificate 15 105 := .split 14 c90 c91 c92
private def c94 : Certificate 15 105 := .bad {1,8,12}
private def c95 : Certificate 15 105 := .bad {1,8,12}
private def c96 : Certificate 15 105 := .split 12 c93 c94 c95
private def c97 : Certificate 15 105 := .bad {1,8,12}
private def c98 : Certificate 15 105 := .bad {6,8,14}
private def c99 : Certificate 15 105 := .bad {6,8,14}
private def c100 : Certificate 15 105 := .leaf 82
private def c101 : Certificate 15 105 := .split 14 c98 c99 c100
private def c102 : Certificate 15 105 := .bad {1,8,12}
private def c103 : Certificate 15 105 := .split 12 c97 c101 c102
private def c104 : Certificate 15 105 := .bad {1,8,12}
private def c105 : Certificate 15 105 := .bad {1,8,12}
private def c106 : Certificate 15 105 := .bad {6,8,14}
private def c107 : Certificate 15 105 := .leaf 31
private def c108 : Certificate 15 105 := .bad {6,8,14}
private def c109 : Certificate 15 105 := .split 14 c106 c107 c108
private def c110 : Certificate 15 105 := .split 12 c104 c105 c109
private def c111 : Certificate 15 105 := .split 8 c96 c103 c110
private def c112 : Certificate 15 105 := .bad {3,9,13}
private def c113 : Certificate 15 105 := .bad {3,9,13}
private def c114 : Certificate 15 105 := .split 13 c111 c112 c113
private def c115 : Certificate 15 105 := .bad {0,7,11}
private def c116 : Certificate 15 105 := .split 11 c89 c114 c115
private def c117 : Certificate 15 105 := .bad {6,7,9}
private def c118 : Certificate 15 105 := .bad {6,7,9}
private def c119 : Certificate 15 105 := .split 9 c116 c117 c118
private def c120 : Certificate 15 105 := .bad {6,7,8}
private def c121 : Certificate 15 105 := .bad {6,7,8}
private def c122 : Certificate 15 105 := .bad {6,7,9}
private def c123 : Certificate 15 105 := .bad {6,7,9}
private def c124 : Certificate 15 105 := .bad {0,7,11}
private def c125 : Certificate 15 105 := .bad {0,7,11}
private def c126 : Certificate 15 105 := .bad {1,8,12}
private def c127 : Certificate 15 105 := .bad {1,8,12}
private def c128 : Certificate 15 105 := .bad {3,9,13}
private def c129 : Certificate 15 105 := .bad {3,9,13}
private def c130 : Certificate 15 105 := .bad {6,7,14}
private def c131 : Certificate 15 105 := .leaf 17
private def c132 : Certificate 15 105 := .bad {6,7,14}
private def c133 : Certificate 15 105 := .split 14 c130 c131 c132
private def c134 : Certificate 15 105 := .split 13 c128 c129 c133
private def c135 : Certificate 15 105 := .split 12 c126 c127 c134
private def c136 : Certificate 15 105 := .split 11 c124 c125 c135
private def c137 : Certificate 15 105 := .split 9 c122 c123 c136
private def c138 : Certificate 15 105 := .split 8 c120 c121 c137
private def c139 : Certificate 15 105 := .split 7 c88 c119 c138
private def c140 : Certificate 15 105 := .bad {6,7,8}
private def c141 : Certificate 15 105 := .bad {6,7,9}
private def c142 : Certificate 15 105 := .bad {1,8,12}
private def c143 : Certificate 15 105 := .bad {3,9,13}
private def c144 : Certificate 15 105 := .bad {6,7,14}
private def c145 : Certificate 15 105 := .leaf 70
private def c146 : Certificate 15 105 := .bad {6,7,14}
private def c147 : Certificate 15 105 := .split 14 c144 c145 c146
private def c148 : Certificate 15 105 := .bad {3,9,13}
private def c149 : Certificate 15 105 := .split 13 c143 c147 c148
private def c150 : Certificate 15 105 := .bad {1,8,12}
private def c151 : Certificate 15 105 := .split 12 c142 c149 c150
private def c152 : Certificate 15 105 := .bad {0,7,11}
private def c153 : Certificate 15 105 := .bad {0,7,11}
private def c154 : Certificate 15 105 := .split 11 c151 c152 c153
private def c155 : Certificate 15 105 := .bad {6,7,9}
private def c156 : Certificate 15 105 := .split 9 c141 c154 c155
private def c157 : Certificate 15 105 := .bad {6,7,8}
private def c158 : Certificate 15 105 := .split 8 c140 c156 c157
private def c159 : Certificate 15 105 := .bad {6,7,8}
private def c160 : Certificate 15 105 := .bad {6,7,9}
private def c161 : Certificate 15 105 := .bad {0,7,11}
private def c162 : Certificate 15 105 := .bad {1,8,12}
private def c163 : Certificate 15 105 := .bad {3,9,13}
private def c164 : Certificate 15 105 := .bad {6,7,14}
private def c165 : Certificate 15 105 := .bad {6,7,14}
private def c166 : Certificate 15 105 := .leaf 85
private def c167 : Certificate 15 105 := .split 14 c164 c165 c166
private def c168 : Certificate 15 105 := .bad {3,9,13}
private def c169 : Certificate 15 105 := .split 13 c163 c167 c168
private def c170 : Certificate 15 105 := .bad {1,8,12}
private def c171 : Certificate 15 105 := .split 12 c162 c169 c170
private def c172 : Certificate 15 105 := .bad {0,7,11}
private def c173 : Certificate 15 105 := .split 11 c161 c171 c172
private def c174 : Certificate 15 105 := .bad {6,7,9}
private def c175 : Certificate 15 105 := .split 9 c160 c173 c174
private def c176 : Certificate 15 105 := .bad {6,7,8}
private def c177 : Certificate 15 105 := .split 8 c159 c175 c176
private def c178 : Certificate 15 105 := .bad {0,7,11}
private def c179 : Certificate 15 105 := .bad {0,7,11}
private def c180 : Certificate 15 105 := .leaf 48
private def c181 : Certificate 15 105 := .bad {3,9,13}
private def c182 : Certificate 15 105 := .bad {3,9,13}
private def c183 : Certificate 15 105 := .split 13 c180 c181 c182
private def c184 : Certificate 15 105 := .bad {1,8,12}
private def c185 : Certificate 15 105 := .bad {1,8,12}
private def c186 : Certificate 15 105 := .split 12 c183 c184 c185
private def c187 : Certificate 15 105 := .bad {6,8,9}
private def c188 : Certificate 15 105 := .bad {6,8,9}
private def c189 : Certificate 15 105 := .split 9 c186 c187 c188
private def c190 : Certificate 15 105 := .bad {6,8,9}
private def c191 : Certificate 15 105 := .bad {1,8,12}
private def c192 : Certificate 15 105 := .bad {3,9,13}
private def c193 : Certificate 15 105 := .leaf 34
private def c194 : Certificate 15 105 := .bad {3,9,13}
private def c195 : Certificate 15 105 := .split 13 c192 c193 c194
private def c196 : Certificate 15 105 := .bad {1,8,12}
private def c197 : Certificate 15 105 := .split 12 c191 c195 c196
private def c198 : Certificate 15 105 := .bad {6,8,9}
private def c199 : Certificate 15 105 := .split 9 c190 c197 c198
private def c200 : Certificate 15 105 := .bad {6,8,9}
private def c201 : Certificate 15 105 := .bad {6,8,9}
private def c202 : Certificate 15 105 := .bad {1,8,12}
private def c203 : Certificate 15 105 := .bad {1,8,12}
private def c204 : Certificate 15 105 := .bad {3,9,13}
private def c205 : Certificate 15 105 := .bad {3,9,13}
private def c206 : Certificate 15 105 := .leaf 16
private def c207 : Certificate 15 105 := .split 13 c204 c205 c206
private def c208 : Certificate 15 105 := .split 12 c202 c203 c207
private def c209 : Certificate 15 105 := .split 9 c200 c201 c208
private def c210 : Certificate 15 105 := .split 8 c189 c199 c209
private def c211 : Certificate 15 105 := .bad {6,7,14}
private def c212 : Certificate 15 105 := .bad {6,7,14}
private def c213 : Certificate 15 105 := .split 14 c210 c211 c212
private def c214 : Certificate 15 105 := .split 11 c178 c179 c213
private def c215 : Certificate 15 105 := .split 7 c158 c177 c214
private def c216 : Certificate 15 105 := .split 6 c69 c139 c215
private def c217 : Certificate 15 105 := .bad {1,2,5}
private def c218 : Certificate 15 105 := .bad {1,2,5}
private def c219 : Certificate 15 105 := .split 5 c216 c217 c218
private def c220 : Certificate 15 105 := .bad {0,2,4}
private def c221 : Certificate 15 105 := .bad {0,2,4}
private def c222 : Certificate 15 105 := .split 4 c219 c220 c221
private def c223 : Certificate 15 105 := .bad {0,2,4}
private def c224 : Certificate 15 105 := .bad {1,2,5}
private def c225 : Certificate 15 105 := .bad {0,2,7}
private def c226 : Certificate 15 105 := .bad {0,2,7}
private def c227 : Certificate 15 105 := .bad {1,2,8}
private def c228 : Certificate 15 105 := .bad {1,2,8}
private def c229 : Certificate 15 105 := .bad {3,4,9}
private def c230 : Certificate 15 105 := .bad {3,4,9}
private def c231 : Certificate 15 105 := .bad {0,2,11}
private def c232 : Certificate 15 105 := .bad {0,2,11}
private def c233 : Certificate 15 105 := .bad {1,2,12}
private def c234 : Certificate 15 105 := .bad {1,2,12}
private def c235 : Certificate 15 105 := .bad {3,4,13}
private def c236 : Certificate 15 105 := .bad {3,4,13}
private def c237 : Certificate 15 105 := .bad {6,7,14}
private def c238 : Certificate 15 105 := .bad {6,7,14}
private def c239 : Certificate 15 105 := .leaf 90
private def c240 : Certificate 15 105 := .split 14 c237 c238 c239
private def c241 : Certificate 15 105 := .bad {6,7,14}
private def c242 : Certificate 15 105 := .leaf 92
private def c243 : Certificate 15 105 := .bad {6,7,14}
private def c244 : Certificate 15 105 := .split 14 c241 c242 c243
private def c245 : Certificate 15 105 := .leaf 91
private def c246 : Certificate 15 105 := .bad {6,7,14}
private def c247 : Certificate 15 105 := .bad {6,7,14}
private def c248 : Certificate 15 105 := .split 14 c245 c246 c247
private def c249 : Certificate 15 105 := .split 6 c240 c244 c248
private def c250 : Certificate 15 105 := .split 13 c235 c236 c249
private def c251 : Certificate 15 105 := .split 12 c233 c234 c250
private def c252 : Certificate 15 105 := .split 11 c231 c232 c251
private def c253 : Certificate 15 105 := .split 9 c229 c230 c252
private def c254 : Certificate 15 105 := .split 8 c227 c228 c253
private def c255 : Certificate 15 105 := .split 7 c225 c226 c254
private def c256 : Certificate 15 105 := .bad {1,2,5}
private def c257 : Certificate 15 105 := .split 5 c224 c255 c256
private def c258 : Certificate 15 105 := .bad {0,2,4}
private def c259 : Certificate 15 105 := .split 4 c223 c257 c258
private def c260 : Certificate 15 105 := .bad {0,2,4}
private def c261 : Certificate 15 105 := .bad {0,2,4}
private def c262 : Certificate 15 105 := .bad {1,2,5}
private def c263 : Certificate 15 105 := .bad {1,2,5}
private def c264 : Certificate 15 105 := .bad {0,2,7}
private def c265 : Certificate 15 105 := .bad {0,2,7}
private def c266 : Certificate 15 105 := .bad {1,2,8}
private def c267 : Certificate 15 105 := .bad {1,2,8}
private def c268 : Certificate 15 105 := .bad {3,4,9}
private def c269 : Certificate 15 105 := .bad {3,4,9}
private def c270 : Certificate 15 105 := .bad {0,2,11}
private def c271 : Certificate 15 105 := .bad {0,2,11}
private def c272 : Certificate 15 105 := .bad {1,2,12}
private def c273 : Certificate 15 105 := .bad {1,2,12}
private def c274 : Certificate 15 105 := .bad {3,4,13}
private def c275 : Certificate 15 105 := .bad {3,4,13}
private def c276 : Certificate 15 105 := .bad {6,7,14}
private def c277 : Certificate 15 105 := .bad {6,7,14}
private def c278 : Certificate 15 105 := .leaf 0
private def c279 : Certificate 15 105 := .split 14 c276 c277 c278
private def c280 : Certificate 15 105 := .bad {6,7,14}
private def c281 : Certificate 15 105 := .leaf 2
private def c282 : Certificate 15 105 := .bad {6,7,14}
private def c283 : Certificate 15 105 := .split 14 c280 c281 c282
private def c284 : Certificate 15 105 := .leaf 1
private def c285 : Certificate 15 105 := .bad {6,7,14}
private def c286 : Certificate 15 105 := .bad {6,7,14}
private def c287 : Certificate 15 105 := .split 14 c284 c285 c286
private def c288 : Certificate 15 105 := .split 6 c279 c283 c287
private def c289 : Certificate 15 105 := .split 13 c274 c275 c288
private def c290 : Certificate 15 105 := .split 12 c272 c273 c289
private def c291 : Certificate 15 105 := .split 11 c270 c271 c290
private def c292 : Certificate 15 105 := .split 9 c268 c269 c291
private def c293 : Certificate 15 105 := .split 8 c266 c267 c292
private def c294 : Certificate 15 105 := .split 7 c264 c265 c293
private def c295 : Certificate 15 105 := .split 5 c262 c263 c294
private def c296 : Certificate 15 105 := .split 4 c260 c261 c295
private def c297 : Certificate 15 105 := .split 2 c222 c259 c296
private def c298 : Certificate 15 105 := .bad {0,1,3}
private def c299 : Certificate 15 105 := .bad {0,1,3}
private def c300 : Certificate 15 105 := .split 3 c297 c298 c299
private def c301 : Certificate 15 105 := .bad {0,1,3}
private def c302 : Certificate 15 105 := .bad {0,1,6}
private def c303 : Certificate 15 105 := .bad {0,1,6}
private def c304 : Certificate 15 105 := .bad {1,2,5}
private def c305 : Certificate 15 105 := .bad {1,2,5}
private def c306 : Certificate 15 105 := .bad {1,2,8}
private def c307 : Certificate 15 105 := .bad {3,4,9}
private def c308 : Certificate 15 105 := .bad {1,2,12}
private def c309 : Certificate 15 105 := .bad {3,4,13}
private def c310 : Certificate 15 105 := .bad {6,7,14}
private def c311 : Certificate 15 105 := .leaf 69
private def c312 : Certificate 15 105 := .bad {6,7,14}
private def c313 : Certificate 15 105 := .split 14 c310 c311 c312
private def c314 : Certificate 15 105 := .bad {0,7,11}
private def c315 : Certificate 15 105 := .bad {0,7,11}
private def c316 : Certificate 15 105 := .split 11 c313 c314 c315
private def c317 : Certificate 15 105 := .bad {0,7,11}
private def c318 : Certificate 15 105 := .bad {6,7,14}
private def c319 : Certificate 15 105 := .bad {6,7,14}
private def c320 : Certificate 15 105 := .leaf 84
private def c321 : Certificate 15 105 := .split 14 c318 c319 c320
private def c322 : Certificate 15 105 := .bad {0,7,11}
private def c323 : Certificate 15 105 := .split 11 c317 c321 c322
private def c324 : Certificate 15 105 := .bad {0,7,11}
private def c325 : Certificate 15 105 := .bad {0,7,11}
private def c326 : Certificate 15 105 := .leaf 33
private def c327 : Certificate 15 105 := .bad {6,7,14}
private def c328 : Certificate 15 105 := .bad {6,7,14}
private def c329 : Certificate 15 105 := .split 14 c326 c327 c328
private def c330 : Certificate 15 105 := .split 11 c324 c325 c329
private def c331 : Certificate 15 105 := .split 7 c316 c323 c330
private def c332 : Certificate 15 105 := .bad {3,4,13}
private def c333 : Certificate 15 105 := .split 13 c309 c331 c332
private def c334 : Certificate 15 105 := .bad {1,2,12}
private def c335 : Certificate 15 105 := .split 12 c308 c333 c334
private def c336 : Certificate 15 105 := .bad {3,4,9}
private def c337 : Certificate 15 105 := .split 9 c307 c335 c336
private def c338 : Certificate 15 105 := .bad {1,2,8}
private def c339 : Certificate 15 105 := .split 8 c306 c337 c338
private def c340 : Certificate 15 105 := .split 5 c304 c305 c339
private def c341 : Certificate 15 105 := .bad {0,2,4}
private def c342 : Certificate 15 105 := .bad {0,2,4}
private def c343 : Certificate 15 105 := .split 4 c340 c341 c342
private def c344 : Certificate 15 105 := .bad {0,2,4}
private def c345 : Certificate 15 105 := .bad {0,2,7}
private def c346 : Certificate 15 105 := .bad {0,2,7}
private def c347 : Certificate 15 105 := .bad {0,2,11}
private def c348 : Certificate 15 105 := .bad {0,2,11}
private def c349 : Certificate 15 105 := .leaf 57
private def c350 : Certificate 15 105 := .bad {3,5,13}
private def c351 : Certificate 15 105 := .bad {3,5,13}
private def c352 : Certificate 15 105 := .split 13 c349 c350 c351
private def c353 : Certificate 15 105 := .bad {1,5,12}
private def c354 : Certificate 15 105 := .bad {1,5,12}
private def c355 : Certificate 15 105 := .split 12 c352 c353 c354
private def c356 : Certificate 15 105 := .bad {1,5,12}
private def c357 : Certificate 15 105 := .bad {1,5,12}
private def c358 : Certificate 15 105 := .bad {3,5,13}
private def c359 : Certificate 15 105 := .bad {3,5,13}
private def c360 : Certificate 15 105 := .leaf 96
private def c361 : Certificate 15 105 := .split 13 c358 c359 c360
private def c362 : Certificate 15 105 := .split 12 c356 c357 c361
private def c363 : Certificate 15 105 := .bad {1,5,12}
private def c364 : Certificate 15 105 := .bad {3,5,13}
private def c365 : Certificate 15 105 := .leaf 36
private def c366 : Certificate 15 105 := .bad {3,5,13}
private def c367 : Certificate 15 105 := .split 13 c364 c365 c366
private def c368 : Certificate 15 105 := .bad {1,5,12}
private def c369 : Certificate 15 105 := .split 12 c363 c367 c368
private def c370 : Certificate 15 105 := .split 5 c355 c362 c369
private def c371 : Certificate 15 105 := .bad {6,7,14}
private def c372 : Certificate 15 105 := .bad {6,7,14}
private def c373 : Certificate 15 105 := .split 14 c370 c371 c372
private def c374 : Certificate 15 105 := .split 11 c347 c348 c373
private def c375 : Certificate 15 105 := .bad {3,4,9}
private def c376 : Certificate 15 105 := .bad {3,4,9}
private def c377 : Certificate 15 105 := .split 9 c374 c375 c376
private def c378 : Certificate 15 105 := .bad {1,2,8}
private def c379 : Certificate 15 105 := .bad {1,2,8}
private def c380 : Certificate 15 105 := .split 8 c377 c378 c379
private def c381 : Certificate 15 105 := .split 7 c345 c346 c380
private def c382 : Certificate 15 105 := .bad {0,2,4}
private def c383 : Certificate 15 105 := .split 4 c344 c381 c382
private def c384 : Certificate 15 105 := .bad {0,2,4}
private def c385 : Certificate 15 105 := .bad {0,2,4}
private def c386 : Certificate 15 105 := .bad {1,2,5}
private def c387 : Certificate 15 105 := .bad {1,2,5}
private def c388 : Certificate 15 105 := .bad {0,2,7}
private def c389 : Certificate 15 105 := .bad {0,2,7}
private def c390 : Certificate 15 105 := .bad {1,2,8}
private def c391 : Certificate 15 105 := .bad {1,2,8}
private def c392 : Certificate 15 105 := .bad {3,4,9}
private def c393 : Certificate 15 105 := .bad {3,4,9}
private def c394 : Certificate 15 105 := .bad {0,2,11}
private def c395 : Certificate 15 105 := .bad {0,2,11}
private def c396 : Certificate 15 105 := .bad {1,2,12}
private def c397 : Certificate 15 105 := .bad {3,4,13}
private def c398 : Certificate 15 105 := .leaf 5
private def c399 : Certificate 15 105 := .bad {6,7,14}
private def c400 : Certificate 15 105 := .bad {6,7,14}
private def c401 : Certificate 15 105 := .split 14 c398 c399 c400
private def c402 : Certificate 15 105 := .bad {3,4,13}
private def c403 : Certificate 15 105 := .split 13 c397 c401 c402
private def c404 : Certificate 15 105 := .bad {1,2,12}
private def c405 : Certificate 15 105 := .split 12 c396 c403 c404
private def c406 : Certificate 15 105 := .split 11 c394 c395 c405
private def c407 : Certificate 15 105 := .split 9 c392 c393 c406
private def c408 : Certificate 15 105 := .split 8 c390 c391 c407
private def c409 : Certificate 15 105 := .split 7 c388 c389 c408
private def c410 : Certificate 15 105 := .split 5 c386 c387 c409
private def c411 : Certificate 15 105 := .split 4 c384 c385 c410
private def c412 : Certificate 15 105 := .split 2 c343 c383 c411
private def c413 : Certificate 15 105 := .split 6 c302 c303 c412
private def c414 : Certificate 15 105 := .bad {0,1,3}
private def c415 : Certificate 15 105 := .split 3 c301 c413 c414
private def c416 : Certificate 15 105 := .bad {0,1,3}
private def c417 : Certificate 15 105 := .bad {0,1,3}
private def c418 : Certificate 15 105 := .bad {0,1,6}
private def c419 : Certificate 15 105 := .bad {0,1,6}
private def c420 : Certificate 15 105 := .bad {1,2,5}
private def c421 : Certificate 15 105 := .bad {1,2,8}
private def c422 : Certificate 15 105 := .bad {3,4,9}
private def c423 : Certificate 15 105 := .bad {1,2,12}
private def c424 : Certificate 15 105 := .bad {3,4,13}
private def c425 : Certificate 15 105 := .bad {6,7,14}
private def c426 : Certificate 15 105 := .leaf 71
private def c427 : Certificate 15 105 := .bad {6,7,14}
private def c428 : Certificate 15 105 := .split 14 c425 c426 c427
private def c429 : Certificate 15 105 := .bad {0,7,11}
private def c430 : Certificate 15 105 := .bad {0,7,11}
private def c431 : Certificate 15 105 := .split 11 c428 c429 c430
private def c432 : Certificate 15 105 := .bad {0,7,11}
private def c433 : Certificate 15 105 := .bad {6,7,14}
private def c434 : Certificate 15 105 := .bad {6,7,14}
private def c435 : Certificate 15 105 := .leaf 86
private def c436 : Certificate 15 105 := .split 14 c433 c434 c435
private def c437 : Certificate 15 105 := .bad {0,7,11}
private def c438 : Certificate 15 105 := .split 11 c432 c436 c437
private def c439 : Certificate 15 105 := .bad {0,7,11}
private def c440 : Certificate 15 105 := .bad {0,7,11}
private def c441 : Certificate 15 105 := .leaf 35
private def c442 : Certificate 15 105 := .bad {6,7,14}
private def c443 : Certificate 15 105 := .bad {6,7,14}
private def c444 : Certificate 15 105 := .split 14 c441 c442 c443
private def c445 : Certificate 15 105 := .split 11 c439 c440 c444
private def c446 : Certificate 15 105 := .split 7 c431 c438 c445
private def c447 : Certificate 15 105 := .bad {3,4,13}
private def c448 : Certificate 15 105 := .split 13 c424 c446 c447
private def c449 : Certificate 15 105 := .bad {1,2,12}
private def c450 : Certificate 15 105 := .split 12 c423 c448 c449
private def c451 : Certificate 15 105 := .bad {3,4,9}
private def c452 : Certificate 15 105 := .split 9 c422 c450 c451
private def c453 : Certificate 15 105 := .bad {1,2,8}
private def c454 : Certificate 15 105 := .split 8 c421 c452 c453
private def c455 : Certificate 15 105 := .bad {1,2,5}
private def c456 : Certificate 15 105 := .split 5 c420 c454 c455
private def c457 : Certificate 15 105 := .bad {0,2,4}
private def c458 : Certificate 15 105 := .bad {0,2,4}
private def c459 : Certificate 15 105 := .split 4 c456 c457 c458
private def c460 : Certificate 15 105 := .bad {0,2,4}
private def c461 : Certificate 15 105 := .bad {1,2,5}
private def c462 : Certificate 15 105 := .bad {0,2,7}
private def c463 : Certificate 15 105 := .bad {0,2,7}
private def c464 : Certificate 15 105 := .bad {1,2,8}
private def c465 : Certificate 15 105 := .bad {3,4,9}
private def c466 : Certificate 15 105 := .bad {0,2,11}
private def c467 : Certificate 15 105 := .bad {0,2,11}
private def c468 : Certificate 15 105 := .bad {1,2,12}
private def c469 : Certificate 15 105 := .bad {1,2,12}
private def c470 : Certificate 15 105 := .bad {3,4,13}
private def c471 : Certificate 15 105 := .bad {3,4,13}
private def c472 : Certificate 15 105 := .leaf 95
private def c473 : Certificate 15 105 := .bad {6,7,14}
private def c474 : Certificate 15 105 := .bad {6,7,14}
private def c475 : Certificate 15 105 := .split 14 c472 c473 c474
private def c476 : Certificate 15 105 := .split 13 c470 c471 c475
private def c477 : Certificate 15 105 := .split 12 c468 c469 c476
private def c478 : Certificate 15 105 := .split 11 c466 c467 c477
private def c479 : Certificate 15 105 := .bad {3,4,9}
private def c480 : Certificate 15 105 := .split 9 c465 c478 c479
private def c481 : Certificate 15 105 := .bad {1,2,8}
private def c482 : Certificate 15 105 := .split 8 c464 c480 c481
private def c483 : Certificate 15 105 := .split 7 c462 c463 c482
private def c484 : Certificate 15 105 := .bad {1,2,5}
private def c485 : Certificate 15 105 := .split 5 c461 c483 c484
private def c486 : Certificate 15 105 := .bad {0,2,4}
private def c487 : Certificate 15 105 := .split 4 c460 c485 c486
private def c488 : Certificate 15 105 := .bad {0,2,4}
private def c489 : Certificate 15 105 := .bad {0,2,4}
private def c490 : Certificate 15 105 := .bad {0,2,7}
private def c491 : Certificate 15 105 := .bad {0,2,7}
private def c492 : Certificate 15 105 := .bad {0,2,11}
private def c493 : Certificate 15 105 := .bad {0,2,11}
private def c494 : Certificate 15 105 := .leaf 45
private def c495 : Certificate 15 105 := .bad {3,5,9}
private def c496 : Certificate 15 105 := .bad {3,5,9}
private def c497 : Certificate 15 105 := .split 9 c494 c495 c496
private def c498 : Certificate 15 105 := .bad {1,5,8}
private def c499 : Certificate 15 105 := .bad {1,5,8}
private def c500 : Certificate 15 105 := .split 8 c497 c498 c499
private def c501 : Certificate 15 105 := .bad {1,5,8}
private def c502 : Certificate 15 105 := .bad {3,5,9}
private def c503 : Certificate 15 105 := .leaf 24
private def c504 : Certificate 15 105 := .bad {3,5,9}
private def c505 : Certificate 15 105 := .split 9 c502 c503 c504
private def c506 : Certificate 15 105 := .bad {1,5,8}
private def c507 : Certificate 15 105 := .split 8 c501 c505 c506
private def c508 : Certificate 15 105 := .bad {1,5,8}
private def c509 : Certificate 15 105 := .bad {1,5,8}
private def c510 : Certificate 15 105 := .bad {3,5,9}
private def c511 : Certificate 15 105 := .bad {3,5,9}
private def c512 : Certificate 15 105 := .leaf 6
private def c513 : Certificate 15 105 := .split 9 c510 c511 c512
private def c514 : Certificate 15 105 := .split 8 c508 c509 c513
private def c515 : Certificate 15 105 := .split 5 c500 c507 c514
private def c516 : Certificate 15 105 := .bad {6,7,14}
private def c517 : Certificate 15 105 := .bad {6,7,14}
private def c518 : Certificate 15 105 := .split 14 c515 c516 c517
private def c519 : Certificate 15 105 := .bad {3,4,13}
private def c520 : Certificate 15 105 := .bad {3,4,13}
private def c521 : Certificate 15 105 := .split 13 c518 c519 c520
private def c522 : Certificate 15 105 := .bad {1,2,12}
private def c523 : Certificate 15 105 := .bad {1,2,12}
private def c524 : Certificate 15 105 := .split 12 c521 c522 c523
private def c525 : Certificate 15 105 := .split 11 c492 c493 c524
private def c526 : Certificate 15 105 := .split 7 c490 c491 c525
private def c527 : Certificate 15 105 := .split 4 c488 c489 c526
private def c528 : Certificate 15 105 := .split 2 c459 c487 c527
private def c529 : Certificate 15 105 := .split 6 c418 c419 c528
private def c530 : Certificate 15 105 := .split 3 c416 c417 c529
private def c531 : Certificate 15 105 := .split 1 c300 c415 c530
private def c532 : Certificate 15 105 := .bad {0,1,3}
private def c533 : Certificate 15 105 := .bad {0,1,3}
private def c534 : Certificate 15 105 := .bad {0,1,6}
private def c535 : Certificate 15 105 := .bad {0,2,4}
private def c536 : Certificate 15 105 := .bad {0,2,4}
private def c537 : Certificate 15 105 := .bad {0,2,7}
private def c538 : Certificate 15 105 := .bad {0,2,11}
private def c539 : Certificate 15 105 := .leaf 54
private def c540 : Certificate 15 105 := .bad {6,8,14}
private def c541 : Certificate 15 105 := .bad {6,8,14}
private def c542 : Certificate 15 105 := .split 14 c539 c540 c541
private def c543 : Certificate 15 105 := .bad {1,8,12}
private def c544 : Certificate 15 105 := .bad {1,8,12}
private def c545 : Certificate 15 105 := .split 12 c542 c543 c544
private def c546 : Certificate 15 105 := .bad {1,8,12}
private def c547 : Certificate 15 105 := .bad {6,8,14}
private def c548 : Certificate 15 105 := .bad {6,8,14}
private def c549 : Certificate 15 105 := .leaf 81
private def c550 : Certificate 15 105 := .split 14 c547 c548 c549
private def c551 : Certificate 15 105 := .bad {1,8,12}
private def c552 : Certificate 15 105 := .split 12 c546 c550 c551
private def c553 : Certificate 15 105 := .bad {1,8,12}
private def c554 : Certificate 15 105 := .bad {1,8,12}
private def c555 : Certificate 15 105 := .bad {6,8,14}
private def c556 : Certificate 15 105 := .leaf 30
private def c557 : Certificate 15 105 := .bad {6,8,14}
private def c558 : Certificate 15 105 := .split 14 c555 c556 c557
private def c559 : Certificate 15 105 := .split 12 c553 c554 c558
private def c560 : Certificate 15 105 := .split 8 c545 c552 c559
private def c561 : Certificate 15 105 := .bad {3,4,13}
private def c562 : Certificate 15 105 := .bad {3,4,13}
private def c563 : Certificate 15 105 := .split 13 c560 c561 c562
private def c564 : Certificate 15 105 := .bad {0,2,11}
private def c565 : Certificate 15 105 := .split 11 c538 c563 c564
private def c566 : Certificate 15 105 := .bad {3,5,9}
private def c567 : Certificate 15 105 := .bad {3,5,9}
private def c568 : Certificate 15 105 := .split 9 c565 c566 c567
private def c569 : Certificate 15 105 := .bad {0,2,7}
private def c570 : Certificate 15 105 := .split 7 c537 c568 c569
private def c571 : Certificate 15 105 := .bad {1,2,5}
private def c572 : Certificate 15 105 := .bad {1,2,5}
private def c573 : Certificate 15 105 := .split 5 c570 c571 c572
private def c574 : Certificate 15 105 := .split 4 c535 c536 c573
private def c575 : Certificate 15 105 := .bad {1,2,5}
private def c576 : Certificate 15 105 := .bad {1,2,8}
private def c577 : Certificate 15 105 := .bad {1,2,8}
private def c578 : Certificate 15 105 := .bad {3,5,9}
private def c579 : Certificate 15 105 := .bad {1,2,12}
private def c580 : Certificate 15 105 := .bad {1,2,12}
private def c581 : Certificate 15 105 := .bad {6,7,14}
private def c582 : Certificate 15 105 := .bad {3,4,13}
private def c583 : Certificate 15 105 := .leaf 72
private def c584 : Certificate 15 105 := .bad {3,4,13}
private def c585 : Certificate 15 105 := .split 13 c582 c583 c584
private def c586 : Certificate 15 105 := .bad {0,4,11}
private def c587 : Certificate 15 105 := .bad {0,4,11}
private def c588 : Certificate 15 105 := .split 11 c585 c586 c587
private def c589 : Certificate 15 105 := .bad {0,4,11}
private def c590 : Certificate 15 105 := .bad {0,4,11}
private def c591 : Certificate 15 105 := .bad {3,4,13}
private def c592 : Certificate 15 105 := .bad {3,4,13}
private def c593 : Certificate 15 105 := .leaf 99
private def c594 : Certificate 15 105 := .split 13 c591 c592 c593
private def c595 : Certificate 15 105 := .split 11 c589 c590 c594
private def c596 : Certificate 15 105 := .bad {0,4,11}
private def c597 : Certificate 15 105 := .leaf 39
private def c598 : Certificate 15 105 := .bad {3,4,13}
private def c599 : Certificate 15 105 := .bad {3,4,13}
private def c600 : Certificate 15 105 := .split 13 c597 c598 c599
private def c601 : Certificate 15 105 := .bad {0,4,11}
private def c602 : Certificate 15 105 := .split 11 c596 c600 c601
private def c603 : Certificate 15 105 := .split 4 c588 c595 c602
private def c604 : Certificate 15 105 := .bad {6,7,14}
private def c605 : Certificate 15 105 := .split 14 c581 c603 c604
private def c606 : Certificate 15 105 := .split 12 c579 c580 c605
private def c607 : Certificate 15 105 := .bad {3,5,9}
private def c608 : Certificate 15 105 := .split 9 c578 c606 c607
private def c609 : Certificate 15 105 := .split 8 c576 c577 c608
private def c610 : Certificate 15 105 := .bad {0,2,7}
private def c611 : Certificate 15 105 := .bad {0,2,7}
private def c612 : Certificate 15 105 := .split 7 c609 c610 c611
private def c613 : Certificate 15 105 := .bad {1,2,5}
private def c614 : Certificate 15 105 := .split 5 c575 c612 c613
private def c615 : Certificate 15 105 := .bad {0,2,4}
private def c616 : Certificate 15 105 := .bad {0,2,4}
private def c617 : Certificate 15 105 := .bad {1,2,5}
private def c618 : Certificate 15 105 := .bad {1,2,5}
private def c619 : Certificate 15 105 := .bad {0,2,7}
private def c620 : Certificate 15 105 := .bad {0,2,7}
private def c621 : Certificate 15 105 := .bad {1,2,8}
private def c622 : Certificate 15 105 := .bad {1,2,8}
private def c623 : Certificate 15 105 := .bad {3,5,9}
private def c624 : Certificate 15 105 := .bad {3,5,9}
private def c625 : Certificate 15 105 := .bad {0,2,11}
private def c626 : Certificate 15 105 := .bad {1,2,12}
private def c627 : Certificate 15 105 := .bad {1,2,12}
private def c628 : Certificate 15 105 := .bad {6,7,14}
private def c629 : Certificate 15 105 := .leaf 4
private def c630 : Certificate 15 105 := .bad {6,7,14}
private def c631 : Certificate 15 105 := .split 14 c628 c629 c630
private def c632 : Certificate 15 105 := .bad {3,4,13}
private def c633 : Certificate 15 105 := .bad {3,4,13}
private def c634 : Certificate 15 105 := .split 13 c631 c632 c633
private def c635 : Certificate 15 105 := .split 12 c626 c627 c634
private def c636 : Certificate 15 105 := .bad {0,2,11}
private def c637 : Certificate 15 105 := .split 11 c625 c635 c636
private def c638 : Certificate 15 105 := .split 9 c623 c624 c637
private def c639 : Certificate 15 105 := .split 8 c621 c622 c638
private def c640 : Certificate 15 105 := .split 7 c619 c620 c639
private def c641 : Certificate 15 105 := .split 5 c617 c618 c640
private def c642 : Certificate 15 105 := .split 4 c615 c616 c641
private def c643 : Certificate 15 105 := .split 2 c574 c614 c642
private def c644 : Certificate 15 105 := .bad {0,1,6}
private def c645 : Certificate 15 105 := .split 6 c534 c643 c644
private def c646 : Certificate 15 105 := .split 3 c532 c533 c645
private def c647 : Certificate 15 105 := .bad {0,2,4}
private def c648 : Certificate 15 105 := .bad {0,2,4}
private def c649 : Certificate 15 105 := .bad {1,2,5}
private def c650 : Certificate 15 105 := .bad {1,2,5}
private def c651 : Certificate 15 105 := .bad {0,2,7}
private def c652 : Certificate 15 105 := .bad {1,2,8}
private def c653 : Certificate 15 105 := .bad {4,5,9}
private def c654 : Certificate 15 105 := .bad {4,5,9}
private def c655 : Certificate 15 105 := .bad {0,2,11}
private def c656 : Certificate 15 105 := .bad {1,2,12}
private def c657 : Certificate 15 105 := .bad {6,7,14}
private def c658 : Certificate 15 105 := .bad {6,7,14}
private def c659 : Certificate 15 105 := .bad {3,4,13}
private def c660 : Certificate 15 105 := .bad {3,4,13}
private def c661 : Certificate 15 105 := .leaf 75
private def c662 : Certificate 15 105 := .split 13 c659 c660 c661
private def c663 : Certificate 15 105 := .bad {3,4,13}
private def c664 : Certificate 15 105 := .leaf 77
private def c665 : Certificate 15 105 := .bad {3,4,13}
private def c666 : Certificate 15 105 := .split 13 c663 c664 c665
private def c667 : Certificate 15 105 := .leaf 76
private def c668 : Certificate 15 105 := .bad {3,4,13}
private def c669 : Certificate 15 105 := .bad {3,4,13}
private def c670 : Certificate 15 105 := .split 13 c667 c668 c669
private def c671 : Certificate 15 105 := .split 3 c662 c666 c670
private def c672 : Certificate 15 105 := .split 14 c657 c658 c671
private def c673 : Certificate 15 105 := .bad {1,2,12}
private def c674 : Certificate 15 105 := .split 12 c656 c672 c673
private def c675 : Certificate 15 105 := .bad {0,2,11}
private def c676 : Certificate 15 105 := .split 11 c655 c674 c675
private def c677 : Certificate 15 105 := .split 9 c653 c654 c676
private def c678 : Certificate 15 105 := .bad {1,2,8}
private def c679 : Certificate 15 105 := .split 8 c652 c677 c678
private def c680 : Certificate 15 105 := .bad {0,2,7}
private def c681 : Certificate 15 105 := .split 7 c651 c679 c680
private def c682 : Certificate 15 105 := .split 5 c649 c650 c681
private def c683 : Certificate 15 105 := .split 4 c647 c648 c682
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
private def c706 : Certificate 15 105 := .bad {1,5,12}
private def c707 : Certificate 15 105 := .bad {1,5,12}
private def c708 : Certificate 15 105 := .split 12 c705 c706 c707
private def c709 : Certificate 15 105 := .bad {0,4,11}
private def c710 : Certificate 15 105 := .bad {0,4,11}
private def c711 : Certificate 15 105 := .split 11 c708 c709 c710
private def c712 : Certificate 15 105 := .bad {3,4,5}
private def c713 : Certificate 15 105 := .bad {3,4,5}
private def c714 : Certificate 15 105 := .split 5 c711 c712 c713
private def c715 : Certificate 15 105 := .bad {3,4,5}
private def c716 : Certificate 15 105 := .bad {3,4,9}
private def c717 : Certificate 15 105 := .bad {3,4,9}
private def c718 : Certificate 15 105 := .bad {0,4,11}
private def c719 : Certificate 15 105 := .bad {0,4,11}
private def c720 : Certificate 15 105 := .bad {1,5,12}
private def c721 : Certificate 15 105 := .bad {1,5,12}
private def c722 : Certificate 15 105 := .bad {3,4,13}
private def c723 : Certificate 15 105 := .bad {3,4,13}
private def c724 : Certificate 15 105 := .bad {6,9,14}
private def c725 : Certificate 15 105 := .bad {6,9,14}
private def c726 : Certificate 15 105 := .leaf 93
private def c727 : Certificate 15 105 := .split 14 c724 c725 c726
private def c728 : Certificate 15 105 := .split 13 c722 c723 c727
private def c729 : Certificate 15 105 := .split 12 c720 c721 c728
private def c730 : Certificate 15 105 := .split 11 c718 c719 c729
private def c731 : Certificate 15 105 := .split 9 c716 c717 c730
private def c732 : Certificate 15 105 := .bad {3,4,5}
private def c733 : Certificate 15 105 := .split 5 c715 c731 c732
private def c734 : Certificate 15 105 := .bad {3,4,5}
private def c735 : Certificate 15 105 := .bad {3,4,5}
private def c736 : Certificate 15 105 := .bad {3,4,9}
private def c737 : Certificate 15 105 := .bad {3,4,9}
private def c738 : Certificate 15 105 := .bad {0,4,11}
private def c739 : Certificate 15 105 := .bad {1,5,12}
private def c740 : Certificate 15 105 := .bad {3,4,13}
private def c741 : Certificate 15 105 := .bad {3,4,13}
private def c742 : Certificate 15 105 := .bad {6,9,14}
private def c743 : Certificate 15 105 := .bad {6,9,14}
private def c744 : Certificate 15 105 := .leaf 18
private def c745 : Certificate 15 105 := .split 14 c742 c743 c744
private def c746 : Certificate 15 105 := .split 13 c740 c741 c745
private def c747 : Certificate 15 105 := .bad {1,5,12}
private def c748 : Certificate 15 105 := .split 12 c739 c746 c747
private def c749 : Certificate 15 105 := .bad {0,4,11}
private def c750 : Certificate 15 105 := .split 11 c738 c748 c749
private def c751 : Certificate 15 105 := .split 9 c736 c737 c750
private def c752 : Certificate 15 105 := .split 5 c734 c735 c751
private def c753 : Certificate 15 105 := .split 4 c714 c733 c752
private def c754 : Certificate 15 105 := .bad {3,4,5}
private def c755 : Certificate 15 105 := .bad {3,4,5}
private def c756 : Certificate 15 105 := .bad {3,4,9}
private def c757 : Certificate 15 105 := .bad {1,5,12}
private def c758 : Certificate 15 105 := .bad {3,4,13}
private def c759 : Certificate 15 105 := .bad {6,9,14}
private def c760 : Certificate 15 105 := .leaf 64
private def c761 : Certificate 15 105 := .bad {6,9,14}
private def c762 : Certificate 15 105 := .split 14 c759 c760 c761
private def c763 : Certificate 15 105 := .bad {3,4,13}
private def c764 : Certificate 15 105 := .split 13 c758 c762 c763
private def c765 : Certificate 15 105 := .bad {1,5,12}
private def c766 : Certificate 15 105 := .split 12 c757 c764 c765
private def c767 : Certificate 15 105 := .bad {0,4,11}
private def c768 : Certificate 15 105 := .bad {0,4,11}
private def c769 : Certificate 15 105 := .split 11 c766 c767 c768
private def c770 : Certificate 15 105 := .bad {3,4,9}
private def c771 : Certificate 15 105 := .split 9 c756 c769 c770
private def c772 : Certificate 15 105 := .split 5 c754 c755 c771
private def c773 : Certificate 15 105 := .bad {0,4,11}
private def c774 : Certificate 15 105 := .bad {0,4,11}
private def c775 : Certificate 15 105 := .leaf 58
private def c776 : Certificate 15 105 := .bad {3,5,13}
private def c777 : Certificate 15 105 := .bad {3,5,13}
private def c778 : Certificate 15 105 := .split 13 c775 c776 c777
private def c779 : Certificate 15 105 := .bad {1,5,12}
private def c780 : Certificate 15 105 := .bad {1,5,12}
private def c781 : Certificate 15 105 := .split 12 c778 c779 c780
private def c782 : Certificate 15 105 := .bad {1,5,12}
private def c783 : Certificate 15 105 := .bad {1,5,12}
private def c784 : Certificate 15 105 := .bad {3,5,13}
private def c785 : Certificate 15 105 := .bad {3,5,13}
private def c786 : Certificate 15 105 := .leaf 97
private def c787 : Certificate 15 105 := .split 13 c784 c785 c786
private def c788 : Certificate 15 105 := .split 12 c782 c783 c787
private def c789 : Certificate 15 105 := .bad {1,5,12}
private def c790 : Certificate 15 105 := .bad {3,5,13}
private def c791 : Certificate 15 105 := .leaf 37
private def c792 : Certificate 15 105 := .bad {3,5,13}
private def c793 : Certificate 15 105 := .split 13 c790 c791 c792
private def c794 : Certificate 15 105 := .bad {1,5,12}
private def c795 : Certificate 15 105 := .split 12 c789 c793 c794
private def c796 : Certificate 15 105 := .split 5 c781 c788 c795
private def c797 : Certificate 15 105 := .bad {6,9,14}
private def c798 : Certificate 15 105 := .bad {6,9,14}
private def c799 : Certificate 15 105 := .split 14 c796 c797 c798
private def c800 : Certificate 15 105 := .split 11 c773 c774 c799
private def c801 : Certificate 15 105 := .bad {3,4,9}
private def c802 : Certificate 15 105 := .bad {3,4,9}
private def c803 : Certificate 15 105 := .split 9 c800 c801 c802
private def c804 : Certificate 15 105 := .bad {3,4,5}
private def c805 : Certificate 15 105 := .bad {3,4,5}
private def c806 : Certificate 15 105 := .bad {3,4,9}
private def c807 : Certificate 15 105 := .bad {3,4,9}
private def c808 : Certificate 15 105 := .bad {0,4,11}
private def c809 : Certificate 15 105 := .bad {1,5,12}
private def c810 : Certificate 15 105 := .bad {3,4,13}
private def c811 : Certificate 15 105 := .bad {6,9,14}
private def c812 : Certificate 15 105 := .bad {6,9,14}
private def c813 : Certificate 15 105 := .leaf 20
private def c814 : Certificate 15 105 := .split 14 c811 c812 c813
private def c815 : Certificate 15 105 := .bad {3,4,13}
private def c816 : Certificate 15 105 := .split 13 c810 c814 c815
private def c817 : Certificate 15 105 := .bad {1,5,12}
private def c818 : Certificate 15 105 := .split 12 c809 c816 c817
private def c819 : Certificate 15 105 := .bad {0,4,11}
private def c820 : Certificate 15 105 := .split 11 c808 c818 c819
private def c821 : Certificate 15 105 := .split 9 c806 c807 c820
private def c822 : Certificate 15 105 := .split 5 c804 c805 c821
private def c823 : Certificate 15 105 := .split 4 c772 c803 c822
private def c824 : Certificate 15 105 := .bad {3,4,5}
private def c825 : Certificate 15 105 := .bad {3,4,9}
private def c826 : Certificate 15 105 := .bad {1,5,12}
private def c827 : Certificate 15 105 := .bad {1,5,12}
private def c828 : Certificate 15 105 := .bad {3,4,13}
private def c829 : Certificate 15 105 := .bad {6,9,14}
private def c830 : Certificate 15 105 := .leaf 73
private def c831 : Certificate 15 105 := .bad {6,9,14}
private def c832 : Certificate 15 105 := .split 14 c829 c830 c831
private def c833 : Certificate 15 105 := .bad {3,4,13}
private def c834 : Certificate 15 105 := .split 13 c828 c832 c833
private def c835 : Certificate 15 105 := .split 12 c826 c827 c834
private def c836 : Certificate 15 105 := .bad {0,4,11}
private def c837 : Certificate 15 105 := .bad {0,4,11}
private def c838 : Certificate 15 105 := .split 11 c835 c836 c837
private def c839 : Certificate 15 105 := .bad {3,4,9}
private def c840 : Certificate 15 105 := .split 9 c825 c838 c839
private def c841 : Certificate 15 105 := .bad {3,4,5}
private def c842 : Certificate 15 105 := .split 5 c824 c840 c841
private def c843 : Certificate 15 105 := .bad {3,4,5}
private def c844 : Certificate 15 105 := .bad {3,4,9}
private def c845 : Certificate 15 105 := .bad {0,4,11}
private def c846 : Certificate 15 105 := .bad {0,4,11}
private def c847 : Certificate 15 105 := .bad {1,5,12}
private def c848 : Certificate 15 105 := .bad {1,5,12}
private def c849 : Certificate 15 105 := .bad {3,4,13}
private def c850 : Certificate 15 105 := .bad {3,4,13}
private def c851 : Certificate 15 105 := .bad {6,9,14}
private def c852 : Certificate 15 105 := .leaf 100
private def c853 : Certificate 15 105 := .bad {6,9,14}
private def c854 : Certificate 15 105 := .split 14 c851 c852 c853
private def c855 : Certificate 15 105 := .split 13 c849 c850 c854
private def c856 : Certificate 15 105 := .split 12 c847 c848 c855
private def c857 : Certificate 15 105 := .split 11 c845 c846 c856
private def c858 : Certificate 15 105 := .bad {3,4,9}
private def c859 : Certificate 15 105 := .split 9 c844 c857 c858
private def c860 : Certificate 15 105 := .bad {3,4,5}
private def c861 : Certificate 15 105 := .split 5 c843 c859 c860
private def c862 : Certificate 15 105 := .bad {0,4,11}
private def c863 : Certificate 15 105 := .leaf 49
private def c864 : Certificate 15 105 := .bad {6,9,14}
private def c865 : Certificate 15 105 := .bad {6,9,14}
private def c866 : Certificate 15 105 := .split 14 c863 c864 c865
private def c867 : Certificate 15 105 := .bad {1,5,12}
private def c868 : Certificate 15 105 := .bad {1,5,12}
private def c869 : Certificate 15 105 := .split 12 c866 c867 c868
private def c870 : Certificate 15 105 := .bad {3,5,9}
private def c871 : Certificate 15 105 := .bad {3,5,9}
private def c872 : Certificate 15 105 := .split 9 c869 c870 c871
private def c873 : Certificate 15 105 := .bad {3,5,9}
private def c874 : Certificate 15 105 := .bad {1,5,12}
private def c875 : Certificate 15 105 := .bad {1,5,12}
private def c876 : Certificate 15 105 := .bad {6,9,14}
private def c877 : Certificate 15 105 := .leaf 40
private def c878 : Certificate 15 105 := .bad {6,9,14}
private def c879 : Certificate 15 105 := .split 14 c876 c877 c878
private def c880 : Certificate 15 105 := .split 12 c874 c875 c879
private def c881 : Certificate 15 105 := .bad {3,5,9}
private def c882 : Certificate 15 105 := .split 9 c873 c880 c881
private def c883 : Certificate 15 105 := .bad {3,5,9}
private def c884 : Certificate 15 105 := .bad {3,5,9}
private def c885 : Certificate 15 105 := .bad {1,5,12}
private def c886 : Certificate 15 105 := .bad {6,9,14}
private def c887 : Certificate 15 105 := .bad {6,9,14}
private def c888 : Certificate 15 105 := .leaf 19
private def c889 : Certificate 15 105 := .split 14 c886 c887 c888
private def c890 : Certificate 15 105 := .bad {1,5,12}
private def c891 : Certificate 15 105 := .split 12 c885 c889 c890
private def c892 : Certificate 15 105 := .split 9 c883 c884 c891
private def c893 : Certificate 15 105 := .split 5 c872 c882 c892
private def c894 : Certificate 15 105 := .bad {3,4,13}
private def c895 : Certificate 15 105 := .bad {3,4,13}
private def c896 : Certificate 15 105 := .split 13 c893 c894 c895
private def c897 : Certificate 15 105 := .bad {0,4,11}
private def c898 : Certificate 15 105 := .split 11 c862 c896 c897
private def c899 : Certificate 15 105 := .split 4 c842 c861 c898
private def c900 : Certificate 15 105 := .split 3 c753 c823 c899
private def c901 : Certificate 15 105 := .bad {1,2,8}
private def c902 : Certificate 15 105 := .bad {1,2,8}
private def c903 : Certificate 15 105 := .split 8 c900 c901 c902
private def c904 : Certificate 15 105 := .bad {0,2,7}
private def c905 : Certificate 15 105 := .bad {0,2,7}
private def c906 : Certificate 15 105 := .split 7 c903 c904 c905
private def c907 : Certificate 15 105 := .bad {0,2,4}
private def c908 : Certificate 15 105 := .bad {0,2,4}
private def c909 : Certificate 15 105 := .bad {1,2,5}
private def c910 : Certificate 15 105 := .bad {1,2,5}
private def c911 : Certificate 15 105 := .bad {0,2,7}
private def c912 : Certificate 15 105 := .bad {0,2,7}
private def c913 : Certificate 15 105 := .bad {1,2,8}
private def c914 : Certificate 15 105 := .bad {1,2,8}
private def c915 : Certificate 15 105 := .bad {4,5,9}
private def c916 : Certificate 15 105 := .bad {4,5,9}
private def c917 : Certificate 15 105 := .bad {0,2,11}
private def c918 : Certificate 15 105 := .bad {1,2,12}
private def c919 : Certificate 15 105 := .bad {6,7,14}
private def c920 : Certificate 15 105 := .bad {6,7,14}
private def c921 : Certificate 15 105 := .bad {3,4,13}
private def c922 : Certificate 15 105 := .bad {3,4,13}
private def c923 : Certificate 15 105 := .leaf 12
private def c924 : Certificate 15 105 := .split 13 c921 c922 c923
private def c925 : Certificate 15 105 := .bad {3,4,13}
private def c926 : Certificate 15 105 := .leaf 14
private def c927 : Certificate 15 105 := .bad {3,4,13}
private def c928 : Certificate 15 105 := .split 13 c925 c926 c927
private def c929 : Certificate 15 105 := .leaf 13
private def c930 : Certificate 15 105 := .bad {3,4,13}
private def c931 : Certificate 15 105 := .bad {3,4,13}
private def c932 : Certificate 15 105 := .split 13 c929 c930 c931
private def c933 : Certificate 15 105 := .split 3 c924 c928 c932
private def c934 : Certificate 15 105 := .split 14 c919 c920 c933
private def c935 : Certificate 15 105 := .bad {1,2,12}
private def c936 : Certificate 15 105 := .split 12 c918 c934 c935
private def c937 : Certificate 15 105 := .bad {0,2,11}
private def c938 : Certificate 15 105 := .split 11 c917 c936 c937
private def c939 : Certificate 15 105 := .split 9 c915 c916 c938
private def c940 : Certificate 15 105 := .split 8 c913 c914 c939
private def c941 : Certificate 15 105 := .split 7 c911 c912 c940
private def c942 : Certificate 15 105 := .split 5 c909 c910 c941
private def c943 : Certificate 15 105 := .split 4 c907 c908 c942
private def c944 : Certificate 15 105 := .split 2 c683 c906 c943
private def c945 : Certificate 15 105 := .bad {0,1,6}
private def c946 : Certificate 15 105 := .bad {0,1,6}
private def c947 : Certificate 15 105 := .split 6 c944 c945 c946
private def c948 : Certificate 15 105 := .bad {0,1,3}
private def c949 : Certificate 15 105 := .bad {0,1,3}
private def c950 : Certificate 15 105 := .bad {0,1,6}
private def c951 : Certificate 15 105 := .bad {0,1,6}
private def c952 : Certificate 15 105 := .bad {0,2,4}
private def c953 : Certificate 15 105 := .bad {0,2,4}
private def c954 : Certificate 15 105 := .bad {1,2,5}
private def c955 : Certificate 15 105 := .bad {0,2,7}
private def c956 : Certificate 15 105 := .bad {1,2,8}
private def c957 : Certificate 15 105 := .bad {3,5,9}
private def c958 : Certificate 15 105 := .bad {0,2,11}
private def c959 : Certificate 15 105 := .bad {1,2,12}
private def c960 : Certificate 15 105 := .bad {6,7,14}
private def c961 : Certificate 15 105 := .bad {6,7,14}
private def c962 : Certificate 15 105 := .leaf 80
private def c963 : Certificate 15 105 := .split 14 c960 c961 c962
private def c964 : Certificate 15 105 := .bad {3,4,13}
private def c965 : Certificate 15 105 := .bad {3,4,13}
private def c966 : Certificate 15 105 := .split 13 c963 c964 c965
private def c967 : Certificate 15 105 := .bad {1,2,12}
private def c968 : Certificate 15 105 := .split 12 c959 c966 c967
private def c969 : Certificate 15 105 := .bad {0,2,11}
private def c970 : Certificate 15 105 := .split 11 c958 c968 c969
private def c971 : Certificate 15 105 := .bad {3,5,9}
private def c972 : Certificate 15 105 := .split 9 c957 c970 c971
private def c973 : Certificate 15 105 := .bad {1,2,8}
private def c974 : Certificate 15 105 := .split 8 c956 c972 c973
private def c975 : Certificate 15 105 := .bad {0,2,7}
private def c976 : Certificate 15 105 := .split 7 c955 c974 c975
private def c977 : Certificate 15 105 := .bad {1,2,5}
private def c978 : Certificate 15 105 := .split 5 c954 c976 c977
private def c979 : Certificate 15 105 := .split 4 c952 c953 c978
private def c980 : Certificate 15 105 := .bad {1,2,5}
private def c981 : Certificate 15 105 := .bad {1,2,8}
private def c982 : Certificate 15 105 := .bad {3,5,9}
private def c983 : Certificate 15 105 := .bad {1,2,12}
private def c984 : Certificate 15 105 := .bad {1,2,12}
private def c985 : Certificate 15 105 := .bad {6,7,14}
private def c986 : Certificate 15 105 := .bad {3,4,13}
private def c987 : Certificate 15 105 := .leaf 74
private def c988 : Certificate 15 105 := .bad {3,4,13}
private def c989 : Certificate 15 105 := .split 13 c986 c987 c988
private def c990 : Certificate 15 105 := .bad {0,4,11}
private def c991 : Certificate 15 105 := .bad {0,4,11}
private def c992 : Certificate 15 105 := .split 11 c989 c990 c991
private def c993 : Certificate 15 105 := .bad {0,4,11}
private def c994 : Certificate 15 105 := .bad {0,4,11}
private def c995 : Certificate 15 105 := .bad {3,4,13}
private def c996 : Certificate 15 105 := .bad {3,4,13}
private def c997 : Certificate 15 105 := .leaf 101
private def c998 : Certificate 15 105 := .split 13 c995 c996 c997
private def c999 : Certificate 15 105 := .split 11 c993 c994 c998
private def c1000 : Certificate 15 105 := .bad {0,4,11}
private def c1001 : Certificate 15 105 := .leaf 41
private def c1002 : Certificate 15 105 := .bad {3,4,13}
private def c1003 : Certificate 15 105 := .bad {3,4,13}
private def c1004 : Certificate 15 105 := .split 13 c1001 c1002 c1003
private def c1005 : Certificate 15 105 := .bad {0,4,11}
private def c1006 : Certificate 15 105 := .split 11 c1000 c1004 c1005
private def c1007 : Certificate 15 105 := .split 4 c992 c999 c1006
private def c1008 : Certificate 15 105 := .bad {6,7,14}
private def c1009 : Certificate 15 105 := .split 14 c985 c1007 c1008
private def c1010 : Certificate 15 105 := .split 12 c983 c984 c1009
private def c1011 : Certificate 15 105 := .bad {3,5,9}
private def c1012 : Certificate 15 105 := .split 9 c982 c1010 c1011
private def c1013 : Certificate 15 105 := .bad {1,2,8}
private def c1014 : Certificate 15 105 := .split 8 c981 c1012 c1013
private def c1015 : Certificate 15 105 := .bad {0,2,7}
private def c1016 : Certificate 15 105 := .bad {0,2,7}
private def c1017 : Certificate 15 105 := .split 7 c1014 c1015 c1016
private def c1018 : Certificate 15 105 := .bad {1,2,5}
private def c1019 : Certificate 15 105 := .split 5 c980 c1017 c1018
private def c1020 : Certificate 15 105 := .bad {0,2,4}
private def c1021 : Certificate 15 105 := .bad {0,2,4}
private def c1022 : Certificate 15 105 := .bad {0,2,7}
private def c1023 : Certificate 15 105 := .bad {0,2,7}
private def c1024 : Certificate 15 105 := .bad {0,2,11}
private def c1025 : Certificate 15 105 := .leaf 47
private def c1026 : Certificate 15 105 := .bad {3,5,9}
private def c1027 : Certificate 15 105 := .bad {3,5,9}
private def c1028 : Certificate 15 105 := .split 9 c1025 c1026 c1027
private def c1029 : Certificate 15 105 := .bad {1,5,8}
private def c1030 : Certificate 15 105 := .bad {1,5,8}
private def c1031 : Certificate 15 105 := .split 8 c1028 c1029 c1030
private def c1032 : Certificate 15 105 := .bad {1,5,8}
private def c1033 : Certificate 15 105 := .bad {3,5,9}
private def c1034 : Certificate 15 105 := .leaf 26
private def c1035 : Certificate 15 105 := .bad {3,5,9}
private def c1036 : Certificate 15 105 := .split 9 c1033 c1034 c1035
private def c1037 : Certificate 15 105 := .bad {1,5,8}
private def c1038 : Certificate 15 105 := .split 8 c1032 c1036 c1037
private def c1039 : Certificate 15 105 := .bad {1,5,8}
private def c1040 : Certificate 15 105 := .bad {1,5,8}
private def c1041 : Certificate 15 105 := .bad {3,5,9}
private def c1042 : Certificate 15 105 := .bad {3,5,9}
private def c1043 : Certificate 15 105 := .leaf 8
private def c1044 : Certificate 15 105 := .split 9 c1041 c1042 c1043
private def c1045 : Certificate 15 105 := .split 8 c1039 c1040 c1044
private def c1046 : Certificate 15 105 := .split 5 c1031 c1038 c1045
private def c1047 : Certificate 15 105 := .bad {6,7,14}
private def c1048 : Certificate 15 105 := .bad {6,7,14}
private def c1049 : Certificate 15 105 := .split 14 c1046 c1047 c1048
private def c1050 : Certificate 15 105 := .bad {3,4,13}
private def c1051 : Certificate 15 105 := .bad {3,4,13}
private def c1052 : Certificate 15 105 := .split 13 c1049 c1050 c1051
private def c1053 : Certificate 15 105 := .bad {1,2,12}
private def c1054 : Certificate 15 105 := .bad {1,2,12}
private def c1055 : Certificate 15 105 := .split 12 c1052 c1053 c1054
private def c1056 : Certificate 15 105 := .bad {0,2,11}
private def c1057 : Certificate 15 105 := .split 11 c1024 c1055 c1056
private def c1058 : Certificate 15 105 := .split 7 c1022 c1023 c1057
private def c1059 : Certificate 15 105 := .split 4 c1020 c1021 c1058
private def c1060 : Certificate 15 105 := .split 2 c979 c1019 c1059
private def c1061 : Certificate 15 105 := .split 6 c950 c951 c1060
private def c1062 : Certificate 15 105 := .split 3 c948 c949 c1061
private def c1063 : Certificate 15 105 := .split 1 c646 c947 c1062
private def c1064 : Certificate 15 105 := .bad {0,1,3}
private def c1065 : Certificate 15 105 := .bad {0,1,6}
private def c1066 : Certificate 15 105 := .bad {0,2,4}
private def c1067 : Certificate 15 105 := .bad {0,2,7}
private def c1068 : Certificate 15 105 := .bad {0,2,11}
private def c1069 : Certificate 15 105 := .leaf 56
private def c1070 : Certificate 15 105 := .bad {6,8,14}
private def c1071 : Certificate 15 105 := .bad {6,8,14}
private def c1072 : Certificate 15 105 := .split 14 c1069 c1070 c1071
private def c1073 : Certificate 15 105 := .bad {1,8,12}
private def c1074 : Certificate 15 105 := .bad {1,8,12}
private def c1075 : Certificate 15 105 := .split 12 c1072 c1073 c1074
private def c1076 : Certificate 15 105 := .bad {1,8,12}
private def c1077 : Certificate 15 105 := .bad {6,8,14}
private def c1078 : Certificate 15 105 := .bad {6,8,14}
private def c1079 : Certificate 15 105 := .leaf 83
private def c1080 : Certificate 15 105 := .split 14 c1077 c1078 c1079
private def c1081 : Certificate 15 105 := .bad {1,8,12}
private def c1082 : Certificate 15 105 := .split 12 c1076 c1080 c1081
private def c1083 : Certificate 15 105 := .bad {1,8,12}
private def c1084 : Certificate 15 105 := .bad {1,8,12}
private def c1085 : Certificate 15 105 := .bad {6,8,14}
private def c1086 : Certificate 15 105 := .leaf 32
private def c1087 : Certificate 15 105 := .bad {6,8,14}
private def c1088 : Certificate 15 105 := .split 14 c1085 c1086 c1087
private def c1089 : Certificate 15 105 := .split 12 c1083 c1084 c1088
private def c1090 : Certificate 15 105 := .split 8 c1075 c1082 c1089
private def c1091 : Certificate 15 105 := .bad {3,5,13}
private def c1092 : Certificate 15 105 := .bad {3,5,13}
private def c1093 : Certificate 15 105 := .split 13 c1090 c1091 c1092
private def c1094 : Certificate 15 105 := .bad {0,2,11}
private def c1095 : Certificate 15 105 := .split 11 c1068 c1093 c1094
private def c1096 : Certificate 15 105 := .bad {3,4,9}
private def c1097 : Certificate 15 105 := .bad {3,4,9}
private def c1098 : Certificate 15 105 := .split 9 c1095 c1096 c1097
private def c1099 : Certificate 15 105 := .bad {0,2,7}
private def c1100 : Certificate 15 105 := .split 7 c1067 c1098 c1099
private def c1101 : Certificate 15 105 := .bad {1,2,5}
private def c1102 : Certificate 15 105 := .bad {1,2,5}
private def c1103 : Certificate 15 105 := .split 5 c1100 c1101 c1102
private def c1104 : Certificate 15 105 := .bad {0,2,4}
private def c1105 : Certificate 15 105 := .split 4 c1066 c1103 c1104
private def c1106 : Certificate 15 105 := .bad {0,2,4}
private def c1107 : Certificate 15 105 := .bad {1,2,5}
private def c1108 : Certificate 15 105 := .bad {0,2,7}
private def c1109 : Certificate 15 105 := .bad {1,2,8}
private def c1110 : Certificate 15 105 := .bad {1,2,8}
private def c1111 : Certificate 15 105 := .bad {0,2,11}
private def c1112 : Certificate 15 105 := .bad {0,2,11}
private def c1113 : Certificate 15 105 := .bad {1,2,12}
private def c1114 : Certificate 15 105 := .bad {1,2,12}
private def c1115 : Certificate 15 105 := .bad {3,5,13}
private def c1116 : Certificate 15 105 := .bad {3,5,13}
private def c1117 : Certificate 15 105 := .bad {6,8,14}
private def c1118 : Certificate 15 105 := .leaf 94
private def c1119 : Certificate 15 105 := .bad {6,8,14}
private def c1120 : Certificate 15 105 := .split 14 c1117 c1118 c1119
private def c1121 : Certificate 15 105 := .split 13 c1115 c1116 c1120
private def c1122 : Certificate 15 105 := .split 12 c1113 c1114 c1121
private def c1123 : Certificate 15 105 := .split 11 c1111 c1112 c1122
private def c1124 : Certificate 15 105 := .bad {3,4,9}
private def c1125 : Certificate 15 105 := .bad {3,4,9}
private def c1126 : Certificate 15 105 := .split 9 c1123 c1124 c1125
private def c1127 : Certificate 15 105 := .split 8 c1109 c1110 c1126
private def c1128 : Certificate 15 105 := .bad {0,2,7}
private def c1129 : Certificate 15 105 := .split 7 c1108 c1127 c1128
private def c1130 : Certificate 15 105 := .bad {1,2,5}
private def c1131 : Certificate 15 105 := .split 5 c1107 c1129 c1130
private def c1132 : Certificate 15 105 := .bad {0,2,4}
private def c1133 : Certificate 15 105 := .split 4 c1106 c1131 c1132
private def c1134 : Certificate 15 105 := .bad {1,2,5}
private def c1135 : Certificate 15 105 := .bad {1,2,5}
private def c1136 : Certificate 15 105 := .bad {1,2,8}
private def c1137 : Certificate 15 105 := .bad {1,2,8}
private def c1138 : Certificate 15 105 := .bad {1,2,12}
private def c1139 : Certificate 15 105 := .bad {1,2,12}
private def c1140 : Certificate 15 105 := .bad {3,5,13}
private def c1141 : Certificate 15 105 := .bad {6,8,14}
private def c1142 : Certificate 15 105 := .bad {3,4,9}
private def c1143 : Certificate 15 105 := .leaf 60
private def c1144 : Certificate 15 105 := .bad {3,4,9}
private def c1145 : Certificate 15 105 := .split 9 c1142 c1143 c1144
private def c1146 : Certificate 15 105 := .bad {0,4,7}
private def c1147 : Certificate 15 105 := .bad {0,4,7}
private def c1148 : Certificate 15 105 := .split 7 c1145 c1146 c1147
private def c1149 : Certificate 15 105 := .bad {0,4,7}
private def c1150 : Certificate 15 105 := .leaf 21
private def c1151 : Certificate 15 105 := .bad {3,4,9}
private def c1152 : Certificate 15 105 := .bad {3,4,9}
private def c1153 : Certificate 15 105 := .split 9 c1150 c1151 c1152
private def c1154 : Certificate 15 105 := .bad {0,4,7}
private def c1155 : Certificate 15 105 := .split 7 c1149 c1153 c1154
private def c1156 : Certificate 15 105 := .bad {0,4,7}
private def c1157 : Certificate 15 105 := .bad {0,4,7}
private def c1158 : Certificate 15 105 := .bad {3,4,9}
private def c1159 : Certificate 15 105 := .bad {3,4,9}
private def c1160 : Certificate 15 105 := .leaf 9
private def c1161 : Certificate 15 105 := .split 9 c1158 c1159 c1160
private def c1162 : Certificate 15 105 := .split 7 c1156 c1157 c1161
private def c1163 : Certificate 15 105 := .split 4 c1148 c1155 c1162
private def c1164 : Certificate 15 105 := .bad {6,8,14}
private def c1165 : Certificate 15 105 := .split 14 c1141 c1163 c1164
private def c1166 : Certificate 15 105 := .bad {3,5,13}
private def c1167 : Certificate 15 105 := .split 13 c1140 c1165 c1166
private def c1168 : Certificate 15 105 := .split 12 c1138 c1139 c1167
private def c1169 : Certificate 15 105 := .bad {0,2,11}
private def c1170 : Certificate 15 105 := .bad {0,2,11}
private def c1171 : Certificate 15 105 := .split 11 c1168 c1169 c1170
private def c1172 : Certificate 15 105 := .split 8 c1136 c1137 c1171
private def c1173 : Certificate 15 105 := .split 5 c1134 c1135 c1172
private def c1174 : Certificate 15 105 := .split 2 c1105 c1133 c1173
private def c1175 : Certificate 15 105 := .bad {0,1,6}
private def c1176 : Certificate 15 105 := .split 6 c1065 c1174 c1175
private def c1177 : Certificate 15 105 := .bad {0,1,3}
private def c1178 : Certificate 15 105 := .split 3 c1064 c1176 c1177
private def c1179 : Certificate 15 105 := .bad {0,1,3}
private def c1180 : Certificate 15 105 := .bad {0,1,6}
private def c1181 : Certificate 15 105 := .bad {0,2,4}
private def c1182 : Certificate 15 105 := .bad {1,2,5}
private def c1183 : Certificate 15 105 := .bad {1,2,5}
private def c1184 : Certificate 15 105 := .bad {0,2,7}
private def c1185 : Certificate 15 105 := .bad {1,2,8}
private def c1186 : Certificate 15 105 := .bad {0,2,11}
private def c1187 : Certificate 15 105 := .bad {1,2,12}
private def c1188 : Certificate 15 105 := .bad {3,5,13}
private def c1189 : Certificate 15 105 := .bad {6,8,14}
private def c1190 : Certificate 15 105 := .bad {6,8,14}
private def c1191 : Certificate 15 105 := .leaf 79
private def c1192 : Certificate 15 105 := .split 14 c1189 c1190 c1191
private def c1193 : Certificate 15 105 := .bad {3,5,13}
private def c1194 : Certificate 15 105 := .split 13 c1188 c1192 c1193
private def c1195 : Certificate 15 105 := .bad {1,2,12}
private def c1196 : Certificate 15 105 := .split 12 c1187 c1194 c1195
private def c1197 : Certificate 15 105 := .bad {0,2,11}
private def c1198 : Certificate 15 105 := .split 11 c1186 c1196 c1197
private def c1199 : Certificate 15 105 := .bad {3,4,9}
private def c1200 : Certificate 15 105 := .bad {3,4,9}
private def c1201 : Certificate 15 105 := .split 9 c1198 c1199 c1200
private def c1202 : Certificate 15 105 := .bad {1,2,8}
private def c1203 : Certificate 15 105 := .split 8 c1185 c1201 c1202
private def c1204 : Certificate 15 105 := .bad {0,2,7}
private def c1205 : Certificate 15 105 := .split 7 c1184 c1203 c1204
private def c1206 : Certificate 15 105 := .split 5 c1182 c1183 c1205
private def c1207 : Certificate 15 105 := .bad {0,2,4}
private def c1208 : Certificate 15 105 := .split 4 c1181 c1206 c1207
private def c1209 : Certificate 15 105 := .bad {0,2,4}
private def c1210 : Certificate 15 105 := .bad {0,2,7}
private def c1211 : Certificate 15 105 := .bad {0,2,11}
private def c1212 : Certificate 15 105 := .bad {0,2,11}
private def c1213 : Certificate 15 105 := .leaf 59
private def c1214 : Certificate 15 105 := .bad {3,5,13}
private def c1215 : Certificate 15 105 := .bad {3,5,13}
private def c1216 : Certificate 15 105 := .split 13 c1213 c1214 c1215
private def c1217 : Certificate 15 105 := .bad {1,5,12}
private def c1218 : Certificate 15 105 := .bad {1,5,12}
private def c1219 : Certificate 15 105 := .split 12 c1216 c1217 c1218
private def c1220 : Certificate 15 105 := .bad {1,5,12}
private def c1221 : Certificate 15 105 := .bad {1,5,12}
private def c1222 : Certificate 15 105 := .bad {3,5,13}
private def c1223 : Certificate 15 105 := .bad {3,5,13}
private def c1224 : Certificate 15 105 := .leaf 98
private def c1225 : Certificate 15 105 := .split 13 c1222 c1223 c1224
private def c1226 : Certificate 15 105 := .split 12 c1220 c1221 c1225
private def c1227 : Certificate 15 105 := .bad {1,5,12}
private def c1228 : Certificate 15 105 := .bad {3,5,13}
private def c1229 : Certificate 15 105 := .leaf 38
private def c1230 : Certificate 15 105 := .bad {3,5,13}
private def c1231 : Certificate 15 105 := .split 13 c1228 c1229 c1230
private def c1232 : Certificate 15 105 := .bad {1,5,12}
private def c1233 : Certificate 15 105 := .split 12 c1227 c1231 c1232
private def c1234 : Certificate 15 105 := .split 5 c1219 c1226 c1233
private def c1235 : Certificate 15 105 := .bad {6,8,14}
private def c1236 : Certificate 15 105 := .bad {6,8,14}
private def c1237 : Certificate 15 105 := .split 14 c1234 c1235 c1236
private def c1238 : Certificate 15 105 := .split 11 c1211 c1212 c1237
private def c1239 : Certificate 15 105 := .bad {3,4,9}
private def c1240 : Certificate 15 105 := .bad {3,4,9}
private def c1241 : Certificate 15 105 := .split 9 c1238 c1239 c1240
private def c1242 : Certificate 15 105 := .bad {1,2,8}
private def c1243 : Certificate 15 105 := .bad {1,2,8}
private def c1244 : Certificate 15 105 := .split 8 c1241 c1242 c1243
private def c1245 : Certificate 15 105 := .bad {0,2,7}
private def c1246 : Certificate 15 105 := .split 7 c1210 c1244 c1245
private def c1247 : Certificate 15 105 := .bad {0,2,4}
private def c1248 : Certificate 15 105 := .split 4 c1209 c1246 c1247
private def c1249 : Certificate 15 105 := .bad {1,2,5}
private def c1250 : Certificate 15 105 := .bad {1,2,5}
private def c1251 : Certificate 15 105 := .bad {1,2,8}
private def c1252 : Certificate 15 105 := .bad {1,2,8}
private def c1253 : Certificate 15 105 := .bad {1,2,12}
private def c1254 : Certificate 15 105 := .bad {3,5,13}
private def c1255 : Certificate 15 105 := .bad {6,8,14}
private def c1256 : Certificate 15 105 := .bad {3,4,9}
private def c1257 : Certificate 15 105 := .leaf 62
private def c1258 : Certificate 15 105 := .bad {3,4,9}
private def c1259 : Certificate 15 105 := .split 9 c1256 c1257 c1258
private def c1260 : Certificate 15 105 := .bad {0,4,7}
private def c1261 : Certificate 15 105 := .bad {0,4,7}
private def c1262 : Certificate 15 105 := .split 7 c1259 c1260 c1261
private def c1263 : Certificate 15 105 := .bad {0,4,7}
private def c1264 : Certificate 15 105 := .leaf 23
private def c1265 : Certificate 15 105 := .bad {3,4,9}
private def c1266 : Certificate 15 105 := .bad {3,4,9}
private def c1267 : Certificate 15 105 := .split 9 c1264 c1265 c1266
private def c1268 : Certificate 15 105 := .bad {0,4,7}
private def c1269 : Certificate 15 105 := .split 7 c1263 c1267 c1268
private def c1270 : Certificate 15 105 := .bad {0,4,7}
private def c1271 : Certificate 15 105 := .bad {0,4,7}
private def c1272 : Certificate 15 105 := .bad {3,4,9}
private def c1273 : Certificate 15 105 := .bad {3,4,9}
private def c1274 : Certificate 15 105 := .leaf 11
private def c1275 : Certificate 15 105 := .split 9 c1272 c1273 c1274
private def c1276 : Certificate 15 105 := .split 7 c1270 c1271 c1275
private def c1277 : Certificate 15 105 := .split 4 c1262 c1269 c1276
private def c1278 : Certificate 15 105 := .bad {6,8,14}
private def c1279 : Certificate 15 105 := .split 14 c1255 c1277 c1278
private def c1280 : Certificate 15 105 := .bad {3,5,13}
private def c1281 : Certificate 15 105 := .split 13 c1254 c1279 c1280
private def c1282 : Certificate 15 105 := .bad {1,2,12}
private def c1283 : Certificate 15 105 := .split 12 c1253 c1281 c1282
private def c1284 : Certificate 15 105 := .bad {0,2,11}
private def c1285 : Certificate 15 105 := .bad {0,2,11}
private def c1286 : Certificate 15 105 := .split 11 c1283 c1284 c1285
private def c1287 : Certificate 15 105 := .split 8 c1251 c1252 c1286
private def c1288 : Certificate 15 105 := .split 5 c1249 c1250 c1287
private def c1289 : Certificate 15 105 := .split 2 c1208 c1248 c1288
private def c1290 : Certificate 15 105 := .bad {0,1,6}
private def c1291 : Certificate 15 105 := .split 6 c1180 c1289 c1290
private def c1292 : Certificate 15 105 := .bad {0,1,3}
private def c1293 : Certificate 15 105 := .split 3 c1179 c1291 c1292
private def c1294 : Certificate 15 105 := .bad {0,2,4}
private def c1295 : Certificate 15 105 := .bad {1,2,5}
private def c1296 : Certificate 15 105 := .bad {0,2,7}
private def c1297 : Certificate 15 105 := .bad {1,2,8}
private def c1298 : Certificate 15 105 := .bad {0,2,11}
private def c1299 : Certificate 15 105 := .bad {1,2,12}
private def c1300 : Certificate 15 105 := .bad {4,5,13}
private def c1301 : Certificate 15 105 := .bad {4,5,13}
private def c1302 : Certificate 15 105 := .bad {7,8,14}
private def c1303 : Certificate 15 105 := .bad {7,8,14}
private def c1304 : Certificate 15 105 := .bad {3,4,9}
private def c1305 : Certificate 15 105 := .bad {3,4,9}
private def c1306 : Certificate 15 105 := .leaf 87
private def c1307 : Certificate 15 105 := .split 9 c1304 c1305 c1306
private def c1308 : Certificate 15 105 := .bad {0,3,6}
private def c1309 : Certificate 15 105 := .bad {0,3,6}
private def c1310 : Certificate 15 105 := .split 6 c1307 c1308 c1309
private def c1311 : Certificate 15 105 := .bad {0,3,6}
private def c1312 : Certificate 15 105 := .leaf 88
private def c1313 : Certificate 15 105 := .bad {3,4,9}
private def c1314 : Certificate 15 105 := .bad {3,4,9}
private def c1315 : Certificate 15 105 := .split 9 c1312 c1313 c1314
private def c1316 : Certificate 15 105 := .bad {0,3,6}
private def c1317 : Certificate 15 105 := .split 6 c1311 c1315 c1316
private def c1318 : Certificate 15 105 := .bad {0,3,6}
private def c1319 : Certificate 15 105 := .bad {0,3,6}
private def c1320 : Certificate 15 105 := .bad {3,4,9}
private def c1321 : Certificate 15 105 := .leaf 89
private def c1322 : Certificate 15 105 := .bad {3,4,9}
private def c1323 : Certificate 15 105 := .split 9 c1320 c1321 c1322
private def c1324 : Certificate 15 105 := .split 6 c1318 c1319 c1323
private def c1325 : Certificate 15 105 := .split 3 c1310 c1317 c1324
private def c1326 : Certificate 15 105 := .split 14 c1302 c1303 c1325
private def c1327 : Certificate 15 105 := .split 13 c1300 c1301 c1326
private def c1328 : Certificate 15 105 := .bad {1,2,12}
private def c1329 : Certificate 15 105 := .split 12 c1299 c1327 c1328
private def c1330 : Certificate 15 105 := .bad {0,2,11}
private def c1331 : Certificate 15 105 := .split 11 c1298 c1329 c1330
private def c1332 : Certificate 15 105 := .bad {1,2,8}
private def c1333 : Certificate 15 105 := .split 8 c1297 c1331 c1332
private def c1334 : Certificate 15 105 := .bad {0,2,7}
private def c1335 : Certificate 15 105 := .split 7 c1296 c1333 c1334
private def c1336 : Certificate 15 105 := .bad {1,2,5}
private def c1337 : Certificate 15 105 := .split 5 c1295 c1335 c1336
private def c1338 : Certificate 15 105 := .bad {0,2,4}
private def c1339 : Certificate 15 105 := .split 4 c1294 c1337 c1338
private def c1340 : Certificate 15 105 := .bad {0,2,4}
private def c1341 : Certificate 15 105 := .bad {1,2,5}
private def c1342 : Certificate 15 105 := .bad {0,2,7}
private def c1343 : Certificate 15 105 := .bad {1,2,8}
private def c1344 : Certificate 15 105 := .bad {0,2,11}
private def c1345 : Certificate 15 105 := .bad {0,2,11}
private def c1346 : Certificate 15 105 := .bad {1,2,12}
private def c1347 : Certificate 15 105 := .bad {1,2,12}
private def c1348 : Certificate 15 105 := .bad {4,5,13}
private def c1349 : Certificate 15 105 := .bad {4,5,13}
private def c1350 : Certificate 15 105 := .bad {7,8,14}
private def c1351 : Certificate 15 105 := .bad {7,8,14}
private def c1352 : Certificate 15 105 := .bad {3,4,9}
private def c1353 : Certificate 15 105 := .bad {3,4,9}
private def c1354 : Certificate 15 105 := .leaf 102
private def c1355 : Certificate 15 105 := .split 9 c1352 c1353 c1354
private def c1356 : Certificate 15 105 := .bad {0,3,6}
private def c1357 : Certificate 15 105 := .bad {0,3,6}
private def c1358 : Certificate 15 105 := .split 6 c1355 c1356 c1357
private def c1359 : Certificate 15 105 := .bad {0,3,6}
private def c1360 : Certificate 15 105 := .leaf 103
private def c1361 : Certificate 15 105 := .bad {3,4,9}
private def c1362 : Certificate 15 105 := .bad {3,4,9}
private def c1363 : Certificate 15 105 := .split 9 c1360 c1361 c1362
private def c1364 : Certificate 15 105 := .bad {0,3,6}
private def c1365 : Certificate 15 105 := .split 6 c1359 c1363 c1364
private def c1366 : Certificate 15 105 := .bad {0,3,6}
private def c1367 : Certificate 15 105 := .bad {0,3,6}
private def c1368 : Certificate 15 105 := .bad {3,4,9}
private def c1369 : Certificate 15 105 := .leaf 104
private def c1370 : Certificate 15 105 := .bad {3,4,9}
private def c1371 : Certificate 15 105 := .split 9 c1368 c1369 c1370
private def c1372 : Certificate 15 105 := .split 6 c1366 c1367 c1371
private def c1373 : Certificate 15 105 := .split 3 c1358 c1365 c1372
private def c1374 : Certificate 15 105 := .split 14 c1350 c1351 c1373
private def c1375 : Certificate 15 105 := .split 13 c1348 c1349 c1374
private def c1376 : Certificate 15 105 := .split 12 c1346 c1347 c1375
private def c1377 : Certificate 15 105 := .split 11 c1344 c1345 c1376
private def c1378 : Certificate 15 105 := .bad {1,2,8}
private def c1379 : Certificate 15 105 := .split 8 c1343 c1377 c1378
private def c1380 : Certificate 15 105 := .bad {0,2,7}
private def c1381 : Certificate 15 105 := .split 7 c1342 c1379 c1380
private def c1382 : Certificate 15 105 := .bad {1,2,5}
private def c1383 : Certificate 15 105 := .split 5 c1341 c1381 c1382
private def c1384 : Certificate 15 105 := .bad {0,2,4}
private def c1385 : Certificate 15 105 := .split 4 c1340 c1383 c1384
private def c1386 : Certificate 15 105 := .leaf 51
private def c1387 : Certificate 15 105 := .bad {6,9,14}
private def c1388 : Certificate 15 105 := .bad {6,9,14}
private def c1389 : Certificate 15 105 := .split 14 c1386 c1387 c1388
private def c1390 : Certificate 15 105 := .bad {3,9,13}
private def c1391 : Certificate 15 105 := .bad {3,9,13}
private def c1392 : Certificate 15 105 := .split 13 c1389 c1390 c1391
private def c1393 : Certificate 15 105 := .bad {3,9,13}
private def c1394 : Certificate 15 105 := .bad {6,9,14}
private def c1395 : Certificate 15 105 := .leaf 66
private def c1396 : Certificate 15 105 := .bad {6,9,14}
private def c1397 : Certificate 15 105 := .split 14 c1394 c1395 c1396
private def c1398 : Certificate 15 105 := .bad {3,9,13}
private def c1399 : Certificate 15 105 := .split 13 c1393 c1397 c1398
private def c1400 : Certificate 15 105 := .bad {3,9,13}
private def c1401 : Certificate 15 105 := .bad {3,9,13}
private def c1402 : Certificate 15 105 := .bad {6,9,14}
private def c1403 : Certificate 15 105 := .bad {6,9,14}
private def c1404 : Certificate 15 105 := .leaf 27
private def c1405 : Certificate 15 105 := .split 14 c1402 c1403 c1404
private def c1406 : Certificate 15 105 := .split 13 c1400 c1401 c1405
private def c1407 : Certificate 15 105 := .split 9 c1392 c1399 c1406
private def c1408 : Certificate 15 105 := .bad {1,5,8}
private def c1409 : Certificate 15 105 := .bad {1,5,8}
private def c1410 : Certificate 15 105 := .split 8 c1407 c1408 c1409
private def c1411 : Certificate 15 105 := .bad {0,4,7}
private def c1412 : Certificate 15 105 := .bad {0,4,7}
private def c1413 : Certificate 15 105 := .split 7 c1410 c1411 c1412
private def c1414 : Certificate 15 105 := .bad {3,4,5}
private def c1415 : Certificate 15 105 := .bad {3,4,5}
private def c1416 : Certificate 15 105 := .split 5 c1413 c1414 c1415
private def c1417 : Certificate 15 105 := .bad {3,4,5}
private def c1418 : Certificate 15 105 := .bad {0,4,7}
private def c1419 : Certificate 15 105 := .bad {1,5,8}
private def c1420 : Certificate 15 105 := .bad {3,4,9}
private def c1421 : Certificate 15 105 := .bad {3,4,9}
private def c1422 : Certificate 15 105 := .bad {3,4,13}
private def c1423 : Certificate 15 105 := .bad {3,4,13}
private def c1424 : Certificate 15 105 := .bad {6,7,14}
private def c1425 : Certificate 15 105 := .bad {6,7,14}
private def c1426 : Certificate 15 105 := .leaf 42
private def c1427 : Certificate 15 105 := .split 14 c1424 c1425 c1426
private def c1428 : Certificate 15 105 := .split 13 c1422 c1423 c1427
private def c1429 : Certificate 15 105 := .split 9 c1420 c1421 c1428
private def c1430 : Certificate 15 105 := .bad {1,5,8}
private def c1431 : Certificate 15 105 := .split 8 c1419 c1429 c1430
private def c1432 : Certificate 15 105 := .bad {0,4,7}
private def c1433 : Certificate 15 105 := .split 7 c1418 c1431 c1432
private def c1434 : Certificate 15 105 := .bad {3,4,5}
private def c1435 : Certificate 15 105 := .split 5 c1417 c1433 c1434
private def c1436 : Certificate 15 105 := .bad {3,4,5}
private def c1437 : Certificate 15 105 := .bad {3,4,5}
private def c1438 : Certificate 15 105 := .bad {0,4,7}
private def c1439 : Certificate 15 105 := .bad {0,4,7}
private def c1440 : Certificate 15 105 := .bad {1,5,8}
private def c1441 : Certificate 15 105 := .bad {1,5,8}
private def c1442 : Certificate 15 105 := .bad {3,4,9}
private def c1443 : Certificate 15 105 := .bad {3,4,9}
private def c1444 : Certificate 15 105 := .bad {3,4,13}
private def c1445 : Certificate 15 105 := .bad {3,4,13}
private def c1446 : Certificate 15 105 := .bad {6,7,14}
private def c1447 : Certificate 15 105 := .bad {6,7,14}
private def c1448 : Certificate 15 105 := .leaf 3
private def c1449 : Certificate 15 105 := .split 14 c1446 c1447 c1448
private def c1450 : Certificate 15 105 := .split 13 c1444 c1445 c1449
private def c1451 : Certificate 15 105 := .split 9 c1442 c1443 c1450
private def c1452 : Certificate 15 105 := .split 8 c1440 c1441 c1451
private def c1453 : Certificate 15 105 := .split 7 c1438 c1439 c1452
private def c1454 : Certificate 15 105 := .split 5 c1436 c1437 c1453
private def c1455 : Certificate 15 105 := .split 4 c1416 c1435 c1454
private def c1456 : Certificate 15 105 := .bad {0,3,6}
private def c1457 : Certificate 15 105 := .bad {0,3,6}
private def c1458 : Certificate 15 105 := .split 6 c1455 c1456 c1457
private def c1459 : Certificate 15 105 := .bad {0,3,6}
private def c1460 : Certificate 15 105 := .bad {3,4,5}
private def c1461 : Certificate 15 105 := .bad {3,4,5}
private def c1462 : Certificate 15 105 := .bad {1,5,8}
private def c1463 : Certificate 15 105 := .bad {1,5,8}
private def c1464 : Certificate 15 105 := .bad {3,4,9}
private def c1465 : Certificate 15 105 := .bad {3,4,13}
private def c1466 : Certificate 15 105 := .bad {6,7,14}
private def c1467 : Certificate 15 105 := .leaf 61
private def c1468 : Certificate 15 105 := .bad {6,7,14}
private def c1469 : Certificate 15 105 := .split 14 c1466 c1467 c1468
private def c1470 : Certificate 15 105 := .bad {3,4,13}
private def c1471 : Certificate 15 105 := .split 13 c1465 c1469 c1470
private def c1472 : Certificate 15 105 := .bad {3,4,9}
private def c1473 : Certificate 15 105 := .split 9 c1464 c1471 c1472
private def c1474 : Certificate 15 105 := .split 8 c1462 c1463 c1473
private def c1475 : Certificate 15 105 := .bad {0,4,7}
private def c1476 : Certificate 15 105 := .bad {0,4,7}
private def c1477 : Certificate 15 105 := .split 7 c1474 c1475 c1476
private def c1478 : Certificate 15 105 := .split 5 c1460 c1461 c1477
private def c1479 : Certificate 15 105 := .bad {0,4,7}
private def c1480 : Certificate 15 105 := .leaf 50
private def c1481 : Certificate 15 105 := .bad {6,8,14}
private def c1482 : Certificate 15 105 := .bad {6,8,14}
private def c1483 : Certificate 15 105 := .split 14 c1480 c1481 c1482
private def c1484 : Certificate 15 105 := .bad {3,5,13}
private def c1485 : Certificate 15 105 := .bad {3,5,13}
private def c1486 : Certificate 15 105 := .split 13 c1483 c1484 c1485
private def c1487 : Certificate 15 105 := .bad {1,5,8}
private def c1488 : Certificate 15 105 := .bad {1,5,8}
private def c1489 : Certificate 15 105 := .split 8 c1486 c1487 c1488
private def c1490 : Certificate 15 105 := .bad {1,5,8}
private def c1491 : Certificate 15 105 := .bad {3,5,13}
private def c1492 : Certificate 15 105 := .bad {3,5,13}
private def c1493 : Certificate 15 105 := .bad {6,8,14}
private def c1494 : Certificate 15 105 := .bad {6,8,14}
private def c1495 : Certificate 15 105 := .leaf 43
private def c1496 : Certificate 15 105 := .split 14 c1493 c1494 c1495
private def c1497 : Certificate 15 105 := .split 13 c1491 c1492 c1496
private def c1498 : Certificate 15 105 := .bad {1,5,8}
private def c1499 : Certificate 15 105 := .split 8 c1490 c1497 c1498
private def c1500 : Certificate 15 105 := .bad {1,5,8}
private def c1501 : Certificate 15 105 := .bad {1,5,8}
private def c1502 : Certificate 15 105 := .bad {3,5,13}
private def c1503 : Certificate 15 105 := .bad {6,8,14}
private def c1504 : Certificate 15 105 := .leaf 22
private def c1505 : Certificate 15 105 := .bad {6,8,14}
private def c1506 : Certificate 15 105 := .split 14 c1503 c1504 c1505
private def c1507 : Certificate 15 105 := .bad {3,5,13}
private def c1508 : Certificate 15 105 := .split 13 c1502 c1506 c1507
private def c1509 : Certificate 15 105 := .split 8 c1500 c1501 c1508
private def c1510 : Certificate 15 105 := .split 5 c1489 c1499 c1509
private def c1511 : Certificate 15 105 := .bad {3,4,9}
private def c1512 : Certificate 15 105 := .bad {3,4,9}
private def c1513 : Certificate 15 105 := .split 9 c1510 c1511 c1512
private def c1514 : Certificate 15 105 := .bad {0,4,7}
private def c1515 : Certificate 15 105 := .split 7 c1479 c1513 c1514
private def c1516 : Certificate 15 105 := .bad {3,4,5}
private def c1517 : Certificate 15 105 := .bad {3,4,5}
private def c1518 : Certificate 15 105 := .bad {0,4,7}
private def c1519 : Certificate 15 105 := .bad {0,4,7}
private def c1520 : Certificate 15 105 := .bad {1,5,8}
private def c1521 : Certificate 15 105 := .bad {1,5,8}
private def c1522 : Certificate 15 105 := .bad {3,4,9}
private def c1523 : Certificate 15 105 := .bad {3,4,9}
private def c1524 : Certificate 15 105 := .bad {3,4,13}
private def c1525 : Certificate 15 105 := .bad {6,7,14}
private def c1526 : Certificate 15 105 := .leaf 10
private def c1527 : Certificate 15 105 := .bad {6,7,14}
private def c1528 : Certificate 15 105 := .split 14 c1525 c1526 c1527
private def c1529 : Certificate 15 105 := .bad {3,4,13}
private def c1530 : Certificate 15 105 := .split 13 c1524 c1528 c1529
private def c1531 : Certificate 15 105 := .split 9 c1522 c1523 c1530
private def c1532 : Certificate 15 105 := .split 8 c1520 c1521 c1531
private def c1533 : Certificate 15 105 := .split 7 c1518 c1519 c1532
private def c1534 : Certificate 15 105 := .split 5 c1516 c1517 c1533
private def c1535 : Certificate 15 105 := .split 4 c1478 c1515 c1534
private def c1536 : Certificate 15 105 := .bad {0,3,6}
private def c1537 : Certificate 15 105 := .split 6 c1459 c1535 c1536
private def c1538 : Certificate 15 105 := .bad {0,3,6}
private def c1539 : Certificate 15 105 := .bad {0,3,6}
private def c1540 : Certificate 15 105 := .bad {3,4,5}
private def c1541 : Certificate 15 105 := .bad {1,5,8}
private def c1542 : Certificate 15 105 := .bad {3,4,9}
private def c1543 : Certificate 15 105 := .bad {3,4,13}
private def c1544 : Certificate 15 105 := .bad {6,7,14}
private def c1545 : Certificate 15 105 := .leaf 65
private def c1546 : Certificate 15 105 := .bad {6,7,14}
private def c1547 : Certificate 15 105 := .split 14 c1544 c1545 c1546
private def c1548 : Certificate 15 105 := .bad {3,4,13}
private def c1549 : Certificate 15 105 := .split 13 c1543 c1547 c1548
private def c1550 : Certificate 15 105 := .bad {3,4,9}
private def c1551 : Certificate 15 105 := .split 9 c1542 c1549 c1550
private def c1552 : Certificate 15 105 := .bad {1,5,8}
private def c1553 : Certificate 15 105 := .split 8 c1541 c1551 c1552
private def c1554 : Certificate 15 105 := .bad {0,4,7}
private def c1555 : Certificate 15 105 := .bad {0,4,7}
private def c1556 : Certificate 15 105 := .split 7 c1553 c1554 c1555
private def c1557 : Certificate 15 105 := .bad {3,4,5}
private def c1558 : Certificate 15 105 := .split 5 c1540 c1556 c1557
private def c1559 : Certificate 15 105 := .bad {3,4,5}
private def c1560 : Certificate 15 105 := .bad {0,4,7}
private def c1561 : Certificate 15 105 := .bad {1,5,8}
private def c1562 : Certificate 15 105 := .bad {3,4,9}
private def c1563 : Certificate 15 105 := .bad {3,4,13}
private def c1564 : Certificate 15 105 := .bad {3,4,13}
private def c1565 : Certificate 15 105 := .bad {6,7,14}
private def c1566 : Certificate 15 105 := .bad {6,7,14}
private def c1567 : Certificate 15 105 := .leaf 44
private def c1568 : Certificate 15 105 := .split 14 c1565 c1566 c1567
private def c1569 : Certificate 15 105 := .split 13 c1563 c1564 c1568
private def c1570 : Certificate 15 105 := .bad {3,4,9}
private def c1571 : Certificate 15 105 := .split 9 c1562 c1569 c1570
private def c1572 : Certificate 15 105 := .bad {1,5,8}
private def c1573 : Certificate 15 105 := .split 8 c1561 c1571 c1572
private def c1574 : Certificate 15 105 := .bad {0,4,7}
private def c1575 : Certificate 15 105 := .split 7 c1560 c1573 c1574
private def c1576 : Certificate 15 105 := .bad {3,4,5}
private def c1577 : Certificate 15 105 := .split 5 c1559 c1575 c1576
private def c1578 : Certificate 15 105 := .bad {0,4,7}
private def c1579 : Certificate 15 105 := .bad {0,4,7}
private def c1580 : Certificate 15 105 := .leaf 46
private def c1581 : Certificate 15 105 := .bad {3,5,9}
private def c1582 : Certificate 15 105 := .bad {3,5,9}
private def c1583 : Certificate 15 105 := .split 9 c1580 c1581 c1582
private def c1584 : Certificate 15 105 := .bad {1,5,8}
private def c1585 : Certificate 15 105 := .bad {1,5,8}
private def c1586 : Certificate 15 105 := .split 8 c1583 c1584 c1585
private def c1587 : Certificate 15 105 := .bad {1,5,8}
private def c1588 : Certificate 15 105 := .bad {3,5,9}
private def c1589 : Certificate 15 105 := .leaf 25
private def c1590 : Certificate 15 105 := .bad {3,5,9}
private def c1591 : Certificate 15 105 := .split 9 c1588 c1589 c1590
private def c1592 : Certificate 15 105 := .bad {1,5,8}
private def c1593 : Certificate 15 105 := .split 8 c1587 c1591 c1592
private def c1594 : Certificate 15 105 := .bad {1,5,8}
private def c1595 : Certificate 15 105 := .bad {1,5,8}
private def c1596 : Certificate 15 105 := .bad {3,5,9}
private def c1597 : Certificate 15 105 := .bad {3,5,9}
private def c1598 : Certificate 15 105 := .leaf 7
private def c1599 : Certificate 15 105 := .split 9 c1596 c1597 c1598
private def c1600 : Certificate 15 105 := .split 8 c1594 c1595 c1599
private def c1601 : Certificate 15 105 := .split 5 c1586 c1593 c1600
private def c1602 : Certificate 15 105 := .bad {6,7,14}
private def c1603 : Certificate 15 105 := .bad {6,7,14}
private def c1604 : Certificate 15 105 := .split 14 c1601 c1602 c1603
private def c1605 : Certificate 15 105 := .bad {3,4,13}
private def c1606 : Certificate 15 105 := .bad {3,4,13}
private def c1607 : Certificate 15 105 := .split 13 c1604 c1605 c1606
private def c1608 : Certificate 15 105 := .split 7 c1578 c1579 c1607
private def c1609 : Certificate 15 105 := .split 4 c1558 c1577 c1608
private def c1610 : Certificate 15 105 := .split 6 c1538 c1539 c1609
private def c1611 : Certificate 15 105 := .split 3 c1458 c1537 c1610
private def c1612 : Certificate 15 105 := .bad {1,2,12}
private def c1613 : Certificate 15 105 := .bad {1,2,12}
private def c1614 : Certificate 15 105 := .split 12 c1611 c1612 c1613
private def c1615 : Certificate 15 105 := .bad {0,2,11}
private def c1616 : Certificate 15 105 := .bad {0,2,11}
private def c1617 : Certificate 15 105 := .split 11 c1614 c1615 c1616
private def c1618 : Certificate 15 105 := .split 2 c1339 c1385 c1617
private def c1619 : Certificate 15 105 := .split 1 c1178 c1293 c1618
private def c1620 : Certificate 15 105 := .split 0 c531 c1063 c1619

def SixHole10Certificate : Certificate 15 105 := c1620

private def p1620 : Fin 15 → Option (Fin 3) := fun _ => none
private def p531 : Fin 15 → Option (Fin 3) := Function.update p1620 0 (some 0)
private def p300 : Fin 15 → Option (Fin 3) := Function.update p531 1 (some 0)
private def p297 : Fin 15 → Option (Fin 3) := Function.update p300 3 (some 0)
private def p222 : Fin 15 → Option (Fin 3) := Function.update p297 2 (some 0)
private def p219 : Fin 15 → Option (Fin 3) := Function.update p222 4 (some 0)
private def p216 : Fin 15 → Option (Fin 3) := Function.update p219 5 (some 0)
private def p69 : Fin 15 → Option (Fin 3) := Function.update p216 6 (some 0)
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

private def p139 : Fin 15 → Option (Fin 3) := Function.update p216 6 (some 1)
private def p88 : Fin 15 → Option (Fin 3) := Function.update p139 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked88 : checkCertificateUsing sixRows domain allow p88 c88 = true := by
  decide +kernel

private def p119 : Fin 15 → Option (Fin 3) := Function.update p139 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked119 : checkCertificateUsing sixRows domain allow p119 c119 = true := by
  decide +kernel

private def p138 : Fin 15 → Option (Fin 3) := Function.update p139 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked138 : checkCertificateUsing sixRows domain allow p138 c138 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked139 : checkCertificateUsing sixRows domain allow p139 c139 = true := by
  change (checkCertificateUsing sixRows domain allow p88 c88 && checkCertificateUsing sixRows domain allow p119 c119 && checkCertificateUsing sixRows domain allow p138 c138) = true
  simp only [checked88, checked119, checked138] <;> rfl

private def p215 : Fin 15 → Option (Fin 3) := Function.update p216 6 (some 2)
private def p158 : Fin 15 → Option (Fin 3) := Function.update p215 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked158 : checkCertificateUsing sixRows domain allow p158 c158 = true := by
  decide +kernel

private def p177 : Fin 15 → Option (Fin 3) := Function.update p215 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked177 : checkCertificateUsing sixRows domain allow p177 c177 = true := by
  decide +kernel

private def p214 : Fin 15 → Option (Fin 3) := Function.update p215 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked214 : checkCertificateUsing sixRows domain allow p214 c214 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked215 : checkCertificateUsing sixRows domain allow p215 c215 = true := by
  change (checkCertificateUsing sixRows domain allow p158 c158 && checkCertificateUsing sixRows domain allow p177 c177 && checkCertificateUsing sixRows domain allow p214 c214) = true
  simp only [checked158, checked177, checked214] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked216 : checkCertificateUsing sixRows domain allow p216 c216 = true := by
  change (checkCertificateUsing sixRows domain allow p69 c69 && checkCertificateUsing sixRows domain allow p139 c139 && checkCertificateUsing sixRows domain allow p215 c215) = true
  simp only [checked69, checked139, checked215] <;> rfl

private def p217 : Fin 15 → Option (Fin 3) := Function.update p219 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked217 : checkCertificateUsing sixRows domain allow p217 c217 = true := by
  decide +kernel

private def p218 : Fin 15 → Option (Fin 3) := Function.update p219 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked218 : checkCertificateUsing sixRows domain allow p218 c218 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked219 : checkCertificateUsing sixRows domain allow p219 c219 = true := by
  change (checkCertificateUsing sixRows domain allow p216 c216 && checkCertificateUsing sixRows domain allow p217 c217 && checkCertificateUsing sixRows domain allow p218 c218) = true
  simp only [checked216, checked217, checked218] <;> rfl

private def p220 : Fin 15 → Option (Fin 3) := Function.update p222 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked220 : checkCertificateUsing sixRows domain allow p220 c220 = true := by
  decide +kernel

private def p221 : Fin 15 → Option (Fin 3) := Function.update p222 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked221 : checkCertificateUsing sixRows domain allow p221 c221 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked222 : checkCertificateUsing sixRows domain allow p222 c222 = true := by
  change (checkCertificateUsing sixRows domain allow p219 c219 && checkCertificateUsing sixRows domain allow p220 c220 && checkCertificateUsing sixRows domain allow p221 c221) = true
  simp only [checked219, checked220, checked221] <;> rfl

private def p259 : Fin 15 → Option (Fin 3) := Function.update p297 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked259 : checkCertificateUsing sixRows domain allow p259 c259 = true := by
  decide +kernel

private def p296 : Fin 15 → Option (Fin 3) := Function.update p297 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked296 : checkCertificateUsing sixRows domain allow p296 c296 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked297 : checkCertificateUsing sixRows domain allow p297 c297 = true := by
  change (checkCertificateUsing sixRows domain allow p222 c222 && checkCertificateUsing sixRows domain allow p259 c259 && checkCertificateUsing sixRows domain allow p296 c296) = true
  simp only [checked222, checked259, checked296] <;> rfl

private def p298 : Fin 15 → Option (Fin 3) := Function.update p300 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked298 : checkCertificateUsing sixRows domain allow p298 c298 = true := by
  decide +kernel

private def p299 : Fin 15 → Option (Fin 3) := Function.update p300 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked299 : checkCertificateUsing sixRows domain allow p299 c299 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked300 : checkCertificateUsing sixRows domain allow p300 c300 = true := by
  change (checkCertificateUsing sixRows domain allow p297 c297 && checkCertificateUsing sixRows domain allow p298 c298 && checkCertificateUsing sixRows domain allow p299 c299) = true
  simp only [checked297, checked298, checked299] <;> rfl

private def p415 : Fin 15 → Option (Fin 3) := Function.update p531 1 (some 1)
private def p301 : Fin 15 → Option (Fin 3) := Function.update p415 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked301 : checkCertificateUsing sixRows domain allow p301 c301 = true := by
  decide +kernel

private def p413 : Fin 15 → Option (Fin 3) := Function.update p415 3 (some 1)
private def p302 : Fin 15 → Option (Fin 3) := Function.update p413 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked302 : checkCertificateUsing sixRows domain allow p302 c302 = true := by
  decide +kernel

private def p303 : Fin 15 → Option (Fin 3) := Function.update p413 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked303 : checkCertificateUsing sixRows domain allow p303 c303 = true := by
  decide +kernel

private def p412 : Fin 15 → Option (Fin 3) := Function.update p413 6 (some 2)
private def p343 : Fin 15 → Option (Fin 3) := Function.update p412 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked343 : checkCertificateUsing sixRows domain allow p343 c343 = true := by
  decide +kernel

private def p383 : Fin 15 → Option (Fin 3) := Function.update p412 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked383 : checkCertificateUsing sixRows domain allow p383 c383 = true := by
  decide +kernel

private def p411 : Fin 15 → Option (Fin 3) := Function.update p412 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked411 : checkCertificateUsing sixRows domain allow p411 c411 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked412 : checkCertificateUsing sixRows domain allow p412 c412 = true := by
  change (checkCertificateUsing sixRows domain allow p343 c343 && checkCertificateUsing sixRows domain allow p383 c383 && checkCertificateUsing sixRows domain allow p411 c411) = true
  simp only [checked343, checked383, checked411] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked413 : checkCertificateUsing sixRows domain allow p413 c413 = true := by
  change (checkCertificateUsing sixRows domain allow p302 c302 && checkCertificateUsing sixRows domain allow p303 c303 && checkCertificateUsing sixRows domain allow p412 c412) = true
  simp only [checked302, checked303, checked412] <;> rfl

private def p414 : Fin 15 → Option (Fin 3) := Function.update p415 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked414 : checkCertificateUsing sixRows domain allow p414 c414 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked415 : checkCertificateUsing sixRows domain allow p415 c415 = true := by
  change (checkCertificateUsing sixRows domain allow p301 c301 && checkCertificateUsing sixRows domain allow p413 c413 && checkCertificateUsing sixRows domain allow p414 c414) = true
  simp only [checked301, checked413, checked414] <;> rfl

private def p530 : Fin 15 → Option (Fin 3) := Function.update p531 1 (some 2)
private def p416 : Fin 15 → Option (Fin 3) := Function.update p530 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked416 : checkCertificateUsing sixRows domain allow p416 c416 = true := by
  decide +kernel

private def p417 : Fin 15 → Option (Fin 3) := Function.update p530 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked417 : checkCertificateUsing sixRows domain allow p417 c417 = true := by
  decide +kernel

private def p529 : Fin 15 → Option (Fin 3) := Function.update p530 3 (some 2)
private def p418 : Fin 15 → Option (Fin 3) := Function.update p529 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked418 : checkCertificateUsing sixRows domain allow p418 c418 = true := by
  decide +kernel

private def p419 : Fin 15 → Option (Fin 3) := Function.update p529 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked419 : checkCertificateUsing sixRows domain allow p419 c419 = true := by
  decide +kernel

private def p528 : Fin 15 → Option (Fin 3) := Function.update p529 6 (some 2)
private def p459 : Fin 15 → Option (Fin 3) := Function.update p528 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked459 : checkCertificateUsing sixRows domain allow p459 c459 = true := by
  decide +kernel

private def p487 : Fin 15 → Option (Fin 3) := Function.update p528 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked487 : checkCertificateUsing sixRows domain allow p487 c487 = true := by
  decide +kernel

private def p527 : Fin 15 → Option (Fin 3) := Function.update p528 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked527 : checkCertificateUsing sixRows domain allow p527 c527 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked528 : checkCertificateUsing sixRows domain allow p528 c528 = true := by
  change (checkCertificateUsing sixRows domain allow p459 c459 && checkCertificateUsing sixRows domain allow p487 c487 && checkCertificateUsing sixRows domain allow p527 c527) = true
  simp only [checked459, checked487, checked527] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked529 : checkCertificateUsing sixRows domain allow p529 c529 = true := by
  change (checkCertificateUsing sixRows domain allow p418 c418 && checkCertificateUsing sixRows domain allow p419 c419 && checkCertificateUsing sixRows domain allow p528 c528) = true
  simp only [checked418, checked419, checked528] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked530 : checkCertificateUsing sixRows domain allow p530 c530 = true := by
  change (checkCertificateUsing sixRows domain allow p416 c416 && checkCertificateUsing sixRows domain allow p417 c417 && checkCertificateUsing sixRows domain allow p529 c529) = true
  simp only [checked416, checked417, checked529] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked531 : checkCertificateUsing sixRows domain allow p531 c531 = true := by
  change (checkCertificateUsing sixRows domain allow p300 c300 && checkCertificateUsing sixRows domain allow p415 c415 && checkCertificateUsing sixRows domain allow p530 c530) = true
  simp only [checked300, checked415, checked530] <;> rfl

private def p1063 : Fin 15 → Option (Fin 3) := Function.update p1620 0 (some 1)
private def p646 : Fin 15 → Option (Fin 3) := Function.update p1063 1 (some 0)
private def p532 : Fin 15 → Option (Fin 3) := Function.update p646 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked532 : checkCertificateUsing sixRows domain allow p532 c532 = true := by
  decide +kernel

private def p533 : Fin 15 → Option (Fin 3) := Function.update p646 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked533 : checkCertificateUsing sixRows domain allow p533 c533 = true := by
  decide +kernel

private def p645 : Fin 15 → Option (Fin 3) := Function.update p646 3 (some 2)
private def p534 : Fin 15 → Option (Fin 3) := Function.update p645 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked534 : checkCertificateUsing sixRows domain allow p534 c534 = true := by
  decide +kernel

private def p643 : Fin 15 → Option (Fin 3) := Function.update p645 6 (some 1)
private def p574 : Fin 15 → Option (Fin 3) := Function.update p643 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked574 : checkCertificateUsing sixRows domain allow p574 c574 = true := by
  decide +kernel

private def p614 : Fin 15 → Option (Fin 3) := Function.update p643 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked614 : checkCertificateUsing sixRows domain allow p614 c614 = true := by
  decide +kernel

private def p642 : Fin 15 → Option (Fin 3) := Function.update p643 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked642 : checkCertificateUsing sixRows domain allow p642 c642 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked643 : checkCertificateUsing sixRows domain allow p643 c643 = true := by
  change (checkCertificateUsing sixRows domain allow p574 c574 && checkCertificateUsing sixRows domain allow p614 c614 && checkCertificateUsing sixRows domain allow p642 c642) = true
  simp only [checked574, checked614, checked642] <;> rfl

private def p644 : Fin 15 → Option (Fin 3) := Function.update p645 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked644 : checkCertificateUsing sixRows domain allow p644 c644 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked645 : checkCertificateUsing sixRows domain allow p645 c645 = true := by
  change (checkCertificateUsing sixRows domain allow p534 c534 && checkCertificateUsing sixRows domain allow p643 c643 && checkCertificateUsing sixRows domain allow p644 c644) = true
  simp only [checked534, checked643, checked644] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked646 : checkCertificateUsing sixRows domain allow p646 c646 = true := by
  change (checkCertificateUsing sixRows domain allow p532 c532 && checkCertificateUsing sixRows domain allow p533 c533 && checkCertificateUsing sixRows domain allow p645 c645) = true
  simp only [checked532, checked533, checked645] <;> rfl

private def p947 : Fin 15 → Option (Fin 3) := Function.update p1063 1 (some 1)
private def p944 : Fin 15 → Option (Fin 3) := Function.update p947 6 (some 0)
private def p683 : Fin 15 → Option (Fin 3) := Function.update p944 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked683 : checkCertificateUsing sixRows domain allow p683 c683 = true := by
  decide +kernel

private def p906 : Fin 15 → Option (Fin 3) := Function.update p944 2 (some 1)
private def p903 : Fin 15 → Option (Fin 3) := Function.update p906 7 (some 0)
private def p900 : Fin 15 → Option (Fin 3) := Function.update p903 8 (some 0)
private def p753 : Fin 15 → Option (Fin 3) := Function.update p900 3 (some 0)
private def p714 : Fin 15 → Option (Fin 3) := Function.update p753 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked714 : checkCertificateUsing sixRows domain allow p714 c714 = true := by
  decide +kernel

private def p733 : Fin 15 → Option (Fin 3) := Function.update p753 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked733 : checkCertificateUsing sixRows domain allow p733 c733 = true := by
  decide +kernel

private def p752 : Fin 15 → Option (Fin 3) := Function.update p753 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked752 : checkCertificateUsing sixRows domain allow p752 c752 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked753 : checkCertificateUsing sixRows domain allow p753 c753 = true := by
  change (checkCertificateUsing sixRows domain allow p714 c714 && checkCertificateUsing sixRows domain allow p733 c733 && checkCertificateUsing sixRows domain allow p752 c752) = true
  simp only [checked714, checked733, checked752] <;> rfl

private def p823 : Fin 15 → Option (Fin 3) := Function.update p900 3 (some 1)
private def p772 : Fin 15 → Option (Fin 3) := Function.update p823 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked772 : checkCertificateUsing sixRows domain allow p772 c772 = true := by
  decide +kernel

private def p803 : Fin 15 → Option (Fin 3) := Function.update p823 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked803 : checkCertificateUsing sixRows domain allow p803 c803 = true := by
  decide +kernel

private def p822 : Fin 15 → Option (Fin 3) := Function.update p823 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked822 : checkCertificateUsing sixRows domain allow p822 c822 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked823 : checkCertificateUsing sixRows domain allow p823 c823 = true := by
  change (checkCertificateUsing sixRows domain allow p772 c772 && checkCertificateUsing sixRows domain allow p803 c803 && checkCertificateUsing sixRows domain allow p822 c822) = true
  simp only [checked772, checked803, checked822] <;> rfl

private def p899 : Fin 15 → Option (Fin 3) := Function.update p900 3 (some 2)
private def p842 : Fin 15 → Option (Fin 3) := Function.update p899 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked842 : checkCertificateUsing sixRows domain allow p842 c842 = true := by
  decide +kernel

private def p861 : Fin 15 → Option (Fin 3) := Function.update p899 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked861 : checkCertificateUsing sixRows domain allow p861 c861 = true := by
  decide +kernel

private def p898 : Fin 15 → Option (Fin 3) := Function.update p899 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked898 : checkCertificateUsing sixRows domain allow p898 c898 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked899 : checkCertificateUsing sixRows domain allow p899 c899 = true := by
  change (checkCertificateUsing sixRows domain allow p842 c842 && checkCertificateUsing sixRows domain allow p861 c861 && checkCertificateUsing sixRows domain allow p898 c898) = true
  simp only [checked842, checked861, checked898] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked900 : checkCertificateUsing sixRows domain allow p900 c900 = true := by
  change (checkCertificateUsing sixRows domain allow p753 c753 && checkCertificateUsing sixRows domain allow p823 c823 && checkCertificateUsing sixRows domain allow p899 c899) = true
  simp only [checked753, checked823, checked899] <;> rfl

private def p901 : Fin 15 → Option (Fin 3) := Function.update p903 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked901 : checkCertificateUsing sixRows domain allow p901 c901 = true := by
  decide +kernel

private def p902 : Fin 15 → Option (Fin 3) := Function.update p903 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked902 : checkCertificateUsing sixRows domain allow p902 c902 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked903 : checkCertificateUsing sixRows domain allow p903 c903 = true := by
  change (checkCertificateUsing sixRows domain allow p900 c900 && checkCertificateUsing sixRows domain allow p901 c901 && checkCertificateUsing sixRows domain allow p902 c902) = true
  simp only [checked900, checked901, checked902] <;> rfl

private def p904 : Fin 15 → Option (Fin 3) := Function.update p906 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked904 : checkCertificateUsing sixRows domain allow p904 c904 = true := by
  decide +kernel

private def p905 : Fin 15 → Option (Fin 3) := Function.update p906 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked905 : checkCertificateUsing sixRows domain allow p905 c905 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked906 : checkCertificateUsing sixRows domain allow p906 c906 = true := by
  change (checkCertificateUsing sixRows domain allow p903 c903 && checkCertificateUsing sixRows domain allow p904 c904 && checkCertificateUsing sixRows domain allow p905 c905) = true
  simp only [checked903, checked904, checked905] <;> rfl

private def p943 : Fin 15 → Option (Fin 3) := Function.update p944 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked943 : checkCertificateUsing sixRows domain allow p943 c943 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked944 : checkCertificateUsing sixRows domain allow p944 c944 = true := by
  change (checkCertificateUsing sixRows domain allow p683 c683 && checkCertificateUsing sixRows domain allow p906 c906 && checkCertificateUsing sixRows domain allow p943 c943) = true
  simp only [checked683, checked906, checked943] <;> rfl

private def p945 : Fin 15 → Option (Fin 3) := Function.update p947 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked945 : checkCertificateUsing sixRows domain allow p945 c945 = true := by
  decide +kernel

private def p946 : Fin 15 → Option (Fin 3) := Function.update p947 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked946 : checkCertificateUsing sixRows domain allow p946 c946 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked947 : checkCertificateUsing sixRows domain allow p947 c947 = true := by
  change (checkCertificateUsing sixRows domain allow p944 c944 && checkCertificateUsing sixRows domain allow p945 c945 && checkCertificateUsing sixRows domain allow p946 c946) = true
  simp only [checked944, checked945, checked946] <;> rfl

private def p1062 : Fin 15 → Option (Fin 3) := Function.update p1063 1 (some 2)
private def p948 : Fin 15 → Option (Fin 3) := Function.update p1062 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked948 : checkCertificateUsing sixRows domain allow p948 c948 = true := by
  decide +kernel

private def p949 : Fin 15 → Option (Fin 3) := Function.update p1062 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked949 : checkCertificateUsing sixRows domain allow p949 c949 = true := by
  decide +kernel

private def p1061 : Fin 15 → Option (Fin 3) := Function.update p1062 3 (some 2)
private def p950 : Fin 15 → Option (Fin 3) := Function.update p1061 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked950 : checkCertificateUsing sixRows domain allow p950 c950 = true := by
  decide +kernel

private def p951 : Fin 15 → Option (Fin 3) := Function.update p1061 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked951 : checkCertificateUsing sixRows domain allow p951 c951 = true := by
  decide +kernel

private def p1060 : Fin 15 → Option (Fin 3) := Function.update p1061 6 (some 2)
private def p979 : Fin 15 → Option (Fin 3) := Function.update p1060 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked979 : checkCertificateUsing sixRows domain allow p979 c979 = true := by
  decide +kernel

private def p1019 : Fin 15 → Option (Fin 3) := Function.update p1060 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1019 : checkCertificateUsing sixRows domain allow p1019 c1019 = true := by
  decide +kernel

private def p1059 : Fin 15 → Option (Fin 3) := Function.update p1060 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1059 : checkCertificateUsing sixRows domain allow p1059 c1059 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1060 : checkCertificateUsing sixRows domain allow p1060 c1060 = true := by
  change (checkCertificateUsing sixRows domain allow p979 c979 && checkCertificateUsing sixRows domain allow p1019 c1019 && checkCertificateUsing sixRows domain allow p1059 c1059) = true
  simp only [checked979, checked1019, checked1059] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1061 : checkCertificateUsing sixRows domain allow p1061 c1061 = true := by
  change (checkCertificateUsing sixRows domain allow p950 c950 && checkCertificateUsing sixRows domain allow p951 c951 && checkCertificateUsing sixRows domain allow p1060 c1060) = true
  simp only [checked950, checked951, checked1060] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1062 : checkCertificateUsing sixRows domain allow p1062 c1062 = true := by
  change (checkCertificateUsing sixRows domain allow p948 c948 && checkCertificateUsing sixRows domain allow p949 c949 && checkCertificateUsing sixRows domain allow p1061 c1061) = true
  simp only [checked948, checked949, checked1061] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1063 : checkCertificateUsing sixRows domain allow p1063 c1063 = true := by
  change (checkCertificateUsing sixRows domain allow p646 c646 && checkCertificateUsing sixRows domain allow p947 c947 && checkCertificateUsing sixRows domain allow p1062 c1062) = true
  simp only [checked646, checked947, checked1062] <;> rfl

private def p1619 : Fin 15 → Option (Fin 3) := Function.update p1620 0 (some 2)
private def p1178 : Fin 15 → Option (Fin 3) := Function.update p1619 1 (some 0)
private def p1064 : Fin 15 → Option (Fin 3) := Function.update p1178 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1064 : checkCertificateUsing sixRows domain allow p1064 c1064 = true := by
  decide +kernel

private def p1176 : Fin 15 → Option (Fin 3) := Function.update p1178 3 (some 1)
private def p1065 : Fin 15 → Option (Fin 3) := Function.update p1176 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1065 : checkCertificateUsing sixRows domain allow p1065 c1065 = true := by
  decide +kernel

private def p1174 : Fin 15 → Option (Fin 3) := Function.update p1176 6 (some 1)
private def p1105 : Fin 15 → Option (Fin 3) := Function.update p1174 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1105 : checkCertificateUsing sixRows domain allow p1105 c1105 = true := by
  decide +kernel

private def p1133 : Fin 15 → Option (Fin 3) := Function.update p1174 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1133 : checkCertificateUsing sixRows domain allow p1133 c1133 = true := by
  decide +kernel

private def p1173 : Fin 15 → Option (Fin 3) := Function.update p1174 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1173 : checkCertificateUsing sixRows domain allow p1173 c1173 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1174 : checkCertificateUsing sixRows domain allow p1174 c1174 = true := by
  change (checkCertificateUsing sixRows domain allow p1105 c1105 && checkCertificateUsing sixRows domain allow p1133 c1133 && checkCertificateUsing sixRows domain allow p1173 c1173) = true
  simp only [checked1105, checked1133, checked1173] <;> rfl

private def p1175 : Fin 15 → Option (Fin 3) := Function.update p1176 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1175 : checkCertificateUsing sixRows domain allow p1175 c1175 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1176 : checkCertificateUsing sixRows domain allow p1176 c1176 = true := by
  change (checkCertificateUsing sixRows domain allow p1065 c1065 && checkCertificateUsing sixRows domain allow p1174 c1174 && checkCertificateUsing sixRows domain allow p1175 c1175) = true
  simp only [checked1065, checked1174, checked1175] <;> rfl

private def p1177 : Fin 15 → Option (Fin 3) := Function.update p1178 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1177 : checkCertificateUsing sixRows domain allow p1177 c1177 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1178 : checkCertificateUsing sixRows domain allow p1178 c1178 = true := by
  change (checkCertificateUsing sixRows domain allow p1064 c1064 && checkCertificateUsing sixRows domain allow p1176 c1176 && checkCertificateUsing sixRows domain allow p1177 c1177) = true
  simp only [checked1064, checked1176, checked1177] <;> rfl

private def p1293 : Fin 15 → Option (Fin 3) := Function.update p1619 1 (some 1)
private def p1179 : Fin 15 → Option (Fin 3) := Function.update p1293 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1179 : checkCertificateUsing sixRows domain allow p1179 c1179 = true := by
  decide +kernel

private def p1291 : Fin 15 → Option (Fin 3) := Function.update p1293 3 (some 1)
private def p1180 : Fin 15 → Option (Fin 3) := Function.update p1291 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1180 : checkCertificateUsing sixRows domain allow p1180 c1180 = true := by
  decide +kernel

private def p1289 : Fin 15 → Option (Fin 3) := Function.update p1291 6 (some 1)
private def p1208 : Fin 15 → Option (Fin 3) := Function.update p1289 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1208 : checkCertificateUsing sixRows domain allow p1208 c1208 = true := by
  decide +kernel

private def p1248 : Fin 15 → Option (Fin 3) := Function.update p1289 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1248 : checkCertificateUsing sixRows domain allow p1248 c1248 = true := by
  decide +kernel

private def p1288 : Fin 15 → Option (Fin 3) := Function.update p1289 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1288 : checkCertificateUsing sixRows domain allow p1288 c1288 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1289 : checkCertificateUsing sixRows domain allow p1289 c1289 = true := by
  change (checkCertificateUsing sixRows domain allow p1208 c1208 && checkCertificateUsing sixRows domain allow p1248 c1248 && checkCertificateUsing sixRows domain allow p1288 c1288) = true
  simp only [checked1208, checked1248, checked1288] <;> rfl

private def p1290 : Fin 15 → Option (Fin 3) := Function.update p1291 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1290 : checkCertificateUsing sixRows domain allow p1290 c1290 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1291 : checkCertificateUsing sixRows domain allow p1291 c1291 = true := by
  change (checkCertificateUsing sixRows domain allow p1180 c1180 && checkCertificateUsing sixRows domain allow p1289 c1289 && checkCertificateUsing sixRows domain allow p1290 c1290) = true
  simp only [checked1180, checked1289, checked1290] <;> rfl

private def p1292 : Fin 15 → Option (Fin 3) := Function.update p1293 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1292 : checkCertificateUsing sixRows domain allow p1292 c1292 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1293 : checkCertificateUsing sixRows domain allow p1293 c1293 = true := by
  change (checkCertificateUsing sixRows domain allow p1179 c1179 && checkCertificateUsing sixRows domain allow p1291 c1291 && checkCertificateUsing sixRows domain allow p1292 c1292) = true
  simp only [checked1179, checked1291, checked1292] <;> rfl

private def p1618 : Fin 15 → Option (Fin 3) := Function.update p1619 1 (some 2)
private def p1339 : Fin 15 → Option (Fin 3) := Function.update p1618 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1339 : checkCertificateUsing sixRows domain allow p1339 c1339 = true := by
  decide +kernel

private def p1385 : Fin 15 → Option (Fin 3) := Function.update p1618 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1385 : checkCertificateUsing sixRows domain allow p1385 c1385 = true := by
  decide +kernel

private def p1617 : Fin 15 → Option (Fin 3) := Function.update p1618 2 (some 2)
private def p1614 : Fin 15 → Option (Fin 3) := Function.update p1617 11 (some 0)
private def p1611 : Fin 15 → Option (Fin 3) := Function.update p1614 12 (some 0)
private def p1458 : Fin 15 → Option (Fin 3) := Function.update p1611 3 (some 0)
private def p1455 : Fin 15 → Option (Fin 3) := Function.update p1458 6 (some 0)
private def p1416 : Fin 15 → Option (Fin 3) := Function.update p1455 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1416 : checkCertificateUsing sixRows domain allow p1416 c1416 = true := by
  decide +kernel

private def p1435 : Fin 15 → Option (Fin 3) := Function.update p1455 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1435 : checkCertificateUsing sixRows domain allow p1435 c1435 = true := by
  decide +kernel

private def p1454 : Fin 15 → Option (Fin 3) := Function.update p1455 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1454 : checkCertificateUsing sixRows domain allow p1454 c1454 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1455 : checkCertificateUsing sixRows domain allow p1455 c1455 = true := by
  change (checkCertificateUsing sixRows domain allow p1416 c1416 && checkCertificateUsing sixRows domain allow p1435 c1435 && checkCertificateUsing sixRows domain allow p1454 c1454) = true
  simp only [checked1416, checked1435, checked1454] <;> rfl

private def p1456 : Fin 15 → Option (Fin 3) := Function.update p1458 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1456 : checkCertificateUsing sixRows domain allow p1456 c1456 = true := by
  decide +kernel

private def p1457 : Fin 15 → Option (Fin 3) := Function.update p1458 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1457 : checkCertificateUsing sixRows domain allow p1457 c1457 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1458 : checkCertificateUsing sixRows domain allow p1458 c1458 = true := by
  change (checkCertificateUsing sixRows domain allow p1455 c1455 && checkCertificateUsing sixRows domain allow p1456 c1456 && checkCertificateUsing sixRows domain allow p1457 c1457) = true
  simp only [checked1455, checked1456, checked1457] <;> rfl

private def p1537 : Fin 15 → Option (Fin 3) := Function.update p1611 3 (some 1)
private def p1459 : Fin 15 → Option (Fin 3) := Function.update p1537 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1459 : checkCertificateUsing sixRows domain allow p1459 c1459 = true := by
  decide +kernel

private def p1535 : Fin 15 → Option (Fin 3) := Function.update p1537 6 (some 1)
private def p1478 : Fin 15 → Option (Fin 3) := Function.update p1535 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1478 : checkCertificateUsing sixRows domain allow p1478 c1478 = true := by
  decide +kernel

private def p1515 : Fin 15 → Option (Fin 3) := Function.update p1535 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1515 : checkCertificateUsing sixRows domain allow p1515 c1515 = true := by
  decide +kernel

private def p1534 : Fin 15 → Option (Fin 3) := Function.update p1535 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1534 : checkCertificateUsing sixRows domain allow p1534 c1534 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1535 : checkCertificateUsing sixRows domain allow p1535 c1535 = true := by
  change (checkCertificateUsing sixRows domain allow p1478 c1478 && checkCertificateUsing sixRows domain allow p1515 c1515 && checkCertificateUsing sixRows domain allow p1534 c1534) = true
  simp only [checked1478, checked1515, checked1534] <;> rfl

private def p1536 : Fin 15 → Option (Fin 3) := Function.update p1537 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1536 : checkCertificateUsing sixRows domain allow p1536 c1536 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1537 : checkCertificateUsing sixRows domain allow p1537 c1537 = true := by
  change (checkCertificateUsing sixRows domain allow p1459 c1459 && checkCertificateUsing sixRows domain allow p1535 c1535 && checkCertificateUsing sixRows domain allow p1536 c1536) = true
  simp only [checked1459, checked1535, checked1536] <;> rfl

private def p1610 : Fin 15 → Option (Fin 3) := Function.update p1611 3 (some 2)
private def p1538 : Fin 15 → Option (Fin 3) := Function.update p1610 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1538 : checkCertificateUsing sixRows domain allow p1538 c1538 = true := by
  decide +kernel

private def p1539 : Fin 15 → Option (Fin 3) := Function.update p1610 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1539 : checkCertificateUsing sixRows domain allow p1539 c1539 = true := by
  decide +kernel

private def p1609 : Fin 15 → Option (Fin 3) := Function.update p1610 6 (some 2)
private def p1558 : Fin 15 → Option (Fin 3) := Function.update p1609 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1558 : checkCertificateUsing sixRows domain allow p1558 c1558 = true := by
  decide +kernel

private def p1577 : Fin 15 → Option (Fin 3) := Function.update p1609 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1577 : checkCertificateUsing sixRows domain allow p1577 c1577 = true := by
  decide +kernel

private def p1608 : Fin 15 → Option (Fin 3) := Function.update p1609 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1608 : checkCertificateUsing sixRows domain allow p1608 c1608 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1609 : checkCertificateUsing sixRows domain allow p1609 c1609 = true := by
  change (checkCertificateUsing sixRows domain allow p1558 c1558 && checkCertificateUsing sixRows domain allow p1577 c1577 && checkCertificateUsing sixRows domain allow p1608 c1608) = true
  simp only [checked1558, checked1577, checked1608] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1610 : checkCertificateUsing sixRows domain allow p1610 c1610 = true := by
  change (checkCertificateUsing sixRows domain allow p1538 c1538 && checkCertificateUsing sixRows domain allow p1539 c1539 && checkCertificateUsing sixRows domain allow p1609 c1609) = true
  simp only [checked1538, checked1539, checked1609] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1611 : checkCertificateUsing sixRows domain allow p1611 c1611 = true := by
  change (checkCertificateUsing sixRows domain allow p1458 c1458 && checkCertificateUsing sixRows domain allow p1537 c1537 && checkCertificateUsing sixRows domain allow p1610 c1610) = true
  simp only [checked1458, checked1537, checked1610] <;> rfl

private def p1612 : Fin 15 → Option (Fin 3) := Function.update p1614 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1612 : checkCertificateUsing sixRows domain allow p1612 c1612 = true := by
  decide +kernel

private def p1613 : Fin 15 → Option (Fin 3) := Function.update p1614 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1613 : checkCertificateUsing sixRows domain allow p1613 c1613 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1614 : checkCertificateUsing sixRows domain allow p1614 c1614 = true := by
  change (checkCertificateUsing sixRows domain allow p1611 c1611 && checkCertificateUsing sixRows domain allow p1612 c1612 && checkCertificateUsing sixRows domain allow p1613 c1613) = true
  simp only [checked1611, checked1612, checked1613] <;> rfl

private def p1615 : Fin 15 → Option (Fin 3) := Function.update p1617 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1615 : checkCertificateUsing sixRows domain allow p1615 c1615 = true := by
  decide +kernel

private def p1616 : Fin 15 → Option (Fin 3) := Function.update p1617 11 (some 2)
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
  change (checkCertificateUsing sixRows domain allow p1339 c1339 && checkCertificateUsing sixRows domain allow p1385 c1385 && checkCertificateUsing sixRows domain allow p1617 c1617) = true
  simp only [checked1339, checked1385, checked1617] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1619 : checkCertificateUsing sixRows domain allow p1619 c1619 = true := by
  change (checkCertificateUsing sixRows domain allow p1178 c1178 && checkCertificateUsing sixRows domain allow p1293 c1293 && checkCertificateUsing sixRows domain allow p1618 c1618) = true
  simp only [checked1178, checked1293, checked1618] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1620 : checkCertificateUsing sixRows domain allow p1620 c1620 = true := by
  change (checkCertificateUsing sixRows domain allow p531 c531 && checkCertificateUsing sixRows domain allow p1063 c1063 && checkCertificateUsing sixRows domain allow p1619 c1619) = true
  simp only [checked531, checked1063, checked1619] <;> rfl

theorem SixHole10_checked :
    checkCertificate sixRows {0,1,2,3,4,5,6,7,8,9,11,12,13,14} SixHole10Constraints
      (fun _ => none) SixHole10Certificate = true := by
  rw [SixHole10Constraints, checkCertificate_triples]
  exact checked1620

end LinearQuartets
