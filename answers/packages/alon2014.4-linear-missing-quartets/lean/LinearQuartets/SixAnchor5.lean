module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {2,4,5,7,8,9,11,12,13,14}
@[expose] def SixAnchor5Constraints : Finset (Finset (Fin 15)) := triples ({2,4,5,7,8,9,11,12,13,14} : Finset (Fin 15))
private def allow (S : Finset (Fin 15)) : Bool := decide (S ⊆ domain ∧ S.card = 3)

private def c0 : Certificate 15 105 := .leaf 52
private def c1 : Certificate 15 105 := .bad {7,9,14}
private def c2 : Certificate 15 105 := .bad {7,9,14}
private def c3 : Certificate 15 105 := .split 14 c0 c1 c2
private def c4 : Certificate 15 105 := .bad {4,9,13}
private def c5 : Certificate 15 105 := .bad {4,9,13}
private def c6 : Certificate 15 105 := .split 13 c3 c4 c5
private def c7 : Certificate 15 105 := .bad {4,9,13}
private def c8 : Certificate 15 105 := .bad {7,9,14}
private def c9 : Certificate 15 105 := .leaf 67
private def c10 : Certificate 15 105 := .bad {7,9,14}
private def c11 : Certificate 15 105 := .split 14 c8 c9 c10
private def c12 : Certificate 15 105 := .bad {4,9,13}
private def c13 : Certificate 15 105 := .split 13 c7 c11 c12
private def c14 : Certificate 15 105 := .bad {4,9,13}
private def c15 : Certificate 15 105 := .bad {4,9,13}
private def c16 : Certificate 15 105 := .bad {7,9,14}
private def c17 : Certificate 15 105 := .bad {7,9,14}
private def c18 : Certificate 15 105 := .leaf 28
private def c19 : Certificate 15 105 := .split 14 c16 c17 c18
private def c20 : Certificate 15 105 := .split 13 c14 c15 c19
private def c21 : Certificate 15 105 := .split 9 c6 c13 c20
private def c22 : Certificate 15 105 := .bad {2,8,12}
private def c23 : Certificate 15 105 := .bad {2,8,12}
private def c24 : Certificate 15 105 := .split 12 c21 c22 c23
private def c25 : Certificate 15 105 := .bad {7,8,9}
private def c26 : Certificate 15 105 := .bad {2,8,12}
private def c27 : Certificate 15 105 := .bad {4,9,13}
private def c28 : Certificate 15 105 := .bad {7,8,14}
private def c29 : Certificate 15 105 := .leaf 70
private def c30 : Certificate 15 105 := .bad {7,8,14}
private def c31 : Certificate 15 105 := .split 14 c28 c29 c30
private def c32 : Certificate 15 105 := .bad {4,9,13}
private def c33 : Certificate 15 105 := .split 13 c27 c31 c32
private def c34 : Certificate 15 105 := .bad {2,8,12}
private def c35 : Certificate 15 105 := .split 12 c26 c33 c34
private def c36 : Certificate 15 105 := .bad {7,8,9}
private def c37 : Certificate 15 105 := .split 9 c25 c35 c36
private def c38 : Certificate 15 105 := .bad {7,8,9}
private def c39 : Certificate 15 105 := .bad {2,8,12}
private def c40 : Certificate 15 105 := .bad {2,8,12}
private def c41 : Certificate 15 105 := .bad {4,9,13}
private def c42 : Certificate 15 105 := .bad {7,8,14}
private def c43 : Certificate 15 105 := .leaf 63
private def c44 : Certificate 15 105 := .bad {7,8,14}
private def c45 : Certificate 15 105 := .split 14 c42 c43 c44
private def c46 : Certificate 15 105 := .bad {4,9,13}
private def c47 : Certificate 15 105 := .split 13 c41 c45 c46
private def c48 : Certificate 15 105 := .split 12 c39 c40 c47
private def c49 : Certificate 15 105 := .bad {7,8,9}
private def c50 : Certificate 15 105 := .split 9 c38 c48 c49
private def c51 : Certificate 15 105 := .split 8 c24 c37 c50
private def c52 : Certificate 15 105 := .bad {2,7,11}
private def c53 : Certificate 15 105 := .bad {2,7,11}
private def c54 : Certificate 15 105 := .split 11 c51 c52 c53
private def c55 : Certificate 15 105 := .bad {2,7,11}
private def c56 : Certificate 15 105 := .leaf 55
private def c57 : Certificate 15 105 := .bad {7,8,14}
private def c58 : Certificate 15 105 := .bad {7,8,14}
private def c59 : Certificate 15 105 := .split 14 c56 c57 c58
private def c60 : Certificate 15 105 := .bad {4,9,13}
private def c61 : Certificate 15 105 := .bad {4,9,13}
private def c62 : Certificate 15 105 := .split 13 c59 c60 c61
private def c63 : Certificate 15 105 := .bad {2,8,12}
private def c64 : Certificate 15 105 := .bad {2,8,12}
private def c65 : Certificate 15 105 := .split 12 c62 c63 c64
private def c66 : Certificate 15 105 := .bad {7,8,9}
private def c67 : Certificate 15 105 := .bad {7,8,9}
private def c68 : Certificate 15 105 := .split 9 c65 c66 c67
private def c69 : Certificate 15 105 := .bad {2,8,12}
private def c70 : Certificate 15 105 := .bad {7,8,14}
private def c71 : Certificate 15 105 := .bad {7,8,14}
private def c72 : Certificate 15 105 := .leaf 82
private def c73 : Certificate 15 105 := .bad {4,9,13}
private def c74 : Certificate 15 105 := .bad {4,9,13}
private def c75 : Certificate 15 105 := .split 13 c72 c73 c74
private def c76 : Certificate 15 105 := .bad {4,9,13}
private def c77 : Certificate 15 105 := .leaf 85
private def c78 : Certificate 15 105 := .bad {4,9,13}
private def c79 : Certificate 15 105 := .split 13 c76 c77 c78
private def c80 : Certificate 15 105 := .bad {4,9,13}
private def c81 : Certificate 15 105 := .bad {4,9,13}
private def c82 : Certificate 15 105 := .leaf 78
private def c83 : Certificate 15 105 := .split 13 c80 c81 c82
private def c84 : Certificate 15 105 := .split 9 c75 c79 c83
private def c85 : Certificate 15 105 := .split 14 c70 c71 c84
private def c86 : Certificate 15 105 := .bad {2,8,12}
private def c87 : Certificate 15 105 := .split 12 c69 c85 c86
private def c88 : Certificate 15 105 := .bad {2,8,12}
private def c89 : Certificate 15 105 := .bad {2,8,12}
private def c90 : Certificate 15 105 := .bad {7,8,14}
private def c91 : Certificate 15 105 := .leaf 31
private def c92 : Certificate 15 105 := .bad {7,8,14}
private def c93 : Certificate 15 105 := .split 14 c90 c91 c92
private def c94 : Certificate 15 105 := .bad {4,9,13}
private def c95 : Certificate 15 105 := .bad {4,9,13}
private def c96 : Certificate 15 105 := .split 13 c93 c94 c95
private def c97 : Certificate 15 105 := .split 12 c88 c89 c96
private def c98 : Certificate 15 105 := .bad {7,8,9}
private def c99 : Certificate 15 105 := .bad {7,8,9}
private def c100 : Certificate 15 105 := .split 9 c97 c98 c99
private def c101 : Certificate 15 105 := .split 8 c68 c87 c100
private def c102 : Certificate 15 105 := .bad {2,7,11}
private def c103 : Certificate 15 105 := .split 11 c55 c101 c102
private def c104 : Certificate 15 105 := .bad {2,7,11}
private def c105 : Certificate 15 105 := .bad {2,7,11}
private def c106 : Certificate 15 105 := .leaf 48
private def c107 : Certificate 15 105 := .bad {7,8,14}
private def c108 : Certificate 15 105 := .bad {7,8,14}
private def c109 : Certificate 15 105 := .split 14 c106 c107 c108
private def c110 : Certificate 15 105 := .bad {4,9,13}
private def c111 : Certificate 15 105 := .bad {4,9,13}
private def c112 : Certificate 15 105 := .split 13 c109 c110 c111
private def c113 : Certificate 15 105 := .bad {2,8,12}
private def c114 : Certificate 15 105 := .bad {2,8,12}
private def c115 : Certificate 15 105 := .split 12 c112 c113 c114
private def c116 : Certificate 15 105 := .bad {7,8,9}
private def c117 : Certificate 15 105 := .bad {7,8,9}
private def c118 : Certificate 15 105 := .split 9 c115 c116 c117
private def c119 : Certificate 15 105 := .bad {7,8,9}
private def c120 : Certificate 15 105 := .bad {2,8,12}
private def c121 : Certificate 15 105 := .bad {4,9,13}
private def c122 : Certificate 15 105 := .leaf 34
private def c123 : Certificate 15 105 := .bad {7,8,14}
private def c124 : Certificate 15 105 := .bad {7,8,14}
private def c125 : Certificate 15 105 := .split 14 c122 c123 c124
private def c126 : Certificate 15 105 := .bad {4,9,13}
private def c127 : Certificate 15 105 := .split 13 c121 c125 c126
private def c128 : Certificate 15 105 := .bad {2,8,12}
private def c129 : Certificate 15 105 := .split 12 c120 c127 c128
private def c130 : Certificate 15 105 := .bad {7,8,9}
private def c131 : Certificate 15 105 := .split 9 c119 c129 c130
private def c132 : Certificate 15 105 := .bad {7,8,9}
private def c133 : Certificate 15 105 := .bad {7,8,9}
private def c134 : Certificate 15 105 := .bad {2,8,12}
private def c135 : Certificate 15 105 := .bad {2,8,12}
private def c136 : Certificate 15 105 := .bad {4,9,13}
private def c137 : Certificate 15 105 := .bad {4,9,13}
private def c138 : Certificate 15 105 := .leaf 16
private def c139 : Certificate 15 105 := .leaf 17
private def c140 : Certificate 15 105 := .leaf 15
private def c141 : Certificate 15 105 := .split 14 c138 c139 c140
private def c142 : Certificate 15 105 := .split 13 c136 c137 c141
private def c143 : Certificate 15 105 := .split 12 c134 c135 c142
private def c144 : Certificate 15 105 := .split 9 c132 c133 c143
private def c145 : Certificate 15 105 := .split 8 c118 c131 c144
private def c146 : Certificate 15 105 := .split 11 c104 c105 c145
private def c147 : Certificate 15 105 := .split 7 c54 c103 c146
private def c148 : Certificate 15 105 := .bad {2,5,8}
private def c149 : Certificate 15 105 := .bad {4,5,9}
private def c150 : Certificate 15 105 := .bad {2,5,12}
private def c151 : Certificate 15 105 := .bad {4,5,13}
private def c152 : Certificate 15 105 := .bad {7,8,14}
private def c153 : Certificate 15 105 := .leaf 71
private def c154 : Certificate 15 105 := .bad {7,8,14}
private def c155 : Certificate 15 105 := .split 14 c152 c153 c154
private def c156 : Certificate 15 105 := .bad {2,7,11}
private def c157 : Certificate 15 105 := .bad {2,7,11}
private def c158 : Certificate 15 105 := .split 11 c155 c156 c157
private def c159 : Certificate 15 105 := .bad {2,7,11}
private def c160 : Certificate 15 105 := .bad {7,8,14}
private def c161 : Certificate 15 105 := .bad {7,8,14}
private def c162 : Certificate 15 105 := .leaf 86
private def c163 : Certificate 15 105 := .split 14 c160 c161 c162
private def c164 : Certificate 15 105 := .bad {2,7,11}
private def c165 : Certificate 15 105 := .split 11 c159 c163 c164
private def c166 : Certificate 15 105 := .bad {2,7,11}
private def c167 : Certificate 15 105 := .bad {2,7,11}
private def c168 : Certificate 15 105 := .leaf 35
private def c169 : Certificate 15 105 := .bad {7,8,14}
private def c170 : Certificate 15 105 := .bad {7,8,14}
private def c171 : Certificate 15 105 := .split 14 c168 c169 c170
private def c172 : Certificate 15 105 := .split 11 c166 c167 c171
private def c173 : Certificate 15 105 := .split 7 c158 c165 c172
private def c174 : Certificate 15 105 := .bad {4,5,13}
private def c175 : Certificate 15 105 := .split 13 c151 c173 c174
private def c176 : Certificate 15 105 := .bad {2,5,12}
private def c177 : Certificate 15 105 := .split 12 c150 c175 c176
private def c178 : Certificate 15 105 := .bad {4,5,9}
private def c179 : Certificate 15 105 := .split 9 c149 c177 c178
private def c180 : Certificate 15 105 := .bad {2,5,8}
private def c181 : Certificate 15 105 := .split 8 c148 c179 c180
private def c182 : Certificate 15 105 := .bad {2,5,8}
private def c183 : Certificate 15 105 := .bad {4,5,9}
private def c184 : Certificate 15 105 := .bad {2,5,12}
private def c185 : Certificate 15 105 := .bad {4,5,13}
private def c186 : Certificate 15 105 := .bad {7,8,14}
private def c187 : Certificate 15 105 := .leaf 69
private def c188 : Certificate 15 105 := .bad {7,8,14}
private def c189 : Certificate 15 105 := .split 14 c186 c187 c188
private def c190 : Certificate 15 105 := .bad {2,7,11}
private def c191 : Certificate 15 105 := .bad {2,7,11}
private def c192 : Certificate 15 105 := .split 11 c189 c190 c191
private def c193 : Certificate 15 105 := .bad {2,7,11}
private def c194 : Certificate 15 105 := .bad {7,8,14}
private def c195 : Certificate 15 105 := .bad {7,8,14}
private def c196 : Certificate 15 105 := .leaf 84
private def c197 : Certificate 15 105 := .split 14 c194 c195 c196
private def c198 : Certificate 15 105 := .bad {2,7,11}
private def c199 : Certificate 15 105 := .split 11 c193 c197 c198
private def c200 : Certificate 15 105 := .bad {2,7,11}
private def c201 : Certificate 15 105 := .bad {2,7,11}
private def c202 : Certificate 15 105 := .leaf 33
private def c203 : Certificate 15 105 := .bad {7,8,14}
private def c204 : Certificate 15 105 := .bad {7,8,14}
private def c205 : Certificate 15 105 := .split 14 c202 c203 c204
private def c206 : Certificate 15 105 := .split 11 c200 c201 c205
private def c207 : Certificate 15 105 := .split 7 c192 c199 c206
private def c208 : Certificate 15 105 := .bad {4,5,13}
private def c209 : Certificate 15 105 := .split 13 c185 c207 c208
private def c210 : Certificate 15 105 := .bad {2,5,12}
private def c211 : Certificate 15 105 := .split 12 c184 c209 c210
private def c212 : Certificate 15 105 := .bad {4,5,9}
private def c213 : Certificate 15 105 := .split 9 c183 c211 c212
private def c214 : Certificate 15 105 := .bad {2,5,8}
private def c215 : Certificate 15 105 := .split 8 c182 c213 c214
private def c216 : Certificate 15 105 := .split 5 c147 c181 c215
private def c217 : Certificate 15 105 := .bad {2,4,7}
private def c218 : Certificate 15 105 := .bad {2,4,11}
private def c219 : Certificate 15 105 := .leaf 56
private def c220 : Certificate 15 105 := .bad {7,8,14}
private def c221 : Certificate 15 105 := .bad {7,8,14}
private def c222 : Certificate 15 105 := .split 14 c219 c220 c221
private def c223 : Certificate 15 105 := .bad {2,8,12}
private def c224 : Certificate 15 105 := .bad {2,8,12}
private def c225 : Certificate 15 105 := .split 12 c222 c223 c224
private def c226 : Certificate 15 105 := .bad {2,8,12}
private def c227 : Certificate 15 105 := .bad {7,8,14}
private def c228 : Certificate 15 105 := .bad {7,8,14}
private def c229 : Certificate 15 105 := .leaf 83
private def c230 : Certificate 15 105 := .split 14 c227 c228 c229
private def c231 : Certificate 15 105 := .bad {2,8,12}
private def c232 : Certificate 15 105 := .split 12 c226 c230 c231
private def c233 : Certificate 15 105 := .bad {2,8,12}
private def c234 : Certificate 15 105 := .bad {2,8,12}
private def c235 : Certificate 15 105 := .bad {7,8,14}
private def c236 : Certificate 15 105 := .leaf 32
private def c237 : Certificate 15 105 := .bad {7,8,14}
private def c238 : Certificate 15 105 := .split 14 c235 c236 c237
private def c239 : Certificate 15 105 := .split 12 c233 c234 c238
private def c240 : Certificate 15 105 := .split 8 c225 c232 c239
private def c241 : Certificate 15 105 := .bad {4,5,13}
private def c242 : Certificate 15 105 := .bad {4,5,13}
private def c243 : Certificate 15 105 := .split 13 c240 c241 c242
private def c244 : Certificate 15 105 := .bad {4,5,9}
private def c245 : Certificate 15 105 := .bad {4,5,9}
private def c246 : Certificate 15 105 := .split 9 c243 c244 c245
private def c247 : Certificate 15 105 := .bad {2,5,8}
private def c248 : Certificate 15 105 := .bad {2,5,12}
private def c249 : Certificate 15 105 := .bad {4,5,13}
private def c250 : Certificate 15 105 := .bad {4,5,13}
private def c251 : Certificate 15 105 := .bad {7,8,14}
private def c252 : Certificate 15 105 := .bad {7,8,14}
private def c253 : Certificate 15 105 := .leaf 88
private def c254 : Certificate 15 105 := .leaf 89
private def c255 : Certificate 15 105 := .leaf 87
private def c256 : Certificate 15 105 := .split 9 c253 c254 c255
private def c257 : Certificate 15 105 := .split 14 c251 c252 c256
private def c258 : Certificate 15 105 := .split 13 c249 c250 c257
private def c259 : Certificate 15 105 := .bad {2,5,12}
private def c260 : Certificate 15 105 := .split 12 c248 c258 c259
private def c261 : Certificate 15 105 := .bad {2,5,8}
private def c262 : Certificate 15 105 := .split 8 c247 c260 c261
private def c263 : Certificate 15 105 := .bad {2,5,8}
private def c264 : Certificate 15 105 := .bad {2,5,12}
private def c265 : Certificate 15 105 := .bad {4,5,13}
private def c266 : Certificate 15 105 := .bad {7,8,14}
private def c267 : Certificate 15 105 := .bad {7,8,14}
private def c268 : Certificate 15 105 := .leaf 79
private def c269 : Certificate 15 105 := .split 14 c266 c267 c268
private def c270 : Certificate 15 105 := .bad {4,5,13}
private def c271 : Certificate 15 105 := .split 13 c265 c269 c270
private def c272 : Certificate 15 105 := .bad {2,5,12}
private def c273 : Certificate 15 105 := .split 12 c264 c271 c272
private def c274 : Certificate 15 105 := .bad {4,5,9}
private def c275 : Certificate 15 105 := .bad {4,5,9}
private def c276 : Certificate 15 105 := .split 9 c273 c274 c275
private def c277 : Certificate 15 105 := .bad {2,5,8}
private def c278 : Certificate 15 105 := .split 8 c263 c276 c277
private def c279 : Certificate 15 105 := .split 5 c246 c262 c278
private def c280 : Certificate 15 105 := .bad {2,4,11}
private def c281 : Certificate 15 105 := .split 11 c218 c279 c280
private def c282 : Certificate 15 105 := .bad {2,4,7}
private def c283 : Certificate 15 105 := .split 7 c217 c281 c282
private def c284 : Certificate 15 105 := .bad {2,4,7}
private def c285 : Certificate 15 105 := .bad {2,4,11}
private def c286 : Certificate 15 105 := .leaf 54
private def c287 : Certificate 15 105 := .bad {7,8,14}
private def c288 : Certificate 15 105 := .bad {7,8,14}
private def c289 : Certificate 15 105 := .split 14 c286 c287 c288
private def c290 : Certificate 15 105 := .bad {2,8,12}
private def c291 : Certificate 15 105 := .bad {2,8,12}
private def c292 : Certificate 15 105 := .split 12 c289 c290 c291
private def c293 : Certificate 15 105 := .bad {2,8,12}
private def c294 : Certificate 15 105 := .bad {7,8,14}
private def c295 : Certificate 15 105 := .bad {7,8,14}
private def c296 : Certificate 15 105 := .leaf 81
private def c297 : Certificate 15 105 := .split 14 c294 c295 c296
private def c298 : Certificate 15 105 := .bad {2,8,12}
private def c299 : Certificate 15 105 := .split 12 c293 c297 c298
private def c300 : Certificate 15 105 := .bad {2,8,12}
private def c301 : Certificate 15 105 := .bad {2,8,12}
private def c302 : Certificate 15 105 := .bad {7,8,14}
private def c303 : Certificate 15 105 := .leaf 30
private def c304 : Certificate 15 105 := .bad {7,8,14}
private def c305 : Certificate 15 105 := .split 14 c302 c303 c304
private def c306 : Certificate 15 105 := .split 12 c300 c301 c305
private def c307 : Certificate 15 105 := .split 8 c292 c299 c306
private def c308 : Certificate 15 105 := .bad {4,5,13}
private def c309 : Certificate 15 105 := .bad {4,5,13}
private def c310 : Certificate 15 105 := .split 13 c307 c308 c309
private def c311 : Certificate 15 105 := .bad {4,5,9}
private def c312 : Certificate 15 105 := .bad {4,5,9}
private def c313 : Certificate 15 105 := .split 9 c310 c311 c312
private def c314 : Certificate 15 105 := .bad {2,5,8}
private def c315 : Certificate 15 105 := .bad {4,5,9}
private def c316 : Certificate 15 105 := .bad {2,5,12}
private def c317 : Certificate 15 105 := .bad {7,8,14}
private def c318 : Certificate 15 105 := .bad {7,8,14}
private def c319 : Certificate 15 105 := .leaf 80
private def c320 : Certificate 15 105 := .split 14 c317 c318 c319
private def c321 : Certificate 15 105 := .bad {4,5,13}
private def c322 : Certificate 15 105 := .bad {4,5,13}
private def c323 : Certificate 15 105 := .split 13 c320 c321 c322
private def c324 : Certificate 15 105 := .bad {2,5,12}
private def c325 : Certificate 15 105 := .split 12 c316 c323 c324
private def c326 : Certificate 15 105 := .bad {4,5,9}
private def c327 : Certificate 15 105 := .split 9 c315 c325 c326
private def c328 : Certificate 15 105 := .bad {2,5,8}
private def c329 : Certificate 15 105 := .split 8 c314 c327 c328
private def c330 : Certificate 15 105 := .bad {2,5,8}
private def c331 : Certificate 15 105 := .bad {4,5,9}
private def c332 : Certificate 15 105 := .bad {4,5,9}
private def c333 : Certificate 15 105 := .bad {2,5,12}
private def c334 : Certificate 15 105 := .bad {7,8,14}
private def c335 : Certificate 15 105 := .bad {7,8,14}
private def c336 : Certificate 15 105 := .leaf 76
private def c337 : Certificate 15 105 := .leaf 77
private def c338 : Certificate 15 105 := .leaf 75
private def c339 : Certificate 15 105 := .split 13 c336 c337 c338
private def c340 : Certificate 15 105 := .split 14 c334 c335 c339
private def c341 : Certificate 15 105 := .bad {2,5,12}
private def c342 : Certificate 15 105 := .split 12 c333 c340 c341
private def c343 : Certificate 15 105 := .split 9 c331 c332 c342
private def c344 : Certificate 15 105 := .bad {2,5,8}
private def c345 : Certificate 15 105 := .split 8 c330 c343 c344
private def c346 : Certificate 15 105 := .split 5 c313 c329 c345
private def c347 : Certificate 15 105 := .bad {2,4,11}
private def c348 : Certificate 15 105 := .split 11 c285 c346 c347
private def c349 : Certificate 15 105 := .bad {2,4,7}
private def c350 : Certificate 15 105 := .split 7 c284 c348 c349
private def c351 : Certificate 15 105 := .split 4 c216 c283 c350
private def c352 : Certificate 15 105 := .leaf 53
private def c353 : Certificate 15 105 := .bad {7,9,14}
private def c354 : Certificate 15 105 := .bad {7,9,14}
private def c355 : Certificate 15 105 := .split 14 c352 c353 c354
private def c356 : Certificate 15 105 := .bad {4,9,13}
private def c357 : Certificate 15 105 := .bad {4,9,13}
private def c358 : Certificate 15 105 := .split 13 c355 c356 c357
private def c359 : Certificate 15 105 := .bad {4,9,13}
private def c360 : Certificate 15 105 := .bad {7,9,14}
private def c361 : Certificate 15 105 := .leaf 68
private def c362 : Certificate 15 105 := .bad {7,9,14}
private def c363 : Certificate 15 105 := .split 14 c360 c361 c362
private def c364 : Certificate 15 105 := .bad {4,9,13}
private def c365 : Certificate 15 105 := .split 13 c359 c363 c364
private def c366 : Certificate 15 105 := .bad {4,9,13}
private def c367 : Certificate 15 105 := .bad {4,9,13}
private def c368 : Certificate 15 105 := .bad {7,9,14}
private def c369 : Certificate 15 105 := .bad {7,9,14}
private def c370 : Certificate 15 105 := .leaf 29
private def c371 : Certificate 15 105 := .split 14 c368 c369 c370
private def c372 : Certificate 15 105 := .split 13 c366 c367 c371
private def c373 : Certificate 15 105 := .split 9 c358 c365 c372
private def c374 : Certificate 15 105 := .bad {2,5,12}
private def c375 : Certificate 15 105 := .bad {2,5,12}
private def c376 : Certificate 15 105 := .split 12 c373 c374 c375
private def c377 : Certificate 15 105 := .bad {2,5,8}
private def c378 : Certificate 15 105 := .bad {2,5,8}
private def c379 : Certificate 15 105 := .split 8 c376 c377 c378
private def c380 : Certificate 15 105 := .bad {4,5,9}
private def c381 : Certificate 15 105 := .bad {2,5,12}
private def c382 : Certificate 15 105 := .bad {2,5,12}
private def c383 : Certificate 15 105 := .bad {4,5,13}
private def c384 : Certificate 15 105 := .bad {7,9,14}
private def c385 : Certificate 15 105 := .leaf 73
private def c386 : Certificate 15 105 := .leaf 74
private def c387 : Certificate 15 105 := .leaf 72
private def c388 : Certificate 15 105 := .split 8 c385 c386 c387
private def c389 : Certificate 15 105 := .bad {7,9,14}
private def c390 : Certificate 15 105 := .split 14 c384 c388 c389
private def c391 : Certificate 15 105 := .bad {4,5,13}
private def c392 : Certificate 15 105 := .split 13 c383 c390 c391
private def c393 : Certificate 15 105 := .split 12 c381 c382 c392
private def c394 : Certificate 15 105 := .bad {4,5,9}
private def c395 : Certificate 15 105 := .split 9 c380 c393 c394
private def c396 : Certificate 15 105 := .bad {4,5,9}
private def c397 : Certificate 15 105 := .bad {2,5,12}
private def c398 : Certificate 15 105 := .bad {4,5,13}
private def c399 : Certificate 15 105 := .bad {7,9,14}
private def c400 : Certificate 15 105 := .leaf 64
private def c401 : Certificate 15 105 := .bad {7,9,14}
private def c402 : Certificate 15 105 := .split 14 c399 c400 c401
private def c403 : Certificate 15 105 := .bad {4,5,13}
private def c404 : Certificate 15 105 := .split 13 c398 c402 c403
private def c405 : Certificate 15 105 := .bad {2,5,12}
private def c406 : Certificate 15 105 := .split 12 c397 c404 c405
private def c407 : Certificate 15 105 := .bad {4,5,9}
private def c408 : Certificate 15 105 := .split 9 c396 c406 c407
private def c409 : Certificate 15 105 := .bad {2,5,8}
private def c410 : Certificate 15 105 := .bad {2,5,8}
private def c411 : Certificate 15 105 := .split 8 c408 c409 c410
private def c412 : Certificate 15 105 := .split 5 c379 c395 c411
private def c413 : Certificate 15 105 := .bad {2,4,11}
private def c414 : Certificate 15 105 := .bad {2,4,11}
private def c415 : Certificate 15 105 := .split 11 c412 c413 c414
private def c416 : Certificate 15 105 := .bad {2,4,7}
private def c417 : Certificate 15 105 := .bad {2,4,7}
private def c418 : Certificate 15 105 := .split 7 c415 c416 c417
private def c419 : Certificate 15 105 := .bad {2,4,11}
private def c420 : Certificate 15 105 := .bad {2,4,11}
private def c421 : Certificate 15 105 := .leaf 58
private def c422 : Certificate 15 105 := .leaf 59
private def c423 : Certificate 15 105 := .leaf 57
private def c424 : Certificate 15 105 := .split 7 c421 c422 c423
private def c425 : Certificate 15 105 := .bad {8,9,14}
private def c426 : Certificate 15 105 := .bad {8,9,14}
private def c427 : Certificate 15 105 := .split 14 c424 c425 c426
private def c428 : Certificate 15 105 := .bad {4,5,13}
private def c429 : Certificate 15 105 := .bad {4,5,13}
private def c430 : Certificate 15 105 := .split 13 c427 c428 c429
private def c431 : Certificate 15 105 := .bad {2,5,12}
private def c432 : Certificate 15 105 := .bad {2,5,12}
private def c433 : Certificate 15 105 := .split 12 c430 c431 c432
private def c434 : Certificate 15 105 := .bad {4,5,9}
private def c435 : Certificate 15 105 := .bad {4,5,9}
private def c436 : Certificate 15 105 := .split 9 c433 c434 c435
private def c437 : Certificate 15 105 := .bad {2,5,8}
private def c438 : Certificate 15 105 := .bad {2,5,8}
private def c439 : Certificate 15 105 := .split 8 c436 c437 c438
private def c440 : Certificate 15 105 := .bad {2,5,12}
private def c441 : Certificate 15 105 := .bad {2,5,12}
private def c442 : Certificate 15 105 := .bad {4,5,13}
private def c443 : Certificate 15 105 := .bad {4,5,13}
private def c444 : Certificate 15 105 := .leaf 97
private def c445 : Certificate 15 105 := .bad {7,9,14}
private def c446 : Certificate 15 105 := .bad {7,9,14}
private def c447 : Certificate 15 105 := .split 14 c444 c445 c446
private def c448 : Certificate 15 105 := .bad {7,9,14}
private def c449 : Certificate 15 105 := .leaf 100
private def c450 : Certificate 15 105 := .bad {7,9,14}
private def c451 : Certificate 15 105 := .split 14 c448 c449 c450
private def c452 : Certificate 15 105 := .bad {7,9,14}
private def c453 : Certificate 15 105 := .bad {7,9,14}
private def c454 : Certificate 15 105 := .leaf 93
private def c455 : Certificate 15 105 := .split 14 c452 c453 c454
private def c456 : Certificate 15 105 := .split 9 c447 c451 c455
private def c457 : Certificate 15 105 := .bad {7,8,9}
private def c458 : Certificate 15 105 := .bad {7,8,14}
private def c459 : Certificate 15 105 := .leaf 101
private def c460 : Certificate 15 105 := .bad {7,8,14}
private def c461 : Certificate 15 105 := .split 14 c458 c459 c460
private def c462 : Certificate 15 105 := .bad {7,8,9}
private def c463 : Certificate 15 105 := .split 9 c457 c461 c462
private def c464 : Certificate 15 105 := .bad {7,8,9}
private def c465 : Certificate 15 105 := .bad {7,8,14}
private def c466 : Certificate 15 105 := .leaf 99
private def c467 : Certificate 15 105 := .bad {7,8,14}
private def c468 : Certificate 15 105 := .split 14 c465 c466 c467
private def c469 : Certificate 15 105 := .bad {7,8,9}
private def c470 : Certificate 15 105 := .split 9 c464 c468 c469
private def c471 : Certificate 15 105 := .split 8 c456 c463 c470
private def c472 : Certificate 15 105 := .leaf 98
private def c473 : Certificate 15 105 := .bad {7,8,14}
private def c474 : Certificate 15 105 := .bad {7,8,14}
private def c475 : Certificate 15 105 := .split 14 c472 c473 c474
private def c476 : Certificate 15 105 := .bad {7,8,9}
private def c477 : Certificate 15 105 := .bad {7,8,9}
private def c478 : Certificate 15 105 := .split 9 c475 c476 c477
private def c479 : Certificate 15 105 := .bad {7,8,14}
private def c480 : Certificate 15 105 := .bad {7,8,14}
private def c481 : Certificate 15 105 := .leaf 103
private def c482 : Certificate 15 105 := .leaf 104
private def c483 : Certificate 15 105 := .leaf 102
private def c484 : Certificate 15 105 := .split 9 c481 c482 c483
private def c485 : Certificate 15 105 := .split 14 c479 c480 c484
private def c486 : Certificate 15 105 := .bad {7,8,14}
private def c487 : Certificate 15 105 := .leaf 94
private def c488 : Certificate 15 105 := .bad {7,8,14}
private def c489 : Certificate 15 105 := .split 14 c486 c487 c488
private def c490 : Certificate 15 105 := .bad {7,8,9}
private def c491 : Certificate 15 105 := .bad {7,8,9}
private def c492 : Certificate 15 105 := .split 9 c489 c490 c491
private def c493 : Certificate 15 105 := .split 8 c478 c485 c492
private def c494 : Certificate 15 105 := .leaf 96
private def c495 : Certificate 15 105 := .bad {7,8,14}
private def c496 : Certificate 15 105 := .bad {7,8,14}
private def c497 : Certificate 15 105 := .split 14 c494 c495 c496
private def c498 : Certificate 15 105 := .bad {7,8,9}
private def c499 : Certificate 15 105 := .bad {7,8,9}
private def c500 : Certificate 15 105 := .split 9 c497 c498 c499
private def c501 : Certificate 15 105 := .bad {7,8,9}
private def c502 : Certificate 15 105 := .leaf 95
private def c503 : Certificate 15 105 := .bad {7,8,14}
private def c504 : Certificate 15 105 := .bad {7,8,14}
private def c505 : Certificate 15 105 := .split 14 c502 c503 c504
private def c506 : Certificate 15 105 := .bad {7,8,9}
private def c507 : Certificate 15 105 := .split 9 c501 c505 c506
private def c508 : Certificate 15 105 := .bad {7,8,9}
private def c509 : Certificate 15 105 := .bad {7,8,9}
private def c510 : Certificate 15 105 := .leaf 91
private def c511 : Certificate 15 105 := .leaf 92
private def c512 : Certificate 15 105 := .leaf 90
private def c513 : Certificate 15 105 := .split 14 c510 c511 c512
private def c514 : Certificate 15 105 := .split 9 c508 c509 c513
private def c515 : Certificate 15 105 := .split 8 c500 c507 c514
private def c516 : Certificate 15 105 := .split 7 c471 c493 c515
private def c517 : Certificate 15 105 := .split 13 c442 c443 c516
private def c518 : Certificate 15 105 := .split 12 c440 c441 c517
private def c519 : Certificate 15 105 := .bad {2,5,12}
private def c520 : Certificate 15 105 := .bad {4,5,13}
private def c521 : Certificate 15 105 := .leaf 37
private def c522 : Certificate 15 105 := .leaf 38
private def c523 : Certificate 15 105 := .leaf 36
private def c524 : Certificate 15 105 := .split 7 c521 c522 c523
private def c525 : Certificate 15 105 := .bad {8,9,14}
private def c526 : Certificate 15 105 := .bad {8,9,14}
private def c527 : Certificate 15 105 := .split 14 c524 c525 c526
private def c528 : Certificate 15 105 := .bad {4,5,13}
private def c529 : Certificate 15 105 := .split 13 c520 c527 c528
private def c530 : Certificate 15 105 := .bad {2,5,12}
private def c531 : Certificate 15 105 := .split 12 c519 c529 c530
private def c532 : Certificate 15 105 := .bad {4,5,9}
private def c533 : Certificate 15 105 := .bad {4,5,9}
private def c534 : Certificate 15 105 := .split 9 c531 c532 c533
private def c535 : Certificate 15 105 := .bad {2,5,8}
private def c536 : Certificate 15 105 := .bad {2,5,8}
private def c537 : Certificate 15 105 := .split 8 c534 c535 c536
private def c538 : Certificate 15 105 := .split 5 c439 c518 c537
private def c539 : Certificate 15 105 := .split 11 c419 c420 c538
private def c540 : Certificate 15 105 := .bad {2,4,11}
private def c541 : Certificate 15 105 := .leaf 49
private def c542 : Certificate 15 105 := .bad {7,9,14}
private def c543 : Certificate 15 105 := .bad {7,9,14}
private def c544 : Certificate 15 105 := .split 14 c541 c542 c543
private def c545 : Certificate 15 105 := .bad {4,5,13}
private def c546 : Certificate 15 105 := .bad {4,5,13}
private def c547 : Certificate 15 105 := .split 13 c544 c545 c546
private def c548 : Certificate 15 105 := .bad {2,5,12}
private def c549 : Certificate 15 105 := .bad {2,5,12}
private def c550 : Certificate 15 105 := .split 12 c547 c548 c549
private def c551 : Certificate 15 105 := .bad {4,5,9}
private def c552 : Certificate 15 105 := .bad {4,5,9}
private def c553 : Certificate 15 105 := .split 9 c550 c551 c552
private def c554 : Certificate 15 105 := .bad {2,5,8}
private def c555 : Certificate 15 105 := .bad {2,5,8}
private def c556 : Certificate 15 105 := .split 8 c553 c554 c555
private def c557 : Certificate 15 105 := .bad {4,5,9}
private def c558 : Certificate 15 105 := .bad {2,5,12}
private def c559 : Certificate 15 105 := .bad {2,5,12}
private def c560 : Certificate 15 105 := .bad {7,9,14}
private def c561 : Certificate 15 105 := .leaf 40
private def c562 : Certificate 15 105 := .leaf 41
private def c563 : Certificate 15 105 := .leaf 39
private def c564 : Certificate 15 105 := .split 8 c561 c562 c563
private def c565 : Certificate 15 105 := .bad {7,9,14}
private def c566 : Certificate 15 105 := .split 14 c560 c564 c565
private def c567 : Certificate 15 105 := .bad {4,5,13}
private def c568 : Certificate 15 105 := .bad {4,5,13}
private def c569 : Certificate 15 105 := .split 13 c566 c567 c568
private def c570 : Certificate 15 105 := .split 12 c558 c559 c569
private def c571 : Certificate 15 105 := .bad {4,5,9}
private def c572 : Certificate 15 105 := .split 9 c557 c570 c571
private def c573 : Certificate 15 105 := .bad {4,5,9}
private def c574 : Certificate 15 105 := .bad {4,5,9}
private def c575 : Certificate 15 105 := .bad {2,5,12}
private def c576 : Certificate 15 105 := .bad {7,9,14}
private def c577 : Certificate 15 105 := .bad {7,9,14}
private def c578 : Certificate 15 105 := .leaf 19
private def c579 : Certificate 15 105 := .leaf 20
private def c580 : Certificate 15 105 := .leaf 18
private def c581 : Certificate 15 105 := .split 13 c578 c579 c580
private def c582 : Certificate 15 105 := .split 14 c576 c577 c581
private def c583 : Certificate 15 105 := .bad {2,5,12}
private def c584 : Certificate 15 105 := .split 12 c575 c582 c583
private def c585 : Certificate 15 105 := .split 9 c573 c574 c584
private def c586 : Certificate 15 105 := .bad {2,5,8}
private def c587 : Certificate 15 105 := .bad {2,5,8}
private def c588 : Certificate 15 105 := .split 8 c585 c586 c587
private def c589 : Certificate 15 105 := .split 5 c556 c572 c588
private def c590 : Certificate 15 105 := .bad {2,4,11}
private def c591 : Certificate 15 105 := .split 11 c540 c589 c590
private def c592 : Certificate 15 105 := .bad {2,4,7}
private def c593 : Certificate 15 105 := .bad {2,4,7}
private def c594 : Certificate 15 105 := .split 7 c591 c592 c593
private def c595 : Certificate 15 105 := .split 4 c418 c539 c594
private def c596 : Certificate 15 105 := .leaf 51
private def c597 : Certificate 15 105 := .bad {7,9,14}
private def c598 : Certificate 15 105 := .bad {7,9,14}
private def c599 : Certificate 15 105 := .split 14 c596 c597 c598
private def c600 : Certificate 15 105 := .bad {4,9,13}
private def c601 : Certificate 15 105 := .bad {4,9,13}
private def c602 : Certificate 15 105 := .split 13 c599 c600 c601
private def c603 : Certificate 15 105 := .bad {4,9,13}
private def c604 : Certificate 15 105 := .bad {7,9,14}
private def c605 : Certificate 15 105 := .leaf 66
private def c606 : Certificate 15 105 := .bad {7,9,14}
private def c607 : Certificate 15 105 := .split 14 c604 c605 c606
private def c608 : Certificate 15 105 := .bad {4,9,13}
private def c609 : Certificate 15 105 := .split 13 c603 c607 c608
private def c610 : Certificate 15 105 := .bad {4,9,13}
private def c611 : Certificate 15 105 := .bad {4,9,13}
private def c612 : Certificate 15 105 := .bad {7,9,14}
private def c613 : Certificate 15 105 := .bad {7,9,14}
private def c614 : Certificate 15 105 := .leaf 27
private def c615 : Certificate 15 105 := .split 14 c612 c613 c614
private def c616 : Certificate 15 105 := .split 13 c610 c611 c615
private def c617 : Certificate 15 105 := .split 9 c602 c609 c616
private def c618 : Certificate 15 105 := .bad {2,5,12}
private def c619 : Certificate 15 105 := .bad {2,5,12}
private def c620 : Certificate 15 105 := .split 12 c617 c618 c619
private def c621 : Certificate 15 105 := .bad {2,5,8}
private def c622 : Certificate 15 105 := .bad {2,5,8}
private def c623 : Certificate 15 105 := .split 8 c620 c621 c622
private def c624 : Certificate 15 105 := .bad {2,5,8}
private def c625 : Certificate 15 105 := .bad {4,5,9}
private def c626 : Certificate 15 105 := .bad {4,5,13}
private def c627 : Certificate 15 105 := .bad {7,8,14}
private def c628 : Certificate 15 105 := .leaf 65
private def c629 : Certificate 15 105 := .bad {7,8,14}
private def c630 : Certificate 15 105 := .split 14 c627 c628 c629
private def c631 : Certificate 15 105 := .bad {4,5,13}
private def c632 : Certificate 15 105 := .split 13 c626 c630 c631
private def c633 : Certificate 15 105 := .bad {2,5,12}
private def c634 : Certificate 15 105 := .bad {2,5,12}
private def c635 : Certificate 15 105 := .split 12 c632 c633 c634
private def c636 : Certificate 15 105 := .bad {4,5,9}
private def c637 : Certificate 15 105 := .split 9 c625 c635 c636
private def c638 : Certificate 15 105 := .bad {2,5,8}
private def c639 : Certificate 15 105 := .split 8 c624 c637 c638
private def c640 : Certificate 15 105 := .bad {2,5,8}
private def c641 : Certificate 15 105 := .bad {2,5,8}
private def c642 : Certificate 15 105 := .bad {4,5,9}
private def c643 : Certificate 15 105 := .bad {4,5,13}
private def c644 : Certificate 15 105 := .bad {7,8,14}
private def c645 : Certificate 15 105 := .leaf 61
private def c646 : Certificate 15 105 := .leaf 62
private def c647 : Certificate 15 105 := .leaf 60
private def c648 : Certificate 15 105 := .split 12 c645 c646 c647
private def c649 : Certificate 15 105 := .bad {7,8,14}
private def c650 : Certificate 15 105 := .split 14 c644 c648 c649
private def c651 : Certificate 15 105 := .bad {4,5,13}
private def c652 : Certificate 15 105 := .split 13 c643 c650 c651
private def c653 : Certificate 15 105 := .bad {4,5,9}
private def c654 : Certificate 15 105 := .split 9 c642 c652 c653
private def c655 : Certificate 15 105 := .split 8 c640 c641 c654
private def c656 : Certificate 15 105 := .split 5 c623 c639 c655
private def c657 : Certificate 15 105 := .bad {2,4,11}
private def c658 : Certificate 15 105 := .bad {2,4,11}
private def c659 : Certificate 15 105 := .split 11 c656 c657 c658
private def c660 : Certificate 15 105 := .bad {2,4,7}
private def c661 : Certificate 15 105 := .bad {2,4,7}
private def c662 : Certificate 15 105 := .split 7 c659 c660 c661
private def c663 : Certificate 15 105 := .bad {2,4,7}
private def c664 : Certificate 15 105 := .leaf 50
private def c665 : Certificate 15 105 := .bad {7,8,14}
private def c666 : Certificate 15 105 := .bad {7,8,14}
private def c667 : Certificate 15 105 := .split 14 c664 c665 c666
private def c668 : Certificate 15 105 := .bad {4,5,13}
private def c669 : Certificate 15 105 := .bad {4,5,13}
private def c670 : Certificate 15 105 := .split 13 c667 c668 c669
private def c671 : Certificate 15 105 := .bad {2,5,12}
private def c672 : Certificate 15 105 := .bad {2,5,12}
private def c673 : Certificate 15 105 := .split 12 c670 c671 c672
private def c674 : Certificate 15 105 := .bad {4,5,9}
private def c675 : Certificate 15 105 := .bad {4,5,9}
private def c676 : Certificate 15 105 := .split 9 c673 c674 c675
private def c677 : Certificate 15 105 := .bad {2,5,8}
private def c678 : Certificate 15 105 := .bad {2,5,8}
private def c679 : Certificate 15 105 := .split 8 c676 c677 c678
private def c680 : Certificate 15 105 := .bad {2,5,8}
private def c681 : Certificate 15 105 := .bad {4,5,13}
private def c682 : Certificate 15 105 := .bad {4,5,13}
private def c683 : Certificate 15 105 := .bad {7,8,14}
private def c684 : Certificate 15 105 := .bad {7,8,14}
private def c685 : Certificate 15 105 := .leaf 43
private def c686 : Certificate 15 105 := .leaf 44
private def c687 : Certificate 15 105 := .leaf 42
private def c688 : Certificate 15 105 := .split 9 c685 c686 c687
private def c689 : Certificate 15 105 := .split 14 c683 c684 c688
private def c690 : Certificate 15 105 := .split 13 c681 c682 c689
private def c691 : Certificate 15 105 := .bad {2,5,12}
private def c692 : Certificate 15 105 := .bad {2,5,12}
private def c693 : Certificate 15 105 := .split 12 c690 c691 c692
private def c694 : Certificate 15 105 := .bad {2,5,8}
private def c695 : Certificate 15 105 := .split 8 c680 c693 c694
private def c696 : Certificate 15 105 := .bad {2,5,8}
private def c697 : Certificate 15 105 := .bad {2,5,8}
private def c698 : Certificate 15 105 := .bad {4,5,13}
private def c699 : Certificate 15 105 := .bad {7,8,14}
private def c700 : Certificate 15 105 := .leaf 22
private def c701 : Certificate 15 105 := .leaf 23
private def c702 : Certificate 15 105 := .leaf 21
private def c703 : Certificate 15 105 := .split 12 c700 c701 c702
private def c704 : Certificate 15 105 := .bad {7,8,14}
private def c705 : Certificate 15 105 := .split 14 c699 c703 c704
private def c706 : Certificate 15 105 := .bad {4,5,13}
private def c707 : Certificate 15 105 := .split 13 c698 c705 c706
private def c708 : Certificate 15 105 := .bad {4,5,9}
private def c709 : Certificate 15 105 := .bad {4,5,9}
private def c710 : Certificate 15 105 := .split 9 c707 c708 c709
private def c711 : Certificate 15 105 := .split 8 c696 c697 c710
private def c712 : Certificate 15 105 := .split 5 c679 c695 c711
private def c713 : Certificate 15 105 := .bad {2,4,11}
private def c714 : Certificate 15 105 := .bad {2,4,11}
private def c715 : Certificate 15 105 := .split 11 c712 c713 c714
private def c716 : Certificate 15 105 := .bad {2,4,7}
private def c717 : Certificate 15 105 := .split 7 c663 c715 c716
private def c718 : Certificate 15 105 := .bad {2,4,7}
private def c719 : Certificate 15 105 := .bad {2,4,7}
private def c720 : Certificate 15 105 := .leaf 46
private def c721 : Certificate 15 105 := .leaf 47
private def c722 : Certificate 15 105 := .leaf 45
private def c723 : Certificate 15 105 := .split 11 c720 c721 c722
private def c724 : Certificate 15 105 := .bad {7,8,14}
private def c725 : Certificate 15 105 := .bad {7,8,14}
private def c726 : Certificate 15 105 := .split 14 c723 c724 c725
private def c727 : Certificate 15 105 := .bad {4,5,13}
private def c728 : Certificate 15 105 := .bad {4,5,13}
private def c729 : Certificate 15 105 := .split 13 c726 c727 c728
private def c730 : Certificate 15 105 := .bad {2,5,12}
private def c731 : Certificate 15 105 := .bad {2,5,12}
private def c732 : Certificate 15 105 := .split 12 c729 c730 c731
private def c733 : Certificate 15 105 := .bad {4,5,9}
private def c734 : Certificate 15 105 := .bad {4,5,9}
private def c735 : Certificate 15 105 := .split 9 c732 c733 c734
private def c736 : Certificate 15 105 := .bad {2,5,8}
private def c737 : Certificate 15 105 := .bad {2,5,8}
private def c738 : Certificate 15 105 := .split 8 c735 c736 c737
private def c739 : Certificate 15 105 := .bad {2,5,8}
private def c740 : Certificate 15 105 := .bad {4,5,9}
private def c741 : Certificate 15 105 := .leaf 25
private def c742 : Certificate 15 105 := .leaf 26
private def c743 : Certificate 15 105 := .leaf 24
private def c744 : Certificate 15 105 := .split 11 c741 c742 c743
private def c745 : Certificate 15 105 := .bad {7,8,14}
private def c746 : Certificate 15 105 := .bad {7,8,14}
private def c747 : Certificate 15 105 := .split 14 c744 c745 c746
private def c748 : Certificate 15 105 := .bad {4,5,13}
private def c749 : Certificate 15 105 := .bad {4,5,13}
private def c750 : Certificate 15 105 := .split 13 c747 c748 c749
private def c751 : Certificate 15 105 := .bad {2,5,12}
private def c752 : Certificate 15 105 := .bad {2,5,12}
private def c753 : Certificate 15 105 := .split 12 c750 c751 c752
private def c754 : Certificate 15 105 := .bad {4,5,9}
private def c755 : Certificate 15 105 := .split 9 c740 c753 c754
private def c756 : Certificate 15 105 := .bad {2,5,8}
private def c757 : Certificate 15 105 := .split 8 c739 c755 c756
private def c758 : Certificate 15 105 := .bad {2,5,8}
private def c759 : Certificate 15 105 := .bad {2,5,8}
private def c760 : Certificate 15 105 := .bad {4,5,9}
private def c761 : Certificate 15 105 := .bad {4,5,9}
private def c762 : Certificate 15 105 := .leaf 7
private def c763 : Certificate 15 105 := .bad {11,13,14}
private def c764 : Certificate 15 105 := .bad {11,13,14}
private def c765 : Certificate 15 105 := .split 14 c762 c763 c764
private def c766 : Certificate 15 105 := .bad {11,13,14}
private def c767 : Certificate 15 105 := .leaf 10
private def c768 : Certificate 15 105 := .bad {11,13,14}
private def c769 : Certificate 15 105 := .split 14 c766 c767 c768
private def c770 : Certificate 15 105 := .bad {11,13,14}
private def c771 : Certificate 15 105 := .bad {11,13,14}
private def c772 : Certificate 15 105 := .leaf 3
private def c773 : Certificate 15 105 := .split 14 c770 c771 c772
private def c774 : Certificate 15 105 := .split 13 c765 c769 c773
private def c775 : Certificate 15 105 := .bad {11,12,13}
private def c776 : Certificate 15 105 := .bad {11,12,14}
private def c777 : Certificate 15 105 := .leaf 11
private def c778 : Certificate 15 105 := .bad {11,12,14}
private def c779 : Certificate 15 105 := .split 14 c776 c777 c778
private def c780 : Certificate 15 105 := .bad {11,12,13}
private def c781 : Certificate 15 105 := .split 13 c775 c779 c780
private def c782 : Certificate 15 105 := .bad {11,12,13}
private def c783 : Certificate 15 105 := .bad {11,12,14}
private def c784 : Certificate 15 105 := .leaf 9
private def c785 : Certificate 15 105 := .bad {11,12,14}
private def c786 : Certificate 15 105 := .split 14 c783 c784 c785
private def c787 : Certificate 15 105 := .bad {11,12,13}
private def c788 : Certificate 15 105 := .split 13 c782 c786 c787
private def c789 : Certificate 15 105 := .split 12 c774 c781 c788
private def c790 : Certificate 15 105 := .leaf 8
private def c791 : Certificate 15 105 := .bad {11,12,14}
private def c792 : Certificate 15 105 := .bad {11,12,14}
private def c793 : Certificate 15 105 := .split 14 c790 c791 c792
private def c794 : Certificate 15 105 := .bad {11,12,13}
private def c795 : Certificate 15 105 := .bad {11,12,13}
private def c796 : Certificate 15 105 := .split 13 c793 c794 c795
private def c797 : Certificate 15 105 := .bad {11,12,14}
private def c798 : Certificate 15 105 := .bad {11,12,14}
private def c799 : Certificate 15 105 := .leaf 13
private def c800 : Certificate 15 105 := .leaf 14
private def c801 : Certificate 15 105 := .leaf 12
private def c802 : Certificate 15 105 := .split 13 c799 c800 c801
private def c803 : Certificate 15 105 := .split 14 c797 c798 c802
private def c804 : Certificate 15 105 := .bad {11,12,14}
private def c805 : Certificate 15 105 := .leaf 4
private def c806 : Certificate 15 105 := .bad {11,12,14}
private def c807 : Certificate 15 105 := .split 14 c804 c805 c806
private def c808 : Certificate 15 105 := .bad {11,12,13}
private def c809 : Certificate 15 105 := .bad {11,12,13}
private def c810 : Certificate 15 105 := .split 13 c807 c808 c809
private def c811 : Certificate 15 105 := .split 12 c796 c803 c810
private def c812 : Certificate 15 105 := .leaf 6
private def c813 : Certificate 15 105 := .bad {11,12,14}
private def c814 : Certificate 15 105 := .bad {11,12,14}
private def c815 : Certificate 15 105 := .split 14 c812 c813 c814
private def c816 : Certificate 15 105 := .bad {11,12,13}
private def c817 : Certificate 15 105 := .bad {11,12,13}
private def c818 : Certificate 15 105 := .split 13 c815 c816 c817
private def c819 : Certificate 15 105 := .bad {11,12,13}
private def c820 : Certificate 15 105 := .leaf 5
private def c821 : Certificate 15 105 := .bad {11,12,14}
private def c822 : Certificate 15 105 := .bad {11,12,14}
private def c823 : Certificate 15 105 := .split 14 c820 c821 c822
private def c824 : Certificate 15 105 := .bad {11,12,13}
private def c825 : Certificate 15 105 := .split 13 c819 c823 c824
private def c826 : Certificate 15 105 := .bad {11,12,13}
private def c827 : Certificate 15 105 := .bad {11,12,13}
private def c828 : Certificate 15 105 := .leaf 1
private def c829 : Certificate 15 105 := .leaf 2
private def c830 : Certificate 15 105 := .leaf 0
private def c831 : Certificate 15 105 := .split 14 c828 c829 c830
private def c832 : Certificate 15 105 := .split 13 c826 c827 c831
private def c833 : Certificate 15 105 := .split 12 c818 c825 c832
private def c834 : Certificate 15 105 := .split 11 c789 c811 c833
private def c835 : Certificate 15 105 := .split 9 c760 c761 c834
private def c836 : Certificate 15 105 := .split 8 c758 c759 c835
private def c837 : Certificate 15 105 := .split 5 c738 c757 c836
private def c838 : Certificate 15 105 := .split 7 c718 c719 c837
private def c839 : Certificate 15 105 := .split 4 c662 c717 c838
private def c840 : Certificate 15 105 := .split 2 c351 c595 c839

def SixAnchor5Certificate : Certificate 15 105 := c840

private def p840 : Fin 15 → Option (Fin 3) := fun _ => none
private def p351 : Fin 15 → Option (Fin 3) := Function.update p840 2 (some 0)
private def p216 : Fin 15 → Option (Fin 3) := Function.update p351 4 (some 0)
private def p147 : Fin 15 → Option (Fin 3) := Function.update p216 5 (some 0)
private def p54 : Fin 15 → Option (Fin 3) := Function.update p147 7 (some 0)
private def p51 : Fin 15 → Option (Fin 3) := Function.update p54 11 (some 0)
private def p24 : Fin 15 → Option (Fin 3) := Function.update p51 8 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkCertificateUsing sixRows domain allow p24 c24 = true := by
  decide +kernel

private def p37 : Fin 15 → Option (Fin 3) := Function.update p51 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkCertificateUsing sixRows domain allow p37 c37 = true := by
  decide +kernel

private def p50 : Fin 15 → Option (Fin 3) := Function.update p51 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkCertificateUsing sixRows domain allow p50 c50 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkCertificateUsing sixRows domain allow p51 c51 = true := by
  change (checkCertificateUsing sixRows domain allow p24 c24 && checkCertificateUsing sixRows domain allow p37 c37 && checkCertificateUsing sixRows domain allow p50 c50) = true
  simp only [checked24, checked37, checked50] <;> rfl

private def p52 : Fin 15 → Option (Fin 3) := Function.update p54 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked52 : checkCertificateUsing sixRows domain allow p52 c52 = true := by
  decide +kernel

private def p53 : Fin 15 → Option (Fin 3) := Function.update p54 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkCertificateUsing sixRows domain allow p53 c53 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkCertificateUsing sixRows domain allow p54 c54 = true := by
  change (checkCertificateUsing sixRows domain allow p51 c51 && checkCertificateUsing sixRows domain allow p52 c52 && checkCertificateUsing sixRows domain allow p53 c53) = true
  simp only [checked51, checked52, checked53] <;> rfl

private def p103 : Fin 15 → Option (Fin 3) := Function.update p147 7 (some 1)
private def p55 : Fin 15 → Option (Fin 3) := Function.update p103 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkCertificateUsing sixRows domain allow p55 c55 = true := by
  decide +kernel

private def p101 : Fin 15 → Option (Fin 3) := Function.update p103 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked101 : checkCertificateUsing sixRows domain allow p101 c101 = true := by
  decide +kernel

private def p102 : Fin 15 → Option (Fin 3) := Function.update p103 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked102 : checkCertificateUsing sixRows domain allow p102 c102 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked103 : checkCertificateUsing sixRows domain allow p103 c103 = true := by
  change (checkCertificateUsing sixRows domain allow p55 c55 && checkCertificateUsing sixRows domain allow p101 c101 && checkCertificateUsing sixRows domain allow p102 c102) = true
  simp only [checked55, checked101, checked102] <;> rfl

private def p146 : Fin 15 → Option (Fin 3) := Function.update p147 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked146 : checkCertificateUsing sixRows domain allow p146 c146 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked147 : checkCertificateUsing sixRows domain allow p147 c147 = true := by
  change (checkCertificateUsing sixRows domain allow p54 c54 && checkCertificateUsing sixRows domain allow p103 c103 && checkCertificateUsing sixRows domain allow p146 c146) = true
  simp only [checked54, checked103, checked146] <;> rfl

private def p181 : Fin 15 → Option (Fin 3) := Function.update p216 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked181 : checkCertificateUsing sixRows domain allow p181 c181 = true := by
  decide +kernel

private def p215 : Fin 15 → Option (Fin 3) := Function.update p216 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked215 : checkCertificateUsing sixRows domain allow p215 c215 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked216 : checkCertificateUsing sixRows domain allow p216 c216 = true := by
  change (checkCertificateUsing sixRows domain allow p147 c147 && checkCertificateUsing sixRows domain allow p181 c181 && checkCertificateUsing sixRows domain allow p215 c215) = true
  simp only [checked147, checked181, checked215] <;> rfl

private def p283 : Fin 15 → Option (Fin 3) := Function.update p351 4 (some 1)
private def p217 : Fin 15 → Option (Fin 3) := Function.update p283 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked217 : checkCertificateUsing sixRows domain allow p217 c217 = true := by
  decide +kernel

private def p281 : Fin 15 → Option (Fin 3) := Function.update p283 7 (some 1)
private def p218 : Fin 15 → Option (Fin 3) := Function.update p281 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked218 : checkCertificateUsing sixRows domain allow p218 c218 = true := by
  decide +kernel

private def p279 : Fin 15 → Option (Fin 3) := Function.update p281 11 (some 1)
private def p246 : Fin 15 → Option (Fin 3) := Function.update p279 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked246 : checkCertificateUsing sixRows domain allow p246 c246 = true := by
  decide +kernel

private def p262 : Fin 15 → Option (Fin 3) := Function.update p279 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked262 : checkCertificateUsing sixRows domain allow p262 c262 = true := by
  decide +kernel

private def p278 : Fin 15 → Option (Fin 3) := Function.update p279 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked278 : checkCertificateUsing sixRows domain allow p278 c278 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked279 : checkCertificateUsing sixRows domain allow p279 c279 = true := by
  change (checkCertificateUsing sixRows domain allow p246 c246 && checkCertificateUsing sixRows domain allow p262 c262 && checkCertificateUsing sixRows domain allow p278 c278) = true
  simp only [checked246, checked262, checked278] <;> rfl

private def p280 : Fin 15 → Option (Fin 3) := Function.update p281 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked280 : checkCertificateUsing sixRows domain allow p280 c280 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked281 : checkCertificateUsing sixRows domain allow p281 c281 = true := by
  change (checkCertificateUsing sixRows domain allow p218 c218 && checkCertificateUsing sixRows domain allow p279 c279 && checkCertificateUsing sixRows domain allow p280 c280) = true
  simp only [checked218, checked279, checked280] <;> rfl

private def p282 : Fin 15 → Option (Fin 3) := Function.update p283 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked282 : checkCertificateUsing sixRows domain allow p282 c282 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked283 : checkCertificateUsing sixRows domain allow p283 c283 = true := by
  change (checkCertificateUsing sixRows domain allow p217 c217 && checkCertificateUsing sixRows domain allow p281 c281 && checkCertificateUsing sixRows domain allow p282 c282) = true
  simp only [checked217, checked281, checked282] <;> rfl

private def p350 : Fin 15 → Option (Fin 3) := Function.update p351 4 (some 2)
private def p284 : Fin 15 → Option (Fin 3) := Function.update p350 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked284 : checkCertificateUsing sixRows domain allow p284 c284 = true := by
  decide +kernel

private def p348 : Fin 15 → Option (Fin 3) := Function.update p350 7 (some 1)
private def p285 : Fin 15 → Option (Fin 3) := Function.update p348 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked285 : checkCertificateUsing sixRows domain allow p285 c285 = true := by
  decide +kernel

private def p346 : Fin 15 → Option (Fin 3) := Function.update p348 11 (some 1)
private def p313 : Fin 15 → Option (Fin 3) := Function.update p346 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked313 : checkCertificateUsing sixRows domain allow p313 c313 = true := by
  decide +kernel

private def p329 : Fin 15 → Option (Fin 3) := Function.update p346 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked329 : checkCertificateUsing sixRows domain allow p329 c329 = true := by
  decide +kernel

private def p345 : Fin 15 → Option (Fin 3) := Function.update p346 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked345 : checkCertificateUsing sixRows domain allow p345 c345 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked346 : checkCertificateUsing sixRows domain allow p346 c346 = true := by
  change (checkCertificateUsing sixRows domain allow p313 c313 && checkCertificateUsing sixRows domain allow p329 c329 && checkCertificateUsing sixRows domain allow p345 c345) = true
  simp only [checked313, checked329, checked345] <;> rfl

private def p347 : Fin 15 → Option (Fin 3) := Function.update p348 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked347 : checkCertificateUsing sixRows domain allow p347 c347 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked348 : checkCertificateUsing sixRows domain allow p348 c348 = true := by
  change (checkCertificateUsing sixRows domain allow p285 c285 && checkCertificateUsing sixRows domain allow p346 c346 && checkCertificateUsing sixRows domain allow p347 c347) = true
  simp only [checked285, checked346, checked347] <;> rfl

private def p349 : Fin 15 → Option (Fin 3) := Function.update p350 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked349 : checkCertificateUsing sixRows domain allow p349 c349 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked350 : checkCertificateUsing sixRows domain allow p350 c350 = true := by
  change (checkCertificateUsing sixRows domain allow p284 c284 && checkCertificateUsing sixRows domain allow p348 c348 && checkCertificateUsing sixRows domain allow p349 c349) = true
  simp only [checked284, checked348, checked349] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked351 : checkCertificateUsing sixRows domain allow p351 c351 = true := by
  change (checkCertificateUsing sixRows domain allow p216 c216 && checkCertificateUsing sixRows domain allow p283 c283 && checkCertificateUsing sixRows domain allow p350 c350) = true
  simp only [checked216, checked283, checked350] <;> rfl

private def p595 : Fin 15 → Option (Fin 3) := Function.update p840 2 (some 1)
private def p418 : Fin 15 → Option (Fin 3) := Function.update p595 4 (some 0)
private def p415 : Fin 15 → Option (Fin 3) := Function.update p418 7 (some 0)
private def p412 : Fin 15 → Option (Fin 3) := Function.update p415 11 (some 0)
private def p379 : Fin 15 → Option (Fin 3) := Function.update p412 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked379 : checkCertificateUsing sixRows domain allow p379 c379 = true := by
  decide +kernel

private def p395 : Fin 15 → Option (Fin 3) := Function.update p412 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked395 : checkCertificateUsing sixRows domain allow p395 c395 = true := by
  decide +kernel

private def p411 : Fin 15 → Option (Fin 3) := Function.update p412 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked411 : checkCertificateUsing sixRows domain allow p411 c411 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked412 : checkCertificateUsing sixRows domain allow p412 c412 = true := by
  change (checkCertificateUsing sixRows domain allow p379 c379 && checkCertificateUsing sixRows domain allow p395 c395 && checkCertificateUsing sixRows domain allow p411 c411) = true
  simp only [checked379, checked395, checked411] <;> rfl

private def p413 : Fin 15 → Option (Fin 3) := Function.update p415 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked413 : checkCertificateUsing sixRows domain allow p413 c413 = true := by
  decide +kernel

private def p414 : Fin 15 → Option (Fin 3) := Function.update p415 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked414 : checkCertificateUsing sixRows domain allow p414 c414 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked415 : checkCertificateUsing sixRows domain allow p415 c415 = true := by
  change (checkCertificateUsing sixRows domain allow p412 c412 && checkCertificateUsing sixRows domain allow p413 c413 && checkCertificateUsing sixRows domain allow p414 c414) = true
  simp only [checked412, checked413, checked414] <;> rfl

private def p416 : Fin 15 → Option (Fin 3) := Function.update p418 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked416 : checkCertificateUsing sixRows domain allow p416 c416 = true := by
  decide +kernel

private def p417 : Fin 15 → Option (Fin 3) := Function.update p418 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked417 : checkCertificateUsing sixRows domain allow p417 c417 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked418 : checkCertificateUsing sixRows domain allow p418 c418 = true := by
  change (checkCertificateUsing sixRows domain allow p415 c415 && checkCertificateUsing sixRows domain allow p416 c416 && checkCertificateUsing sixRows domain allow p417 c417) = true
  simp only [checked415, checked416, checked417] <;> rfl

private def p539 : Fin 15 → Option (Fin 3) := Function.update p595 4 (some 1)
private def p419 : Fin 15 → Option (Fin 3) := Function.update p539 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked419 : checkCertificateUsing sixRows domain allow p419 c419 = true := by
  decide +kernel

private def p420 : Fin 15 → Option (Fin 3) := Function.update p539 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked420 : checkCertificateUsing sixRows domain allow p420 c420 = true := by
  decide +kernel

private def p538 : Fin 15 → Option (Fin 3) := Function.update p539 11 (some 2)
private def p439 : Fin 15 → Option (Fin 3) := Function.update p538 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked439 : checkCertificateUsing sixRows domain allow p439 c439 = true := by
  decide +kernel

private def p518 : Fin 15 → Option (Fin 3) := Function.update p538 5 (some 1)
private def p440 : Fin 15 → Option (Fin 3) := Function.update p518 12 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked440 : checkCertificateUsing sixRows domain allow p440 c440 = true := by
  decide +kernel

private def p441 : Fin 15 → Option (Fin 3) := Function.update p518 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked441 : checkCertificateUsing sixRows domain allow p441 c441 = true := by
  decide +kernel

private def p517 : Fin 15 → Option (Fin 3) := Function.update p518 12 (some 2)
private def p442 : Fin 15 → Option (Fin 3) := Function.update p517 13 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked442 : checkCertificateUsing sixRows domain allow p442 c442 = true := by
  decide +kernel

private def p443 : Fin 15 → Option (Fin 3) := Function.update p517 13 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked443 : checkCertificateUsing sixRows domain allow p443 c443 = true := by
  decide +kernel

private def p516 : Fin 15 → Option (Fin 3) := Function.update p517 13 (some 2)
private def p471 : Fin 15 → Option (Fin 3) := Function.update p516 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked471 : checkCertificateUsing sixRows domain allow p471 c471 = true := by
  decide +kernel

private def p493 : Fin 15 → Option (Fin 3) := Function.update p516 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked493 : checkCertificateUsing sixRows domain allow p493 c493 = true := by
  decide +kernel

private def p515 : Fin 15 → Option (Fin 3) := Function.update p516 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked515 : checkCertificateUsing sixRows domain allow p515 c515 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked516 : checkCertificateUsing sixRows domain allow p516 c516 = true := by
  change (checkCertificateUsing sixRows domain allow p471 c471 && checkCertificateUsing sixRows domain allow p493 c493 && checkCertificateUsing sixRows domain allow p515 c515) = true
  simp only [checked471, checked493, checked515] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked517 : checkCertificateUsing sixRows domain allow p517 c517 = true := by
  change (checkCertificateUsing sixRows domain allow p442 c442 && checkCertificateUsing sixRows domain allow p443 c443 && checkCertificateUsing sixRows domain allow p516 c516) = true
  simp only [checked442, checked443, checked516] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked518 : checkCertificateUsing sixRows domain allow p518 c518 = true := by
  change (checkCertificateUsing sixRows domain allow p440 c440 && checkCertificateUsing sixRows domain allow p441 c441 && checkCertificateUsing sixRows domain allow p517 c517) = true
  simp only [checked440, checked441, checked517] <;> rfl

private def p537 : Fin 15 → Option (Fin 3) := Function.update p538 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked537 : checkCertificateUsing sixRows domain allow p537 c537 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked538 : checkCertificateUsing sixRows domain allow p538 c538 = true := by
  change (checkCertificateUsing sixRows domain allow p439 c439 && checkCertificateUsing sixRows domain allow p518 c518 && checkCertificateUsing sixRows domain allow p537 c537) = true
  simp only [checked439, checked518, checked537] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked539 : checkCertificateUsing sixRows domain allow p539 c539 = true := by
  change (checkCertificateUsing sixRows domain allow p419 c419 && checkCertificateUsing sixRows domain allow p420 c420 && checkCertificateUsing sixRows domain allow p538 c538) = true
  simp only [checked419, checked420, checked538] <;> rfl

private def p594 : Fin 15 → Option (Fin 3) := Function.update p595 4 (some 2)
private def p591 : Fin 15 → Option (Fin 3) := Function.update p594 7 (some 0)
private def p540 : Fin 15 → Option (Fin 3) := Function.update p591 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked540 : checkCertificateUsing sixRows domain allow p540 c540 = true := by
  decide +kernel

private def p589 : Fin 15 → Option (Fin 3) := Function.update p591 11 (some 1)
private def p556 : Fin 15 → Option (Fin 3) := Function.update p589 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked556 : checkCertificateUsing sixRows domain allow p556 c556 = true := by
  decide +kernel

private def p572 : Fin 15 → Option (Fin 3) := Function.update p589 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked572 : checkCertificateUsing sixRows domain allow p572 c572 = true := by
  decide +kernel

private def p588 : Fin 15 → Option (Fin 3) := Function.update p589 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked588 : checkCertificateUsing sixRows domain allow p588 c588 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked589 : checkCertificateUsing sixRows domain allow p589 c589 = true := by
  change (checkCertificateUsing sixRows domain allow p556 c556 && checkCertificateUsing sixRows domain allow p572 c572 && checkCertificateUsing sixRows domain allow p588 c588) = true
  simp only [checked556, checked572, checked588] <;> rfl

private def p590 : Fin 15 → Option (Fin 3) := Function.update p591 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked590 : checkCertificateUsing sixRows domain allow p590 c590 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked591 : checkCertificateUsing sixRows domain allow p591 c591 = true := by
  change (checkCertificateUsing sixRows domain allow p540 c540 && checkCertificateUsing sixRows domain allow p589 c589 && checkCertificateUsing sixRows domain allow p590 c590) = true
  simp only [checked540, checked589, checked590] <;> rfl

private def p592 : Fin 15 → Option (Fin 3) := Function.update p594 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked592 : checkCertificateUsing sixRows domain allow p592 c592 = true := by
  decide +kernel

private def p593 : Fin 15 → Option (Fin 3) := Function.update p594 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked593 : checkCertificateUsing sixRows domain allow p593 c593 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked594 : checkCertificateUsing sixRows domain allow p594 c594 = true := by
  change (checkCertificateUsing sixRows domain allow p591 c591 && checkCertificateUsing sixRows domain allow p592 c592 && checkCertificateUsing sixRows domain allow p593 c593) = true
  simp only [checked591, checked592, checked593] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked595 : checkCertificateUsing sixRows domain allow p595 c595 = true := by
  change (checkCertificateUsing sixRows domain allow p418 c418 && checkCertificateUsing sixRows domain allow p539 c539 && checkCertificateUsing sixRows domain allow p594 c594) = true
  simp only [checked418, checked539, checked594] <;> rfl

private def p839 : Fin 15 → Option (Fin 3) := Function.update p840 2 (some 2)
private def p662 : Fin 15 → Option (Fin 3) := Function.update p839 4 (some 0)
private def p659 : Fin 15 → Option (Fin 3) := Function.update p662 7 (some 0)
private def p656 : Fin 15 → Option (Fin 3) := Function.update p659 11 (some 0)
private def p623 : Fin 15 → Option (Fin 3) := Function.update p656 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked623 : checkCertificateUsing sixRows domain allow p623 c623 = true := by
  decide +kernel

private def p639 : Fin 15 → Option (Fin 3) := Function.update p656 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked639 : checkCertificateUsing sixRows domain allow p639 c639 = true := by
  decide +kernel

private def p655 : Fin 15 → Option (Fin 3) := Function.update p656 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked655 : checkCertificateUsing sixRows domain allow p655 c655 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked656 : checkCertificateUsing sixRows domain allow p656 c656 = true := by
  change (checkCertificateUsing sixRows domain allow p623 c623 && checkCertificateUsing sixRows domain allow p639 c639 && checkCertificateUsing sixRows domain allow p655 c655) = true
  simp only [checked623, checked639, checked655] <;> rfl

private def p657 : Fin 15 → Option (Fin 3) := Function.update p659 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked657 : checkCertificateUsing sixRows domain allow p657 c657 = true := by
  decide +kernel

private def p658 : Fin 15 → Option (Fin 3) := Function.update p659 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked658 : checkCertificateUsing sixRows domain allow p658 c658 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked659 : checkCertificateUsing sixRows domain allow p659 c659 = true := by
  change (checkCertificateUsing sixRows domain allow p656 c656 && checkCertificateUsing sixRows domain allow p657 c657 && checkCertificateUsing sixRows domain allow p658 c658) = true
  simp only [checked656, checked657, checked658] <;> rfl

private def p660 : Fin 15 → Option (Fin 3) := Function.update p662 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked660 : checkCertificateUsing sixRows domain allow p660 c660 = true := by
  decide +kernel

private def p661 : Fin 15 → Option (Fin 3) := Function.update p662 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked661 : checkCertificateUsing sixRows domain allow p661 c661 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked662 : checkCertificateUsing sixRows domain allow p662 c662 = true := by
  change (checkCertificateUsing sixRows domain allow p659 c659 && checkCertificateUsing sixRows domain allow p660 c660 && checkCertificateUsing sixRows domain allow p661 c661) = true
  simp only [checked659, checked660, checked661] <;> rfl

private def p717 : Fin 15 → Option (Fin 3) := Function.update p839 4 (some 1)
private def p663 : Fin 15 → Option (Fin 3) := Function.update p717 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked663 : checkCertificateUsing sixRows domain allow p663 c663 = true := by
  decide +kernel

private def p715 : Fin 15 → Option (Fin 3) := Function.update p717 7 (some 1)
private def p712 : Fin 15 → Option (Fin 3) := Function.update p715 11 (some 0)
private def p679 : Fin 15 → Option (Fin 3) := Function.update p712 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked679 : checkCertificateUsing sixRows domain allow p679 c679 = true := by
  decide +kernel

private def p695 : Fin 15 → Option (Fin 3) := Function.update p712 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked695 : checkCertificateUsing sixRows domain allow p695 c695 = true := by
  decide +kernel

private def p711 : Fin 15 → Option (Fin 3) := Function.update p712 5 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked711 : checkCertificateUsing sixRows domain allow p711 c711 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked712 : checkCertificateUsing sixRows domain allow p712 c712 = true := by
  change (checkCertificateUsing sixRows domain allow p679 c679 && checkCertificateUsing sixRows domain allow p695 c695 && checkCertificateUsing sixRows domain allow p711 c711) = true
  simp only [checked679, checked695, checked711] <;> rfl

private def p713 : Fin 15 → Option (Fin 3) := Function.update p715 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked713 : checkCertificateUsing sixRows domain allow p713 c713 = true := by
  decide +kernel

private def p714 : Fin 15 → Option (Fin 3) := Function.update p715 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked714 : checkCertificateUsing sixRows domain allow p714 c714 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked715 : checkCertificateUsing sixRows domain allow p715 c715 = true := by
  change (checkCertificateUsing sixRows domain allow p712 c712 && checkCertificateUsing sixRows domain allow p713 c713 && checkCertificateUsing sixRows domain allow p714 c714) = true
  simp only [checked712, checked713, checked714] <;> rfl

private def p716 : Fin 15 → Option (Fin 3) := Function.update p717 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked716 : checkCertificateUsing sixRows domain allow p716 c716 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked717 : checkCertificateUsing sixRows domain allow p717 c717 = true := by
  change (checkCertificateUsing sixRows domain allow p663 c663 && checkCertificateUsing sixRows domain allow p715 c715 && checkCertificateUsing sixRows domain allow p716 c716) = true
  simp only [checked663, checked715, checked716] <;> rfl

private def p838 : Fin 15 → Option (Fin 3) := Function.update p839 4 (some 2)
private def p718 : Fin 15 → Option (Fin 3) := Function.update p838 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked718 : checkCertificateUsing sixRows domain allow p718 c718 = true := by
  decide +kernel

private def p719 : Fin 15 → Option (Fin 3) := Function.update p838 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked719 : checkCertificateUsing sixRows domain allow p719 c719 = true := by
  decide +kernel

private def p837 : Fin 15 → Option (Fin 3) := Function.update p838 7 (some 2)
private def p738 : Fin 15 → Option (Fin 3) := Function.update p837 5 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked738 : checkCertificateUsing sixRows domain allow p738 c738 = true := by
  decide +kernel

private def p757 : Fin 15 → Option (Fin 3) := Function.update p837 5 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked757 : checkCertificateUsing sixRows domain allow p757 c757 = true := by
  decide +kernel

private def p836 : Fin 15 → Option (Fin 3) := Function.update p837 5 (some 2)
private def p758 : Fin 15 → Option (Fin 3) := Function.update p836 8 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked758 : checkCertificateUsing sixRows domain allow p758 c758 = true := by
  decide +kernel

private def p759 : Fin 15 → Option (Fin 3) := Function.update p836 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked759 : checkCertificateUsing sixRows domain allow p759 c759 = true := by
  decide +kernel

private def p835 : Fin 15 → Option (Fin 3) := Function.update p836 8 (some 2)
private def p760 : Fin 15 → Option (Fin 3) := Function.update p835 9 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked760 : checkCertificateUsing sixRows domain allow p760 c760 = true := by
  decide +kernel

private def p761 : Fin 15 → Option (Fin 3) := Function.update p835 9 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked761 : checkCertificateUsing sixRows domain allow p761 c761 = true := by
  decide +kernel

private def p834 : Fin 15 → Option (Fin 3) := Function.update p835 9 (some 2)
private def p789 : Fin 15 → Option (Fin 3) := Function.update p834 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked789 : checkCertificateUsing sixRows domain allow p789 c789 = true := by
  decide +kernel

private def p811 : Fin 15 → Option (Fin 3) := Function.update p834 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked811 : checkCertificateUsing sixRows domain allow p811 c811 = true := by
  decide +kernel

private def p833 : Fin 15 → Option (Fin 3) := Function.update p834 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked833 : checkCertificateUsing sixRows domain allow p833 c833 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked834 : checkCertificateUsing sixRows domain allow p834 c834 = true := by
  change (checkCertificateUsing sixRows domain allow p789 c789 && checkCertificateUsing sixRows domain allow p811 c811 && checkCertificateUsing sixRows domain allow p833 c833) = true
  simp only [checked789, checked811, checked833] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked835 : checkCertificateUsing sixRows domain allow p835 c835 = true := by
  change (checkCertificateUsing sixRows domain allow p760 c760 && checkCertificateUsing sixRows domain allow p761 c761 && checkCertificateUsing sixRows domain allow p834 c834) = true
  simp only [checked760, checked761, checked834] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked836 : checkCertificateUsing sixRows domain allow p836 c836 = true := by
  change (checkCertificateUsing sixRows domain allow p758 c758 && checkCertificateUsing sixRows domain allow p759 c759 && checkCertificateUsing sixRows domain allow p835 c835) = true
  simp only [checked758, checked759, checked835] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked837 : checkCertificateUsing sixRows domain allow p837 c837 = true := by
  change (checkCertificateUsing sixRows domain allow p738 c738 && checkCertificateUsing sixRows domain allow p757 c757 && checkCertificateUsing sixRows domain allow p836 c836) = true
  simp only [checked738, checked757, checked836] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked838 : checkCertificateUsing sixRows domain allow p838 c838 = true := by
  change (checkCertificateUsing sixRows domain allow p718 c718 && checkCertificateUsing sixRows domain allow p719 c719 && checkCertificateUsing sixRows domain allow p837 c837) = true
  simp only [checked718, checked719, checked837] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked839 : checkCertificateUsing sixRows domain allow p839 c839 = true := by
  change (checkCertificateUsing sixRows domain allow p662 c662 && checkCertificateUsing sixRows domain allow p717 c717 && checkCertificateUsing sixRows domain allow p838 c838) = true
  simp only [checked662, checked717, checked838] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked840 : checkCertificateUsing sixRows domain allow p840 c840 = true := by
  change (checkCertificateUsing sixRows domain allow p351 c351 && checkCertificateUsing sixRows domain allow p595 c595 && checkCertificateUsing sixRows domain allow p839 c839) = true
  simp only [checked351, checked595, checked839] <;> rfl

theorem SixAnchor5_checked :
    checkCertificate sixRows {2,4,5,7,8,9,11,12,13,14} SixAnchor5Constraints
      (fun _ => none) SixAnchor5Certificate = true := by
  rw [SixAnchor5Constraints, checkCertificate_triples]
  exact checked840

end LinearQuartets
