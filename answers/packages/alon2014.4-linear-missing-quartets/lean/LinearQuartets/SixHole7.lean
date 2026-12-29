module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,2,3,4,5,6,8,9,10,11,12,13,14}
@[expose] def SixHole7Constraints : Finset (Finset (Fin 15)) := triples ({0,1,2,3,4,5,6,8,9,10,11,12,13,14} : Finset (Fin 15))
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
private def c22 : Certificate 15 105 := .bad {10,11,12}
private def c23 : Certificate 15 105 := .bad {10,11,12}
private def c24 : Certificate 15 105 := .split 11 c21 c22 c23
private def c25 : Certificate 15 105 := .bad {1,8,12}
private def c26 : Certificate 15 105 := .bad {1,8,12}
private def c27 : Certificate 15 105 := .split 12 c24 c25 c26
private def c28 : Certificate 15 105 := .bad {6,8,9}
private def c29 : Certificate 15 105 := .bad {6,8,9}
private def c30 : Certificate 15 105 := .bad {1,8,12}
private def c31 : Certificate 15 105 := .bad {10,11,12}
private def c32 : Certificate 15 105 := .bad {3,9,13}
private def c33 : Certificate 15 105 := .bad {3,9,13}
private def c34 : Certificate 15 105 := .bad {6,8,14}
private def c35 : Certificate 15 105 := .bad {6,8,14}
private def c36 : Certificate 15 105 := .leaf 78
private def c37 : Certificate 15 105 := .split 14 c34 c35 c36
private def c38 : Certificate 15 105 := .split 13 c32 c33 c37
private def c39 : Certificate 15 105 := .bad {10,11,12}
private def c40 : Certificate 15 105 := .split 11 c31 c38 c39
private def c41 : Certificate 15 105 := .bad {1,8,12}
private def c42 : Certificate 15 105 := .split 12 c30 c40 c41
private def c43 : Certificate 15 105 := .split 9 c28 c29 c42
private def c44 : Certificate 15 105 := .bad {6,8,9}
private def c45 : Certificate 15 105 := .bad {6,8,9}
private def c46 : Certificate 15 105 := .bad {1,8,12}
private def c47 : Certificate 15 105 := .bad {1,8,12}
private def c48 : Certificate 15 105 := .bad {10,11,12}
private def c49 : Certificate 15 105 := .bad {10,11,12}
private def c50 : Certificate 15 105 := .bad {3,9,13}
private def c51 : Certificate 15 105 := .bad {3,9,13}
private def c52 : Certificate 15 105 := .bad {6,8,14}
private def c53 : Certificate 15 105 := .bad {6,8,14}
private def c54 : Certificate 15 105 := .leaf 15
private def c55 : Certificate 15 105 := .split 14 c52 c53 c54
private def c56 : Certificate 15 105 := .split 13 c50 c51 c55
private def c57 : Certificate 15 105 := .split 11 c48 c49 c56
private def c58 : Certificate 15 105 := .split 12 c46 c47 c57
private def c59 : Certificate 15 105 := .split 9 c44 c45 c58
private def c60 : Certificate 15 105 := .split 8 c27 c43 c59
private def c61 : Certificate 15 105 := .bad {0,6,10}
private def c62 : Certificate 15 105 := .bad {0,6,10}
private def c63 : Certificate 15 105 := .split 10 c60 c61 c62
private def c64 : Certificate 15 105 := .bad {0,6,10}
private def c65 : Certificate 15 105 := .bad {10,11,12}
private def c66 : Certificate 15 105 := .leaf 55
private def c67 : Certificate 15 105 := .bad {6,8,14}
private def c68 : Certificate 15 105 := .bad {6,8,14}
private def c69 : Certificate 15 105 := .split 14 c66 c67 c68
private def c70 : Certificate 15 105 := .bad {3,9,13}
private def c71 : Certificate 15 105 := .bad {3,9,13}
private def c72 : Certificate 15 105 := .split 13 c69 c70 c71
private def c73 : Certificate 15 105 := .bad {10,11,12}
private def c74 : Certificate 15 105 := .split 11 c65 c72 c73
private def c75 : Certificate 15 105 := .bad {1,8,12}
private def c76 : Certificate 15 105 := .bad {1,8,12}
private def c77 : Certificate 15 105 := .split 12 c74 c75 c76
private def c78 : Certificate 15 105 := .bad {6,8,9}
private def c79 : Certificate 15 105 := .bad {6,8,9}
private def c80 : Certificate 15 105 := .split 9 c77 c78 c79
private def c81 : Certificate 15 105 := .bad {1,8,12}
private def c82 : Certificate 15 105 := .bad {10,11,12}
private def c83 : Certificate 15 105 := .bad {6,8,14}
private def c84 : Certificate 15 105 := .bad {6,8,14}
private def c85 : Certificate 15 105 := .leaf 82
private def c86 : Certificate 15 105 := .split 14 c83 c84 c85
private def c87 : Certificate 15 105 := .bad {3,9,13}
private def c88 : Certificate 15 105 := .bad {3,9,13}
private def c89 : Certificate 15 105 := .split 13 c86 c87 c88
private def c90 : Certificate 15 105 := .bad {10,11,12}
private def c91 : Certificate 15 105 := .split 11 c82 c89 c90
private def c92 : Certificate 15 105 := .bad {1,8,12}
private def c93 : Certificate 15 105 := .split 12 c81 c91 c92
private def c94 : Certificate 15 105 := .bad {6,8,9}
private def c95 : Certificate 15 105 := .bad {6,8,9}
private def c96 : Certificate 15 105 := .split 9 c93 c94 c95
private def c97 : Certificate 15 105 := .bad {1,8,12}
private def c98 : Certificate 15 105 := .bad {1,8,12}
private def c99 : Certificate 15 105 := .bad {6,8,14}
private def c100 : Certificate 15 105 := .bad {10,11,13}
private def c101 : Certificate 15 105 := .leaf 31
private def c102 : Certificate 15 105 := .bad {10,11,13}
private def c103 : Certificate 15 105 := .split 11 c100 c101 c102
private def c104 : Certificate 15 105 := .bad {3,9,13}
private def c105 : Certificate 15 105 := .bad {3,9,13}
private def c106 : Certificate 15 105 := .split 13 c103 c104 c105
private def c107 : Certificate 15 105 := .bad {3,9,13}
private def c108 : Certificate 15 105 := .leaf 63
private def c109 : Certificate 15 105 := .bad {10,11,13}
private def c110 : Certificate 15 105 := .bad {10,11,13}
private def c111 : Certificate 15 105 := .split 11 c108 c109 c110
private def c112 : Certificate 15 105 := .bad {3,9,13}
private def c113 : Certificate 15 105 := .split 13 c107 c111 c112
private def c114 : Certificate 15 105 := .bad {3,9,13}
private def c115 : Certificate 15 105 := .bad {3,9,13}
private def c116 : Certificate 15 105 := .bad {10,11,13}
private def c117 : Certificate 15 105 := .bad {10,11,13}
private def c118 : Certificate 15 105 := .leaf 17
private def c119 : Certificate 15 105 := .split 11 c116 c117 c118
private def c120 : Certificate 15 105 := .split 13 c114 c115 c119
private def c121 : Certificate 15 105 := .split 9 c106 c113 c120
private def c122 : Certificate 15 105 := .bad {6,8,14}
private def c123 : Certificate 15 105 := .split 14 c99 c121 c122
private def c124 : Certificate 15 105 := .split 12 c97 c98 c123
private def c125 : Certificate 15 105 := .split 8 c80 c96 c124
private def c126 : Certificate 15 105 := .bad {0,6,10}
private def c127 : Certificate 15 105 := .split 10 c64 c125 c126
private def c128 : Certificate 15 105 := .bad {0,6,10}
private def c129 : Certificate 15 105 := .bad {0,6,10}
private def c130 : Certificate 15 105 := .bad {10,11,12}
private def c131 : Certificate 15 105 := .bad {10,11,12}
private def c132 : Certificate 15 105 := .leaf 48
private def c133 : Certificate 15 105 := .bad {6,8,14}
private def c134 : Certificate 15 105 := .bad {6,8,14}
private def c135 : Certificate 15 105 := .split 14 c132 c133 c134
private def c136 : Certificate 15 105 := .bad {3,9,13}
private def c137 : Certificate 15 105 := .bad {3,9,13}
private def c138 : Certificate 15 105 := .split 13 c135 c136 c137
private def c139 : Certificate 15 105 := .split 11 c130 c131 c138
private def c140 : Certificate 15 105 := .bad {1,8,12}
private def c141 : Certificate 15 105 := .bad {1,8,12}
private def c142 : Certificate 15 105 := .split 12 c139 c140 c141
private def c143 : Certificate 15 105 := .bad {6,8,9}
private def c144 : Certificate 15 105 := .bad {6,8,9}
private def c145 : Certificate 15 105 := .split 9 c142 c143 c144
private def c146 : Certificate 15 105 := .bad {6,8,9}
private def c147 : Certificate 15 105 := .bad {1,8,12}
private def c148 : Certificate 15 105 := .bad {3,9,13}
private def c149 : Certificate 15 105 := .bad {10,11,14}
private def c150 : Certificate 15 105 := .leaf 70
private def c151 : Certificate 15 105 := .bad {10,11,14}
private def c152 : Certificate 15 105 := .split 14 c149 c150 c151
private def c153 : Certificate 15 105 := .bad {10,11,14}
private def c154 : Certificate 15 105 := .bad {10,11,14}
private def c155 : Certificate 15 105 := .leaf 85
private def c156 : Certificate 15 105 := .split 14 c153 c154 c155
private def c157 : Certificate 15 105 := .leaf 34
private def c158 : Certificate 15 105 := .bad {10,11,14}
private def c159 : Certificate 15 105 := .bad {10,11,14}
private def c160 : Certificate 15 105 := .split 14 c157 c158 c159
private def c161 : Certificate 15 105 := .split 11 c152 c156 c160
private def c162 : Certificate 15 105 := .bad {3,9,13}
private def c163 : Certificate 15 105 := .split 13 c148 c161 c162
private def c164 : Certificate 15 105 := .bad {1,8,12}
private def c165 : Certificate 15 105 := .split 12 c147 c163 c164
private def c166 : Certificate 15 105 := .bad {6,8,9}
private def c167 : Certificate 15 105 := .split 9 c146 c165 c166
private def c168 : Certificate 15 105 := .bad {6,8,9}
private def c169 : Certificate 15 105 := .bad {6,8,9}
private def c170 : Certificate 15 105 := .bad {1,8,12}
private def c171 : Certificate 15 105 := .bad {1,8,12}
private def c172 : Certificate 15 105 := .bad {10,11,12}
private def c173 : Certificate 15 105 := .bad {10,11,12}
private def c174 : Certificate 15 105 := .bad {3,9,13}
private def c175 : Certificate 15 105 := .bad {3,9,13}
private def c176 : Certificate 15 105 := .leaf 16
private def c177 : Certificate 15 105 := .bad {6,8,14}
private def c178 : Certificate 15 105 := .bad {6,8,14}
private def c179 : Certificate 15 105 := .split 14 c176 c177 c178
private def c180 : Certificate 15 105 := .split 13 c174 c175 c179
private def c181 : Certificate 15 105 := .split 11 c172 c173 c180
private def c182 : Certificate 15 105 := .split 12 c170 c171 c181
private def c183 : Certificate 15 105 := .split 9 c168 c169 c182
private def c184 : Certificate 15 105 := .split 8 c145 c167 c183
private def c185 : Certificate 15 105 := .split 10 c128 c129 c184
private def c186 : Certificate 15 105 := .split 6 c63 c127 c185
private def c187 : Certificate 15 105 := .bad {1,2,5}
private def c188 : Certificate 15 105 := .bad {1,2,5}
private def c189 : Certificate 15 105 := .split 5 c186 c187 c188
private def c190 : Certificate 15 105 := .bad {0,2,4}
private def c191 : Certificate 15 105 := .bad {0,2,4}
private def c192 : Certificate 15 105 := .split 4 c189 c190 c191
private def c193 : Certificate 15 105 := .bad {0,2,4}
private def c194 : Certificate 15 105 := .bad {1,2,5}
private def c195 : Certificate 15 105 := .bad {1,2,8}
private def c196 : Certificate 15 105 := .bad {1,2,8}
private def c197 : Certificate 15 105 := .bad {3,4,9}
private def c198 : Certificate 15 105 := .bad {3,4,9}
private def c199 : Certificate 15 105 := .bad {0,2,11}
private def c200 : Certificate 15 105 := .bad {0,2,11}
private def c201 : Certificate 15 105 := .bad {1,2,12}
private def c202 : Certificate 15 105 := .bad {1,2,12}
private def c203 : Certificate 15 105 := .bad {3,4,13}
private def c204 : Certificate 15 105 := .bad {3,4,13}
private def c205 : Certificate 15 105 := .bad {6,8,14}
private def c206 : Certificate 15 105 := .bad {6,8,14}
private def c207 : Certificate 15 105 := .leaf 90
private def c208 : Certificate 15 105 := .split 14 c205 c206 c207
private def c209 : Certificate 15 105 := .bad {0,6,10}
private def c210 : Certificate 15 105 := .bad {0,6,10}
private def c211 : Certificate 15 105 := .split 10 c208 c209 c210
private def c212 : Certificate 15 105 := .bad {0,6,10}
private def c213 : Certificate 15 105 := .bad {6,8,14}
private def c214 : Certificate 15 105 := .leaf 92
private def c215 : Certificate 15 105 := .bad {6,8,14}
private def c216 : Certificate 15 105 := .split 14 c213 c214 c215
private def c217 : Certificate 15 105 := .bad {0,6,10}
private def c218 : Certificate 15 105 := .split 10 c212 c216 c217
private def c219 : Certificate 15 105 := .bad {0,6,10}
private def c220 : Certificate 15 105 := .bad {0,6,10}
private def c221 : Certificate 15 105 := .leaf 91
private def c222 : Certificate 15 105 := .bad {6,8,14}
private def c223 : Certificate 15 105 := .bad {6,8,14}
private def c224 : Certificate 15 105 := .split 14 c221 c222 c223
private def c225 : Certificate 15 105 := .split 10 c219 c220 c224
private def c226 : Certificate 15 105 := .split 6 c211 c218 c225
private def c227 : Certificate 15 105 := .split 13 c203 c204 c226
private def c228 : Certificate 15 105 := .split 12 c201 c202 c227
private def c229 : Certificate 15 105 := .split 11 c199 c200 c228
private def c230 : Certificate 15 105 := .split 9 c197 c198 c229
private def c231 : Certificate 15 105 := .split 8 c195 c196 c230
private def c232 : Certificate 15 105 := .bad {1,2,5}
private def c233 : Certificate 15 105 := .split 5 c194 c231 c232
private def c234 : Certificate 15 105 := .bad {0,2,4}
private def c235 : Certificate 15 105 := .split 4 c193 c233 c234
private def c236 : Certificate 15 105 := .bad {0,2,4}
private def c237 : Certificate 15 105 := .bad {0,2,4}
private def c238 : Certificate 15 105 := .bad {1,2,5}
private def c239 : Certificate 15 105 := .bad {1,2,5}
private def c240 : Certificate 15 105 := .bad {1,2,8}
private def c241 : Certificate 15 105 := .bad {1,2,8}
private def c242 : Certificate 15 105 := .bad {3,4,9}
private def c243 : Certificate 15 105 := .bad {3,4,9}
private def c244 : Certificate 15 105 := .bad {0,2,11}
private def c245 : Certificate 15 105 := .bad {0,2,11}
private def c246 : Certificate 15 105 := .bad {1,2,12}
private def c247 : Certificate 15 105 := .bad {1,2,12}
private def c248 : Certificate 15 105 := .bad {3,4,13}
private def c249 : Certificate 15 105 := .bad {3,4,13}
private def c250 : Certificate 15 105 := .bad {6,8,14}
private def c251 : Certificate 15 105 := .bad {6,8,14}
private def c252 : Certificate 15 105 := .leaf 0
private def c253 : Certificate 15 105 := .split 14 c250 c251 c252
private def c254 : Certificate 15 105 := .bad {0,6,10}
private def c255 : Certificate 15 105 := .bad {0,6,10}
private def c256 : Certificate 15 105 := .split 10 c253 c254 c255
private def c257 : Certificate 15 105 := .bad {0,6,10}
private def c258 : Certificate 15 105 := .bad {6,8,14}
private def c259 : Certificate 15 105 := .leaf 2
private def c260 : Certificate 15 105 := .bad {6,8,14}
private def c261 : Certificate 15 105 := .split 14 c258 c259 c260
private def c262 : Certificate 15 105 := .bad {0,6,10}
private def c263 : Certificate 15 105 := .split 10 c257 c261 c262
private def c264 : Certificate 15 105 := .bad {0,6,10}
private def c265 : Certificate 15 105 := .bad {0,6,10}
private def c266 : Certificate 15 105 := .leaf 1
private def c267 : Certificate 15 105 := .bad {6,8,14}
private def c268 : Certificate 15 105 := .bad {6,8,14}
private def c269 : Certificate 15 105 := .split 14 c266 c267 c268
private def c270 : Certificate 15 105 := .split 10 c264 c265 c269
private def c271 : Certificate 15 105 := .split 6 c256 c263 c270
private def c272 : Certificate 15 105 := .split 13 c248 c249 c271
private def c273 : Certificate 15 105 := .split 12 c246 c247 c272
private def c274 : Certificate 15 105 := .split 11 c244 c245 c273
private def c275 : Certificate 15 105 := .split 9 c242 c243 c274
private def c276 : Certificate 15 105 := .split 8 c240 c241 c275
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
private def c292 : Certificate 15 105 := .bad {1,2,12}
private def c293 : Certificate 15 105 := .bad {3,4,13}
private def c294 : Certificate 15 105 := .bad {10,11,14}
private def c295 : Certificate 15 105 := .leaf 69
private def c296 : Certificate 15 105 := .bad {10,11,14}
private def c297 : Certificate 15 105 := .split 14 c294 c295 c296
private def c298 : Certificate 15 105 := .bad {10,11,14}
private def c299 : Certificate 15 105 := .bad {10,11,14}
private def c300 : Certificate 15 105 := .leaf 84
private def c301 : Certificate 15 105 := .split 14 c298 c299 c300
private def c302 : Certificate 15 105 := .leaf 33
private def c303 : Certificate 15 105 := .bad {10,11,14}
private def c304 : Certificate 15 105 := .bad {10,11,14}
private def c305 : Certificate 15 105 := .split 14 c302 c303 c304
private def c306 : Certificate 15 105 := .split 11 c297 c301 c305
private def c307 : Certificate 15 105 := .bad {3,4,13}
private def c308 : Certificate 15 105 := .split 13 c293 c306 c307
private def c309 : Certificate 15 105 := .bad {1,2,12}
private def c310 : Certificate 15 105 := .split 12 c292 c308 c309
private def c311 : Certificate 15 105 := .bad {3,4,9}
private def c312 : Certificate 15 105 := .split 9 c291 c310 c311
private def c313 : Certificate 15 105 := .bad {1,2,8}
private def c314 : Certificate 15 105 := .split 8 c290 c312 c313
private def c315 : Certificate 15 105 := .split 5 c288 c289 c314
private def c316 : Certificate 15 105 := .bad {0,2,4}
private def c317 : Certificate 15 105 := .bad {0,2,4}
private def c318 : Certificate 15 105 := .split 4 c315 c316 c317
private def c319 : Certificate 15 105 := .bad {0,2,4}
private def c320 : Certificate 15 105 := .bad {0,2,11}
private def c321 : Certificate 15 105 := .bad {0,2,11}
private def c322 : Certificate 15 105 := .leaf 57
private def c323 : Certificate 15 105 := .bad {3,5,13}
private def c324 : Certificate 15 105 := .bad {3,5,13}
private def c325 : Certificate 15 105 := .split 13 c322 c323 c324
private def c326 : Certificate 15 105 := .bad {1,5,12}
private def c327 : Certificate 15 105 := .bad {1,5,12}
private def c328 : Certificate 15 105 := .split 12 c325 c326 c327
private def c329 : Certificate 15 105 := .bad {1,5,12}
private def c330 : Certificate 15 105 := .bad {1,5,12}
private def c331 : Certificate 15 105 := .bad {3,5,13}
private def c332 : Certificate 15 105 := .bad {3,5,13}
private def c333 : Certificate 15 105 := .leaf 96
private def c334 : Certificate 15 105 := .split 13 c331 c332 c333
private def c335 : Certificate 15 105 := .split 12 c329 c330 c334
private def c336 : Certificate 15 105 := .bad {1,5,12}
private def c337 : Certificate 15 105 := .bad {3,5,13}
private def c338 : Certificate 15 105 := .leaf 36
private def c339 : Certificate 15 105 := .bad {3,5,13}
private def c340 : Certificate 15 105 := .split 13 c337 c338 c339
private def c341 : Certificate 15 105 := .bad {1,5,12}
private def c342 : Certificate 15 105 := .split 12 c336 c340 c341
private def c343 : Certificate 15 105 := .split 5 c328 c335 c342
private def c344 : Certificate 15 105 := .bad {6,8,14}
private def c345 : Certificate 15 105 := .bad {6,8,14}
private def c346 : Certificate 15 105 := .split 14 c343 c344 c345
private def c347 : Certificate 15 105 := .split 11 c320 c321 c346
private def c348 : Certificate 15 105 := .bad {3,4,9}
private def c349 : Certificate 15 105 := .bad {3,4,9}
private def c350 : Certificate 15 105 := .split 9 c347 c348 c349
private def c351 : Certificate 15 105 := .bad {1,2,8}
private def c352 : Certificate 15 105 := .bad {1,2,8}
private def c353 : Certificate 15 105 := .split 8 c350 c351 c352
private def c354 : Certificate 15 105 := .bad {0,2,4}
private def c355 : Certificate 15 105 := .split 4 c319 c353 c354
private def c356 : Certificate 15 105 := .bad {0,2,4}
private def c357 : Certificate 15 105 := .bad {0,2,4}
private def c358 : Certificate 15 105 := .bad {1,2,5}
private def c359 : Certificate 15 105 := .bad {1,2,5}
private def c360 : Certificate 15 105 := .bad {1,2,8}
private def c361 : Certificate 15 105 := .bad {1,2,8}
private def c362 : Certificate 15 105 := .bad {3,4,9}
private def c363 : Certificate 15 105 := .bad {3,4,9}
private def c364 : Certificate 15 105 := .bad {0,2,11}
private def c365 : Certificate 15 105 := .bad {0,2,11}
private def c366 : Certificate 15 105 := .bad {1,2,12}
private def c367 : Certificate 15 105 := .bad {3,4,13}
private def c368 : Certificate 15 105 := .leaf 5
private def c369 : Certificate 15 105 := .bad {6,8,14}
private def c370 : Certificate 15 105 := .bad {6,8,14}
private def c371 : Certificate 15 105 := .split 14 c368 c369 c370
private def c372 : Certificate 15 105 := .bad {3,4,13}
private def c373 : Certificate 15 105 := .split 13 c367 c371 c372
private def c374 : Certificate 15 105 := .bad {1,2,12}
private def c375 : Certificate 15 105 := .split 12 c366 c373 c374
private def c376 : Certificate 15 105 := .split 11 c364 c365 c375
private def c377 : Certificate 15 105 := .split 9 c362 c363 c376
private def c378 : Certificate 15 105 := .split 8 c360 c361 c377
private def c379 : Certificate 15 105 := .split 5 c358 c359 c378
private def c380 : Certificate 15 105 := .split 4 c356 c357 c379
private def c381 : Certificate 15 105 := .split 2 c318 c355 c380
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
private def c395 : Certificate 15 105 := .bad {1,2,12}
private def c396 : Certificate 15 105 := .bad {3,4,13}
private def c397 : Certificate 15 105 := .bad {10,11,14}
private def c398 : Certificate 15 105 := .leaf 71
private def c399 : Certificate 15 105 := .bad {10,11,14}
private def c400 : Certificate 15 105 := .split 14 c397 c398 c399
private def c401 : Certificate 15 105 := .bad {10,11,14}
private def c402 : Certificate 15 105 := .bad {10,11,14}
private def c403 : Certificate 15 105 := .leaf 86
private def c404 : Certificate 15 105 := .split 14 c401 c402 c403
private def c405 : Certificate 15 105 := .leaf 35
private def c406 : Certificate 15 105 := .bad {10,11,14}
private def c407 : Certificate 15 105 := .bad {10,11,14}
private def c408 : Certificate 15 105 := .split 14 c405 c406 c407
private def c409 : Certificate 15 105 := .split 11 c400 c404 c408
private def c410 : Certificate 15 105 := .bad {3,4,13}
private def c411 : Certificate 15 105 := .split 13 c396 c409 c410
private def c412 : Certificate 15 105 := .bad {1,2,12}
private def c413 : Certificate 15 105 := .split 12 c395 c411 c412
private def c414 : Certificate 15 105 := .bad {3,4,9}
private def c415 : Certificate 15 105 := .split 9 c394 c413 c414
private def c416 : Certificate 15 105 := .bad {1,2,8}
private def c417 : Certificate 15 105 := .split 8 c393 c415 c416
private def c418 : Certificate 15 105 := .bad {1,2,5}
private def c419 : Certificate 15 105 := .split 5 c392 c417 c418
private def c420 : Certificate 15 105 := .bad {0,2,4}
private def c421 : Certificate 15 105 := .bad {0,2,4}
private def c422 : Certificate 15 105 := .split 4 c419 c420 c421
private def c423 : Certificate 15 105 := .bad {0,2,4}
private def c424 : Certificate 15 105 := .bad {1,2,5}
private def c425 : Certificate 15 105 := .bad {1,2,8}
private def c426 : Certificate 15 105 := .bad {3,4,9}
private def c427 : Certificate 15 105 := .bad {0,2,11}
private def c428 : Certificate 15 105 := .bad {0,2,11}
private def c429 : Certificate 15 105 := .bad {1,2,12}
private def c430 : Certificate 15 105 := .bad {1,2,12}
private def c431 : Certificate 15 105 := .bad {3,4,13}
private def c432 : Certificate 15 105 := .bad {3,4,13}
private def c433 : Certificate 15 105 := .leaf 95
private def c434 : Certificate 15 105 := .bad {10,11,14}
private def c435 : Certificate 15 105 := .bad {10,11,14}
private def c436 : Certificate 15 105 := .split 14 c433 c434 c435
private def c437 : Certificate 15 105 := .split 13 c431 c432 c436
private def c438 : Certificate 15 105 := .split 12 c429 c430 c437
private def c439 : Certificate 15 105 := .split 11 c427 c428 c438
private def c440 : Certificate 15 105 := .bad {3,4,9}
private def c441 : Certificate 15 105 := .split 9 c426 c439 c440
private def c442 : Certificate 15 105 := .bad {1,2,8}
private def c443 : Certificate 15 105 := .split 8 c425 c441 c442
private def c444 : Certificate 15 105 := .bad {1,2,5}
private def c445 : Certificate 15 105 := .split 5 c424 c443 c444
private def c446 : Certificate 15 105 := .bad {0,2,4}
private def c447 : Certificate 15 105 := .split 4 c423 c445 c446
private def c448 : Certificate 15 105 := .bad {0,2,4}
private def c449 : Certificate 15 105 := .bad {0,2,4}
private def c450 : Certificate 15 105 := .bad {0,2,11}
private def c451 : Certificate 15 105 := .bad {0,2,11}
private def c452 : Certificate 15 105 := .leaf 45
private def c453 : Certificate 15 105 := .bad {3,5,9}
private def c454 : Certificate 15 105 := .bad {3,5,9}
private def c455 : Certificate 15 105 := .split 9 c452 c453 c454
private def c456 : Certificate 15 105 := .bad {1,5,8}
private def c457 : Certificate 15 105 := .bad {1,5,8}
private def c458 : Certificate 15 105 := .split 8 c455 c456 c457
private def c459 : Certificate 15 105 := .bad {1,5,8}
private def c460 : Certificate 15 105 := .bad {3,5,9}
private def c461 : Certificate 15 105 := .leaf 24
private def c462 : Certificate 15 105 := .bad {3,5,9}
private def c463 : Certificate 15 105 := .split 9 c460 c461 c462
private def c464 : Certificate 15 105 := .bad {1,5,8}
private def c465 : Certificate 15 105 := .split 8 c459 c463 c464
private def c466 : Certificate 15 105 := .bad {1,5,8}
private def c467 : Certificate 15 105 := .bad {1,5,8}
private def c468 : Certificate 15 105 := .bad {3,5,9}
private def c469 : Certificate 15 105 := .bad {3,5,9}
private def c470 : Certificate 15 105 := .leaf 6
private def c471 : Certificate 15 105 := .split 9 c468 c469 c470
private def c472 : Certificate 15 105 := .split 8 c466 c467 c471
private def c473 : Certificate 15 105 := .split 5 c458 c465 c472
private def c474 : Certificate 15 105 := .bad {10,11,14}
private def c475 : Certificate 15 105 := .bad {10,11,14}
private def c476 : Certificate 15 105 := .split 14 c473 c474 c475
private def c477 : Certificate 15 105 := .bad {3,4,13}
private def c478 : Certificate 15 105 := .bad {3,4,13}
private def c479 : Certificate 15 105 := .split 13 c476 c477 c478
private def c480 : Certificate 15 105 := .bad {1,2,12}
private def c481 : Certificate 15 105 := .bad {1,2,12}
private def c482 : Certificate 15 105 := .split 12 c479 c480 c481
private def c483 : Certificate 15 105 := .split 11 c450 c451 c482
private def c484 : Certificate 15 105 := .split 4 c448 c449 c483
private def c485 : Certificate 15 105 := .split 2 c422 c447 c484
private def c486 : Certificate 15 105 := .split 10 c390 c391 c485
private def c487 : Certificate 15 105 := .split 6 c388 c389 c486
private def c488 : Certificate 15 105 := .split 3 c386 c387 c487
private def c489 : Certificate 15 105 := .split 1 c282 c385 c488
private def c490 : Certificate 15 105 := .bad {0,1,3}
private def c491 : Certificate 15 105 := .bad {0,1,3}
private def c492 : Certificate 15 105 := .bad {0,1,6}
private def c493 : Certificate 15 105 := .bad {0,1,10}
private def c494 : Certificate 15 105 := .bad {0,2,4}
private def c495 : Certificate 15 105 := .bad {0,2,4}
private def c496 : Certificate 15 105 := .bad {0,2,11}
private def c497 : Certificate 15 105 := .leaf 54
private def c498 : Certificate 15 105 := .bad {6,8,14}
private def c499 : Certificate 15 105 := .bad {6,8,14}
private def c500 : Certificate 15 105 := .split 14 c497 c498 c499
private def c501 : Certificate 15 105 := .bad {1,8,12}
private def c502 : Certificate 15 105 := .bad {1,8,12}
private def c503 : Certificate 15 105 := .split 12 c500 c501 c502
private def c504 : Certificate 15 105 := .bad {1,8,12}
private def c505 : Certificate 15 105 := .bad {6,8,14}
private def c506 : Certificate 15 105 := .bad {6,8,14}
private def c507 : Certificate 15 105 := .leaf 81
private def c508 : Certificate 15 105 := .split 14 c505 c506 c507
private def c509 : Certificate 15 105 := .bad {1,8,12}
private def c510 : Certificate 15 105 := .split 12 c504 c508 c509
private def c511 : Certificate 15 105 := .bad {1,8,12}
private def c512 : Certificate 15 105 := .bad {1,8,12}
private def c513 : Certificate 15 105 := .bad {6,8,14}
private def c514 : Certificate 15 105 := .leaf 30
private def c515 : Certificate 15 105 := .bad {6,8,14}
private def c516 : Certificate 15 105 := .split 14 c513 c514 c515
private def c517 : Certificate 15 105 := .split 12 c511 c512 c516
private def c518 : Certificate 15 105 := .split 8 c503 c510 c517
private def c519 : Certificate 15 105 := .bad {3,4,13}
private def c520 : Certificate 15 105 := .bad {3,4,13}
private def c521 : Certificate 15 105 := .split 13 c518 c519 c520
private def c522 : Certificate 15 105 := .bad {0,2,11}
private def c523 : Certificate 15 105 := .split 11 c496 c521 c522
private def c524 : Certificate 15 105 := .bad {3,5,9}
private def c525 : Certificate 15 105 := .bad {3,5,9}
private def c526 : Certificate 15 105 := .split 9 c523 c524 c525
private def c527 : Certificate 15 105 := .bad {1,2,5}
private def c528 : Certificate 15 105 := .bad {1,2,5}
private def c529 : Certificate 15 105 := .split 5 c526 c527 c528
private def c530 : Certificate 15 105 := .split 4 c494 c495 c529
private def c531 : Certificate 15 105 := .bad {1,2,5}
private def c532 : Certificate 15 105 := .bad {1,2,8}
private def c533 : Certificate 15 105 := .bad {1,2,8}
private def c534 : Certificate 15 105 := .bad {3,5,9}
private def c535 : Certificate 15 105 := .bad {1,2,12}
private def c536 : Certificate 15 105 := .bad {1,2,12}
private def c537 : Certificate 15 105 := .bad {6,8,14}
private def c538 : Certificate 15 105 := .bad {3,4,13}
private def c539 : Certificate 15 105 := .leaf 72
private def c540 : Certificate 15 105 := .bad {3,4,13}
private def c541 : Certificate 15 105 := .split 13 c538 c539 c540
private def c542 : Certificate 15 105 := .bad {0,4,11}
private def c543 : Certificate 15 105 := .bad {0,4,11}
private def c544 : Certificate 15 105 := .split 11 c541 c542 c543
private def c545 : Certificate 15 105 := .bad {0,4,11}
private def c546 : Certificate 15 105 := .bad {0,4,11}
private def c547 : Certificate 15 105 := .bad {3,4,13}
private def c548 : Certificate 15 105 := .bad {3,4,13}
private def c549 : Certificate 15 105 := .leaf 99
private def c550 : Certificate 15 105 := .split 13 c547 c548 c549
private def c551 : Certificate 15 105 := .split 11 c545 c546 c550
private def c552 : Certificate 15 105 := .bad {0,4,11}
private def c553 : Certificate 15 105 := .leaf 39
private def c554 : Certificate 15 105 := .bad {3,4,13}
private def c555 : Certificate 15 105 := .bad {3,4,13}
private def c556 : Certificate 15 105 := .split 13 c553 c554 c555
private def c557 : Certificate 15 105 := .bad {0,4,11}
private def c558 : Certificate 15 105 := .split 11 c552 c556 c557
private def c559 : Certificate 15 105 := .split 4 c544 c551 c558
private def c560 : Certificate 15 105 := .bad {6,8,14}
private def c561 : Certificate 15 105 := .split 14 c537 c559 c560
private def c562 : Certificate 15 105 := .split 12 c535 c536 c561
private def c563 : Certificate 15 105 := .bad {3,5,9}
private def c564 : Certificate 15 105 := .split 9 c534 c562 c563
private def c565 : Certificate 15 105 := .split 8 c532 c533 c564
private def c566 : Certificate 15 105 := .bad {1,2,5}
private def c567 : Certificate 15 105 := .split 5 c531 c565 c566
private def c568 : Certificate 15 105 := .bad {0,2,4}
private def c569 : Certificate 15 105 := .bad {0,2,4}
private def c570 : Certificate 15 105 := .bad {1,2,5}
private def c571 : Certificate 15 105 := .bad {1,2,5}
private def c572 : Certificate 15 105 := .bad {1,2,8}
private def c573 : Certificate 15 105 := .bad {1,2,8}
private def c574 : Certificate 15 105 := .bad {3,5,9}
private def c575 : Certificate 15 105 := .bad {3,5,9}
private def c576 : Certificate 15 105 := .bad {0,2,11}
private def c577 : Certificate 15 105 := .bad {1,2,12}
private def c578 : Certificate 15 105 := .bad {1,2,12}
private def c579 : Certificate 15 105 := .bad {6,8,14}
private def c580 : Certificate 15 105 := .leaf 4
private def c581 : Certificate 15 105 := .bad {6,8,14}
private def c582 : Certificate 15 105 := .split 14 c579 c580 c581
private def c583 : Certificate 15 105 := .bad {3,4,13}
private def c584 : Certificate 15 105 := .bad {3,4,13}
private def c585 : Certificate 15 105 := .split 13 c582 c583 c584
private def c586 : Certificate 15 105 := .split 12 c577 c578 c585
private def c587 : Certificate 15 105 := .bad {0,2,11}
private def c588 : Certificate 15 105 := .split 11 c576 c586 c587
private def c589 : Certificate 15 105 := .split 9 c574 c575 c588
private def c590 : Certificate 15 105 := .split 8 c572 c573 c589
private def c591 : Certificate 15 105 := .split 5 c570 c571 c590
private def c592 : Certificate 15 105 := .split 4 c568 c569 c591
private def c593 : Certificate 15 105 := .split 2 c530 c567 c592
private def c594 : Certificate 15 105 := .bad {0,1,10}
private def c595 : Certificate 15 105 := .split 10 c493 c593 c594
private def c596 : Certificate 15 105 := .bad {0,1,6}
private def c597 : Certificate 15 105 := .split 6 c492 c595 c596
private def c598 : Certificate 15 105 := .split 3 c490 c491 c597
private def c599 : Certificate 15 105 := .bad {0,2,4}
private def c600 : Certificate 15 105 := .bad {0,2,4}
private def c601 : Certificate 15 105 := .bad {1,2,5}
private def c602 : Certificate 15 105 := .bad {1,2,5}
private def c603 : Certificate 15 105 := .bad {1,2,8}
private def c604 : Certificate 15 105 := .bad {4,5,9}
private def c605 : Certificate 15 105 := .bad {4,5,9}
private def c606 : Certificate 15 105 := .bad {0,2,11}
private def c607 : Certificate 15 105 := .bad {1,2,12}
private def c608 : Certificate 15 105 := .bad {6,8,14}
private def c609 : Certificate 15 105 := .bad {6,8,14}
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
private def c633 : Certificate 15 105 := .bad {1,2,12}
private def c634 : Certificate 15 105 := .split 12 c607 c632 c633
private def c635 : Certificate 15 105 := .bad {0,2,11}
private def c636 : Certificate 15 105 := .split 11 c606 c634 c635
private def c637 : Certificate 15 105 := .split 9 c604 c605 c636
private def c638 : Certificate 15 105 := .bad {1,2,8}
private def c639 : Certificate 15 105 := .split 8 c603 c637 c638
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
private def c664 : Certificate 15 105 := .bad {1,5,12}
private def c665 : Certificate 15 105 := .bad {1,5,12}
private def c666 : Certificate 15 105 := .split 12 c663 c664 c665
private def c667 : Certificate 15 105 := .bad {0,4,11}
private def c668 : Certificate 15 105 := .bad {0,4,11}
private def c669 : Certificate 15 105 := .split 11 c666 c667 c668
private def c670 : Certificate 15 105 := .bad {3,4,5}
private def c671 : Certificate 15 105 := .bad {3,4,5}
private def c672 : Certificate 15 105 := .split 5 c669 c670 c671
private def c673 : Certificate 15 105 := .bad {3,4,5}
private def c674 : Certificate 15 105 := .bad {3,4,9}
private def c675 : Certificate 15 105 := .bad {3,4,9}
private def c676 : Certificate 15 105 := .bad {0,4,11}
private def c677 : Certificate 15 105 := .bad {0,4,11}
private def c678 : Certificate 15 105 := .bad {1,5,12}
private def c679 : Certificate 15 105 := .bad {1,5,12}
private def c680 : Certificate 15 105 := .bad {3,4,13}
private def c681 : Certificate 15 105 := .bad {3,4,13}
private def c682 : Certificate 15 105 := .bad {6,9,14}
private def c683 : Certificate 15 105 := .bad {6,9,14}
private def c684 : Certificate 15 105 := .leaf 93
private def c685 : Certificate 15 105 := .split 14 c682 c683 c684
private def c686 : Certificate 15 105 := .split 13 c680 c681 c685
private def c687 : Certificate 15 105 := .split 12 c678 c679 c686
private def c688 : Certificate 15 105 := .split 11 c676 c677 c687
private def c689 : Certificate 15 105 := .split 9 c674 c675 c688
private def c690 : Certificate 15 105 := .bad {3,4,5}
private def c691 : Certificate 15 105 := .split 5 c673 c689 c690
private def c692 : Certificate 15 105 := .bad {3,4,5}
private def c693 : Certificate 15 105 := .bad {3,4,5}
private def c694 : Certificate 15 105 := .bad {3,4,9}
private def c695 : Certificate 15 105 := .bad {3,4,9}
private def c696 : Certificate 15 105 := .bad {0,4,11}
private def c697 : Certificate 15 105 := .bad {1,5,12}
private def c698 : Certificate 15 105 := .bad {3,4,13}
private def c699 : Certificate 15 105 := .bad {3,4,13}
private def c700 : Certificate 15 105 := .bad {6,9,14}
private def c701 : Certificate 15 105 := .bad {6,9,14}
private def c702 : Certificate 15 105 := .leaf 18
private def c703 : Certificate 15 105 := .split 14 c700 c701 c702
private def c704 : Certificate 15 105 := .split 13 c698 c699 c703
private def c705 : Certificate 15 105 := .bad {1,5,12}
private def c706 : Certificate 15 105 := .split 12 c697 c704 c705
private def c707 : Certificate 15 105 := .bad {0,4,11}
private def c708 : Certificate 15 105 := .split 11 c696 c706 c707
private def c709 : Certificate 15 105 := .split 9 c694 c695 c708
private def c710 : Certificate 15 105 := .split 5 c692 c693 c709
private def c711 : Certificate 15 105 := .split 4 c672 c691 c710
private def c712 : Certificate 15 105 := .bad {0,3,10}
private def c713 : Certificate 15 105 := .bad {0,3,10}
private def c714 : Certificate 15 105 := .split 10 c711 c712 c713
private def c715 : Certificate 15 105 := .bad {0,3,10}
private def c716 : Certificate 15 105 := .bad {0,3,10}
private def c717 : Certificate 15 105 := .bad {3,4,5}
private def c718 : Certificate 15 105 := .bad {3,4,5}
private def c719 : Certificate 15 105 := .bad {3,4,9}
private def c720 : Certificate 15 105 := .bad {1,5,12}
private def c721 : Certificate 15 105 := .bad {3,4,13}
private def c722 : Certificate 15 105 := .bad {6,9,14}
private def c723 : Certificate 15 105 := .leaf 64
private def c724 : Certificate 15 105 := .bad {6,9,14}
private def c725 : Certificate 15 105 := .split 14 c722 c723 c724
private def c726 : Certificate 15 105 := .bad {3,4,13}
private def c727 : Certificate 15 105 := .split 13 c721 c725 c726
private def c728 : Certificate 15 105 := .bad {1,5,12}
private def c729 : Certificate 15 105 := .split 12 c720 c727 c728
private def c730 : Certificate 15 105 := .bad {0,4,11}
private def c731 : Certificate 15 105 := .bad {0,4,11}
private def c732 : Certificate 15 105 := .split 11 c729 c730 c731
private def c733 : Certificate 15 105 := .bad {3,4,9}
private def c734 : Certificate 15 105 := .split 9 c719 c732 c733
private def c735 : Certificate 15 105 := .split 5 c717 c718 c734
private def c736 : Certificate 15 105 := .bad {0,4,11}
private def c737 : Certificate 15 105 := .bad {0,4,11}
private def c738 : Certificate 15 105 := .leaf 58
private def c739 : Certificate 15 105 := .bad {3,5,13}
private def c740 : Certificate 15 105 := .bad {3,5,13}
private def c741 : Certificate 15 105 := .split 13 c738 c739 c740
private def c742 : Certificate 15 105 := .bad {1,5,12}
private def c743 : Certificate 15 105 := .bad {1,5,12}
private def c744 : Certificate 15 105 := .split 12 c741 c742 c743
private def c745 : Certificate 15 105 := .bad {1,5,12}
private def c746 : Certificate 15 105 := .bad {1,5,12}
private def c747 : Certificate 15 105 := .bad {3,5,13}
private def c748 : Certificate 15 105 := .bad {3,5,13}
private def c749 : Certificate 15 105 := .leaf 97
private def c750 : Certificate 15 105 := .split 13 c747 c748 c749
private def c751 : Certificate 15 105 := .split 12 c745 c746 c750
private def c752 : Certificate 15 105 := .bad {1,5,12}
private def c753 : Certificate 15 105 := .bad {3,5,13}
private def c754 : Certificate 15 105 := .leaf 37
private def c755 : Certificate 15 105 := .bad {3,5,13}
private def c756 : Certificate 15 105 := .split 13 c753 c754 c755
private def c757 : Certificate 15 105 := .bad {1,5,12}
private def c758 : Certificate 15 105 := .split 12 c752 c756 c757
private def c759 : Certificate 15 105 := .split 5 c744 c751 c758
private def c760 : Certificate 15 105 := .bad {6,9,14}
private def c761 : Certificate 15 105 := .bad {6,9,14}
private def c762 : Certificate 15 105 := .split 14 c759 c760 c761
private def c763 : Certificate 15 105 := .split 11 c736 c737 c762
private def c764 : Certificate 15 105 := .bad {3,4,9}
private def c765 : Certificate 15 105 := .bad {3,4,9}
private def c766 : Certificate 15 105 := .split 9 c763 c764 c765
private def c767 : Certificate 15 105 := .bad {3,4,5}
private def c768 : Certificate 15 105 := .bad {3,4,5}
private def c769 : Certificate 15 105 := .bad {3,4,9}
private def c770 : Certificate 15 105 := .bad {3,4,9}
private def c771 : Certificate 15 105 := .bad {0,4,11}
private def c772 : Certificate 15 105 := .bad {1,5,12}
private def c773 : Certificate 15 105 := .bad {3,4,13}
private def c774 : Certificate 15 105 := .bad {6,9,14}
private def c775 : Certificate 15 105 := .bad {6,9,14}
private def c776 : Certificate 15 105 := .leaf 20
private def c777 : Certificate 15 105 := .split 14 c774 c775 c776
private def c778 : Certificate 15 105 := .bad {3,4,13}
private def c779 : Certificate 15 105 := .split 13 c773 c777 c778
private def c780 : Certificate 15 105 := .bad {1,5,12}
private def c781 : Certificate 15 105 := .split 12 c772 c779 c780
private def c782 : Certificate 15 105 := .bad {0,4,11}
private def c783 : Certificate 15 105 := .split 11 c771 c781 c782
private def c784 : Certificate 15 105 := .split 9 c769 c770 c783
private def c785 : Certificate 15 105 := .split 5 c767 c768 c784
private def c786 : Certificate 15 105 := .split 4 c735 c766 c785
private def c787 : Certificate 15 105 := .split 10 c715 c716 c786
private def c788 : Certificate 15 105 := .bad {0,3,10}
private def c789 : Certificate 15 105 := .bad {3,4,5}
private def c790 : Certificate 15 105 := .bad {3,4,9}
private def c791 : Certificate 15 105 := .bad {1,5,12}
private def c792 : Certificate 15 105 := .bad {1,5,12}
private def c793 : Certificate 15 105 := .bad {3,4,13}
private def c794 : Certificate 15 105 := .bad {6,9,14}
private def c795 : Certificate 15 105 := .leaf 73
private def c796 : Certificate 15 105 := .bad {6,9,14}
private def c797 : Certificate 15 105 := .split 14 c794 c795 c796
private def c798 : Certificate 15 105 := .bad {3,4,13}
private def c799 : Certificate 15 105 := .split 13 c793 c797 c798
private def c800 : Certificate 15 105 := .split 12 c791 c792 c799
private def c801 : Certificate 15 105 := .bad {0,4,11}
private def c802 : Certificate 15 105 := .bad {0,4,11}
private def c803 : Certificate 15 105 := .split 11 c800 c801 c802
private def c804 : Certificate 15 105 := .bad {3,4,9}
private def c805 : Certificate 15 105 := .split 9 c790 c803 c804
private def c806 : Certificate 15 105 := .bad {3,4,5}
private def c807 : Certificate 15 105 := .split 5 c789 c805 c806
private def c808 : Certificate 15 105 := .bad {3,4,5}
private def c809 : Certificate 15 105 := .bad {3,4,9}
private def c810 : Certificate 15 105 := .bad {0,4,11}
private def c811 : Certificate 15 105 := .bad {0,4,11}
private def c812 : Certificate 15 105 := .bad {1,5,12}
private def c813 : Certificate 15 105 := .bad {1,5,12}
private def c814 : Certificate 15 105 := .bad {3,4,13}
private def c815 : Certificate 15 105 := .bad {3,4,13}
private def c816 : Certificate 15 105 := .bad {6,9,14}
private def c817 : Certificate 15 105 := .leaf 100
private def c818 : Certificate 15 105 := .bad {6,9,14}
private def c819 : Certificate 15 105 := .split 14 c816 c817 c818
private def c820 : Certificate 15 105 := .split 13 c814 c815 c819
private def c821 : Certificate 15 105 := .split 12 c812 c813 c820
private def c822 : Certificate 15 105 := .split 11 c810 c811 c821
private def c823 : Certificate 15 105 := .bad {3,4,9}
private def c824 : Certificate 15 105 := .split 9 c809 c822 c823
private def c825 : Certificate 15 105 := .bad {3,4,5}
private def c826 : Certificate 15 105 := .split 5 c808 c824 c825
private def c827 : Certificate 15 105 := .bad {0,4,11}
private def c828 : Certificate 15 105 := .leaf 49
private def c829 : Certificate 15 105 := .bad {6,9,14}
private def c830 : Certificate 15 105 := .bad {6,9,14}
private def c831 : Certificate 15 105 := .split 14 c828 c829 c830
private def c832 : Certificate 15 105 := .bad {1,5,12}
private def c833 : Certificate 15 105 := .bad {1,5,12}
private def c834 : Certificate 15 105 := .split 12 c831 c832 c833
private def c835 : Certificate 15 105 := .bad {3,5,9}
private def c836 : Certificate 15 105 := .bad {3,5,9}
private def c837 : Certificate 15 105 := .split 9 c834 c835 c836
private def c838 : Certificate 15 105 := .bad {3,5,9}
private def c839 : Certificate 15 105 := .bad {1,5,12}
private def c840 : Certificate 15 105 := .bad {1,5,12}
private def c841 : Certificate 15 105 := .bad {6,9,14}
private def c842 : Certificate 15 105 := .leaf 40
private def c843 : Certificate 15 105 := .bad {6,9,14}
private def c844 : Certificate 15 105 := .split 14 c841 c842 c843
private def c845 : Certificate 15 105 := .split 12 c839 c840 c844
private def c846 : Certificate 15 105 := .bad {3,5,9}
private def c847 : Certificate 15 105 := .split 9 c838 c845 c846
private def c848 : Certificate 15 105 := .bad {3,5,9}
private def c849 : Certificate 15 105 := .bad {3,5,9}
private def c850 : Certificate 15 105 := .bad {1,5,12}
private def c851 : Certificate 15 105 := .bad {6,9,14}
private def c852 : Certificate 15 105 := .bad {6,9,14}
private def c853 : Certificate 15 105 := .leaf 19
private def c854 : Certificate 15 105 := .split 14 c851 c852 c853
private def c855 : Certificate 15 105 := .bad {1,5,12}
private def c856 : Certificate 15 105 := .split 12 c850 c854 c855
private def c857 : Certificate 15 105 := .split 9 c848 c849 c856
private def c858 : Certificate 15 105 := .split 5 c837 c847 c857
private def c859 : Certificate 15 105 := .bad {3,4,13}
private def c860 : Certificate 15 105 := .bad {3,4,13}
private def c861 : Certificate 15 105 := .split 13 c858 c859 c860
private def c862 : Certificate 15 105 := .bad {0,4,11}
private def c863 : Certificate 15 105 := .split 11 c827 c861 c862
private def c864 : Certificate 15 105 := .split 4 c807 c826 c863
private def c865 : Certificate 15 105 := .bad {0,3,10}
private def c866 : Certificate 15 105 := .split 10 c788 c864 c865
private def c867 : Certificate 15 105 := .split 3 c714 c787 c866
private def c868 : Certificate 15 105 := .bad {1,2,8}
private def c869 : Certificate 15 105 := .bad {1,2,8}
private def c870 : Certificate 15 105 := .split 8 c867 c868 c869
private def c871 : Certificate 15 105 := .bad {0,2,4}
private def c872 : Certificate 15 105 := .bad {0,2,4}
private def c873 : Certificate 15 105 := .bad {1,2,5}
private def c874 : Certificate 15 105 := .bad {1,2,5}
private def c875 : Certificate 15 105 := .bad {1,2,8}
private def c876 : Certificate 15 105 := .bad {1,2,8}
private def c877 : Certificate 15 105 := .bad {4,5,9}
private def c878 : Certificate 15 105 := .bad {4,5,9}
private def c879 : Certificate 15 105 := .bad {0,2,11}
private def c880 : Certificate 15 105 := .bad {1,2,12}
private def c881 : Certificate 15 105 := .bad {6,8,14}
private def c882 : Certificate 15 105 := .bad {6,8,14}
private def c883 : Certificate 15 105 := .bad {3,4,13}
private def c884 : Certificate 15 105 := .bad {3,4,13}
private def c885 : Certificate 15 105 := .leaf 12
private def c886 : Certificate 15 105 := .split 13 c883 c884 c885
private def c887 : Certificate 15 105 := .bad {0,3,10}
private def c888 : Certificate 15 105 := .bad {0,3,10}
private def c889 : Certificate 15 105 := .split 10 c886 c887 c888
private def c890 : Certificate 15 105 := .bad {0,3,10}
private def c891 : Certificate 15 105 := .bad {0,3,10}
private def c892 : Certificate 15 105 := .bad {3,4,13}
private def c893 : Certificate 15 105 := .leaf 14
private def c894 : Certificate 15 105 := .bad {3,4,13}
private def c895 : Certificate 15 105 := .split 13 c892 c893 c894
private def c896 : Certificate 15 105 := .split 10 c890 c891 c895
private def c897 : Certificate 15 105 := .bad {0,3,10}
private def c898 : Certificate 15 105 := .leaf 13
private def c899 : Certificate 15 105 := .bad {3,4,13}
private def c900 : Certificate 15 105 := .bad {3,4,13}
private def c901 : Certificate 15 105 := .split 13 c898 c899 c900
private def c902 : Certificate 15 105 := .bad {0,3,10}
private def c903 : Certificate 15 105 := .split 10 c897 c901 c902
private def c904 : Certificate 15 105 := .split 3 c889 c896 c903
private def c905 : Certificate 15 105 := .split 14 c881 c882 c904
private def c906 : Certificate 15 105 := .bad {1,2,12}
private def c907 : Certificate 15 105 := .split 12 c880 c905 c906
private def c908 : Certificate 15 105 := .bad {0,2,11}
private def c909 : Certificate 15 105 := .split 11 c879 c907 c908
private def c910 : Certificate 15 105 := .split 9 c877 c878 c909
private def c911 : Certificate 15 105 := .split 8 c875 c876 c910
private def c912 : Certificate 15 105 := .split 5 c873 c874 c911
private def c913 : Certificate 15 105 := .split 4 c871 c872 c912
private def c914 : Certificate 15 105 := .split 2 c641 c870 c913
private def c915 : Certificate 15 105 := .bad {0,1,6}
private def c916 : Certificate 15 105 := .bad {0,1,6}
private def c917 : Certificate 15 105 := .split 6 c914 c915 c916
private def c918 : Certificate 15 105 := .bad {0,1,3}
private def c919 : Certificate 15 105 := .bad {0,1,3}
private def c920 : Certificate 15 105 := .bad {0,1,6}
private def c921 : Certificate 15 105 := .bad {0,1,6}
private def c922 : Certificate 15 105 := .bad {0,1,10}
private def c923 : Certificate 15 105 := .bad {0,2,4}
private def c924 : Certificate 15 105 := .bad {0,2,4}
private def c925 : Certificate 15 105 := .bad {1,2,5}
private def c926 : Certificate 15 105 := .bad {1,2,8}
private def c927 : Certificate 15 105 := .bad {3,5,9}
private def c928 : Certificate 15 105 := .bad {0,2,11}
private def c929 : Certificate 15 105 := .bad {1,2,12}
private def c930 : Certificate 15 105 := .bad {10,12,14}
private def c931 : Certificate 15 105 := .bad {10,12,14}
private def c932 : Certificate 15 105 := .leaf 80
private def c933 : Certificate 15 105 := .split 14 c930 c931 c932
private def c934 : Certificate 15 105 := .bad {3,4,13}
private def c935 : Certificate 15 105 := .bad {3,4,13}
private def c936 : Certificate 15 105 := .split 13 c933 c934 c935
private def c937 : Certificate 15 105 := .bad {1,2,12}
private def c938 : Certificate 15 105 := .split 12 c929 c936 c937
private def c939 : Certificate 15 105 := .bad {0,2,11}
private def c940 : Certificate 15 105 := .split 11 c928 c938 c939
private def c941 : Certificate 15 105 := .bad {3,5,9}
private def c942 : Certificate 15 105 := .split 9 c927 c940 c941
private def c943 : Certificate 15 105 := .bad {1,2,8}
private def c944 : Certificate 15 105 := .split 8 c926 c942 c943
private def c945 : Certificate 15 105 := .bad {1,2,5}
private def c946 : Certificate 15 105 := .split 5 c925 c944 c945
private def c947 : Certificate 15 105 := .split 4 c923 c924 c946
private def c948 : Certificate 15 105 := .bad {1,2,5}
private def c949 : Certificate 15 105 := .bad {1,2,8}
private def c950 : Certificate 15 105 := .bad {3,5,9}
private def c951 : Certificate 15 105 := .bad {1,2,12}
private def c952 : Certificate 15 105 := .bad {1,2,12}
private def c953 : Certificate 15 105 := .bad {10,12,14}
private def c954 : Certificate 15 105 := .bad {3,4,13}
private def c955 : Certificate 15 105 := .leaf 74
private def c956 : Certificate 15 105 := .bad {3,4,13}
private def c957 : Certificate 15 105 := .split 13 c954 c955 c956
private def c958 : Certificate 15 105 := .bad {0,4,11}
private def c959 : Certificate 15 105 := .bad {0,4,11}
private def c960 : Certificate 15 105 := .split 11 c957 c958 c959
private def c961 : Certificate 15 105 := .bad {0,4,11}
private def c962 : Certificate 15 105 := .bad {0,4,11}
private def c963 : Certificate 15 105 := .bad {3,4,13}
private def c964 : Certificate 15 105 := .bad {3,4,13}
private def c965 : Certificate 15 105 := .leaf 101
private def c966 : Certificate 15 105 := .split 13 c963 c964 c965
private def c967 : Certificate 15 105 := .split 11 c961 c962 c966
private def c968 : Certificate 15 105 := .bad {0,4,11}
private def c969 : Certificate 15 105 := .leaf 41
private def c970 : Certificate 15 105 := .bad {3,4,13}
private def c971 : Certificate 15 105 := .bad {3,4,13}
private def c972 : Certificate 15 105 := .split 13 c969 c970 c971
private def c973 : Certificate 15 105 := .bad {0,4,11}
private def c974 : Certificate 15 105 := .split 11 c968 c972 c973
private def c975 : Certificate 15 105 := .split 4 c960 c967 c974
private def c976 : Certificate 15 105 := .bad {10,12,14}
private def c977 : Certificate 15 105 := .split 14 c953 c975 c976
private def c978 : Certificate 15 105 := .split 12 c951 c952 c977
private def c979 : Certificate 15 105 := .bad {3,5,9}
private def c980 : Certificate 15 105 := .split 9 c950 c978 c979
private def c981 : Certificate 15 105 := .bad {1,2,8}
private def c982 : Certificate 15 105 := .split 8 c949 c980 c981
private def c983 : Certificate 15 105 := .bad {1,2,5}
private def c984 : Certificate 15 105 := .split 5 c948 c982 c983
private def c985 : Certificate 15 105 := .bad {0,2,4}
private def c986 : Certificate 15 105 := .bad {0,2,4}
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
private def c1010 : Certificate 15 105 := .bad {10,12,14}
private def c1011 : Certificate 15 105 := .bad {10,12,14}
private def c1012 : Certificate 15 105 := .split 14 c1009 c1010 c1011
private def c1013 : Certificate 15 105 := .bad {3,4,13}
private def c1014 : Certificate 15 105 := .bad {3,4,13}
private def c1015 : Certificate 15 105 := .split 13 c1012 c1013 c1014
private def c1016 : Certificate 15 105 := .bad {1,2,12}
private def c1017 : Certificate 15 105 := .bad {1,2,12}
private def c1018 : Certificate 15 105 := .split 12 c1015 c1016 c1017
private def c1019 : Certificate 15 105 := .bad {0,2,11}
private def c1020 : Certificate 15 105 := .split 11 c987 c1018 c1019
private def c1021 : Certificate 15 105 := .split 4 c985 c986 c1020
private def c1022 : Certificate 15 105 := .split 2 c947 c984 c1021
private def c1023 : Certificate 15 105 := .bad {0,1,10}
private def c1024 : Certificate 15 105 := .split 10 c922 c1022 c1023
private def c1025 : Certificate 15 105 := .split 6 c920 c921 c1024
private def c1026 : Certificate 15 105 := .split 3 c918 c919 c1025
private def c1027 : Certificate 15 105 := .split 1 c598 c917 c1026
private def c1028 : Certificate 15 105 := .bad {0,1,3}
private def c1029 : Certificate 15 105 := .bad {0,1,6}
private def c1030 : Certificate 15 105 := .bad {0,1,10}
private def c1031 : Certificate 15 105 := .bad {0,2,4}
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
private def c1060 : Certificate 15 105 := .bad {3,4,9}
private def c1061 : Certificate 15 105 := .bad {3,4,9}
private def c1062 : Certificate 15 105 := .split 9 c1059 c1060 c1061
private def c1063 : Certificate 15 105 := .bad {1,2,5}
private def c1064 : Certificate 15 105 := .bad {1,2,5}
private def c1065 : Certificate 15 105 := .split 5 c1062 c1063 c1064
private def c1066 : Certificate 15 105 := .bad {0,2,4}
private def c1067 : Certificate 15 105 := .split 4 c1031 c1065 c1066
private def c1068 : Certificate 15 105 := .bad {0,2,4}
private def c1069 : Certificate 15 105 := .bad {1,2,5}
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
private def c1085 : Certificate 15 105 := .bad {3,4,9}
private def c1086 : Certificate 15 105 := .bad {3,4,9}
private def c1087 : Certificate 15 105 := .split 9 c1084 c1085 c1086
private def c1088 : Certificate 15 105 := .split 8 c1070 c1071 c1087
private def c1089 : Certificate 15 105 := .bad {1,2,5}
private def c1090 : Certificate 15 105 := .split 5 c1069 c1088 c1089
private def c1091 : Certificate 15 105 := .bad {0,2,4}
private def c1092 : Certificate 15 105 := .split 4 c1068 c1090 c1091
private def c1093 : Certificate 15 105 := .bad {1,2,5}
private def c1094 : Certificate 15 105 := .bad {1,2,5}
private def c1095 : Certificate 15 105 := .bad {1,2,8}
private def c1096 : Certificate 15 105 := .bad {1,2,8}
private def c1097 : Certificate 15 105 := .bad {1,2,12}
private def c1098 : Certificate 15 105 := .bad {1,2,12}
private def c1099 : Certificate 15 105 := .bad {3,5,13}
private def c1100 : Certificate 15 105 := .bad {6,8,14}
private def c1101 : Certificate 15 105 := .bad {3,4,9}
private def c1102 : Certificate 15 105 := .leaf 60
private def c1103 : Certificate 15 105 := .bad {3,4,9}
private def c1104 : Certificate 15 105 := .split 9 c1101 c1102 c1103
private def c1105 : Certificate 15 105 := .leaf 21
private def c1106 : Certificate 15 105 := .bad {3,4,9}
private def c1107 : Certificate 15 105 := .bad {3,4,9}
private def c1108 : Certificate 15 105 := .split 9 c1105 c1106 c1107
private def c1109 : Certificate 15 105 := .bad {3,4,9}
private def c1110 : Certificate 15 105 := .bad {3,4,9}
private def c1111 : Certificate 15 105 := .leaf 9
private def c1112 : Certificate 15 105 := .split 9 c1109 c1110 c1111
private def c1113 : Certificate 15 105 := .split 4 c1104 c1108 c1112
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
private def c1135 : Certificate 15 105 := .bad {0,2,4}
private def c1136 : Certificate 15 105 := .bad {1,2,5}
private def c1137 : Certificate 15 105 := .bad {1,2,5}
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
private def c1152 : Certificate 15 105 := .bad {3,4,9}
private def c1153 : Certificate 15 105 := .bad {3,4,9}
private def c1154 : Certificate 15 105 := .split 9 c1151 c1152 c1153
private def c1155 : Certificate 15 105 := .bad {1,2,8}
private def c1156 : Certificate 15 105 := .split 8 c1138 c1154 c1155
private def c1157 : Certificate 15 105 := .split 5 c1136 c1137 c1156
private def c1158 : Certificate 15 105 := .bad {0,2,4}
private def c1159 : Certificate 15 105 := .split 4 c1135 c1157 c1158
private def c1160 : Certificate 15 105 := .bad {0,2,4}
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
private def c1189 : Certificate 15 105 := .bad {3,4,9}
private def c1190 : Certificate 15 105 := .bad {3,4,9}
private def c1191 : Certificate 15 105 := .split 9 c1188 c1189 c1190
private def c1192 : Certificate 15 105 := .bad {1,2,8}
private def c1193 : Certificate 15 105 := .bad {1,2,8}
private def c1194 : Certificate 15 105 := .split 8 c1191 c1192 c1193
private def c1195 : Certificate 15 105 := .bad {0,2,4}
private def c1196 : Certificate 15 105 := .split 4 c1160 c1194 c1195
private def c1197 : Certificate 15 105 := .bad {1,2,5}
private def c1198 : Certificate 15 105 := .bad {1,2,5}
private def c1199 : Certificate 15 105 := .bad {1,2,8}
private def c1200 : Certificate 15 105 := .bad {1,2,8}
private def c1201 : Certificate 15 105 := .bad {1,2,12}
private def c1202 : Certificate 15 105 := .bad {3,5,13}
private def c1203 : Certificate 15 105 := .bad {6,8,14}
private def c1204 : Certificate 15 105 := .bad {3,4,9}
private def c1205 : Certificate 15 105 := .leaf 62
private def c1206 : Certificate 15 105 := .bad {3,4,9}
private def c1207 : Certificate 15 105 := .split 9 c1204 c1205 c1206
private def c1208 : Certificate 15 105 := .leaf 23
private def c1209 : Certificate 15 105 := .bad {3,4,9}
private def c1210 : Certificate 15 105 := .bad {3,4,9}
private def c1211 : Certificate 15 105 := .split 9 c1208 c1209 c1210
private def c1212 : Certificate 15 105 := .bad {3,4,9}
private def c1213 : Certificate 15 105 := .bad {3,4,9}
private def c1214 : Certificate 15 105 := .leaf 11
private def c1215 : Certificate 15 105 := .split 9 c1212 c1213 c1214
private def c1216 : Certificate 15 105 := .split 4 c1207 c1211 c1215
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
private def c1234 : Certificate 15 105 := .bad {0,2,4}
private def c1235 : Certificate 15 105 := .bad {1,2,5}
private def c1236 : Certificate 15 105 := .bad {1,2,8}
private def c1237 : Certificate 15 105 := .bad {0,2,11}
private def c1238 : Certificate 15 105 := .bad {1,2,12}
private def c1239 : Certificate 15 105 := .bad {4,5,13}
private def c1240 : Certificate 15 105 := .bad {4,5,13}
private def c1241 : Certificate 15 105 := .bad {10,11,14}
private def c1242 : Certificate 15 105 := .bad {10,11,14}
private def c1243 : Certificate 15 105 := .bad {3,4,9}
private def c1244 : Certificate 15 105 := .bad {3,4,9}
private def c1245 : Certificate 15 105 := .leaf 87
private def c1246 : Certificate 15 105 := .split 9 c1243 c1244 c1245
private def c1247 : Certificate 15 105 := .bad {0,3,6}
private def c1248 : Certificate 15 105 := .bad {0,3,6}
private def c1249 : Certificate 15 105 := .split 6 c1246 c1247 c1248
private def c1250 : Certificate 15 105 := .bad {0,3,6}
private def c1251 : Certificate 15 105 := .leaf 88
private def c1252 : Certificate 15 105 := .bad {3,4,9}
private def c1253 : Certificate 15 105 := .bad {3,4,9}
private def c1254 : Certificate 15 105 := .split 9 c1251 c1252 c1253
private def c1255 : Certificate 15 105 := .bad {0,3,6}
private def c1256 : Certificate 15 105 := .split 6 c1250 c1254 c1255
private def c1257 : Certificate 15 105 := .bad {0,3,6}
private def c1258 : Certificate 15 105 := .bad {0,3,6}
private def c1259 : Certificate 15 105 := .bad {3,4,9}
private def c1260 : Certificate 15 105 := .leaf 89
private def c1261 : Certificate 15 105 := .bad {3,4,9}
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
private def c1273 : Certificate 15 105 := .bad {1,2,5}
private def c1274 : Certificate 15 105 := .split 5 c1235 c1272 c1273
private def c1275 : Certificate 15 105 := .bad {0,2,4}
private def c1276 : Certificate 15 105 := .split 4 c1234 c1274 c1275
private def c1277 : Certificate 15 105 := .bad {0,2,4}
private def c1278 : Certificate 15 105 := .bad {1,2,5}
private def c1279 : Certificate 15 105 := .bad {1,2,8}
private def c1280 : Certificate 15 105 := .bad {0,2,11}
private def c1281 : Certificate 15 105 := .bad {0,2,11}
private def c1282 : Certificate 15 105 := .bad {1,2,12}
private def c1283 : Certificate 15 105 := .bad {1,2,12}
private def c1284 : Certificate 15 105 := .bad {4,5,13}
private def c1285 : Certificate 15 105 := .bad {4,5,13}
private def c1286 : Certificate 15 105 := .bad {10,11,14}
private def c1287 : Certificate 15 105 := .bad {10,11,14}
private def c1288 : Certificate 15 105 := .bad {3,4,9}
private def c1289 : Certificate 15 105 := .bad {3,4,9}
private def c1290 : Certificate 15 105 := .leaf 102
private def c1291 : Certificate 15 105 := .split 9 c1288 c1289 c1290
private def c1292 : Certificate 15 105 := .bad {0,3,6}
private def c1293 : Certificate 15 105 := .bad {0,3,6}
private def c1294 : Certificate 15 105 := .split 6 c1291 c1292 c1293
private def c1295 : Certificate 15 105 := .bad {0,3,6}
private def c1296 : Certificate 15 105 := .leaf 103
private def c1297 : Certificate 15 105 := .bad {3,4,9}
private def c1298 : Certificate 15 105 := .bad {3,4,9}
private def c1299 : Certificate 15 105 := .split 9 c1296 c1297 c1298
private def c1300 : Certificate 15 105 := .bad {0,3,6}
private def c1301 : Certificate 15 105 := .split 6 c1295 c1299 c1300
private def c1302 : Certificate 15 105 := .bad {0,3,6}
private def c1303 : Certificate 15 105 := .bad {0,3,6}
private def c1304 : Certificate 15 105 := .bad {3,4,9}
private def c1305 : Certificate 15 105 := .leaf 104
private def c1306 : Certificate 15 105 := .bad {3,4,9}
private def c1307 : Certificate 15 105 := .split 9 c1304 c1305 c1306
private def c1308 : Certificate 15 105 := .split 6 c1302 c1303 c1307
private def c1309 : Certificate 15 105 := .split 3 c1294 c1301 c1308
private def c1310 : Certificate 15 105 := .split 14 c1286 c1287 c1309
private def c1311 : Certificate 15 105 := .split 13 c1284 c1285 c1310
private def c1312 : Certificate 15 105 := .split 12 c1282 c1283 c1311
private def c1313 : Certificate 15 105 := .split 11 c1280 c1281 c1312
private def c1314 : Certificate 15 105 := .bad {1,2,8}
private def c1315 : Certificate 15 105 := .split 8 c1279 c1313 c1314
private def c1316 : Certificate 15 105 := .bad {1,2,5}
private def c1317 : Certificate 15 105 := .split 5 c1278 c1315 c1316
private def c1318 : Certificate 15 105 := .bad {0,2,4}
private def c1319 : Certificate 15 105 := .split 4 c1277 c1317 c1318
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
private def c1342 : Certificate 15 105 := .bad {1,5,8}
private def c1343 : Certificate 15 105 := .bad {1,5,8}
private def c1344 : Certificate 15 105 := .split 8 c1341 c1342 c1343
private def c1345 : Certificate 15 105 := .bad {3,4,5}
private def c1346 : Certificate 15 105 := .bad {3,4,5}
private def c1347 : Certificate 15 105 := .split 5 c1344 c1345 c1346
private def c1348 : Certificate 15 105 := .bad {3,4,5}
private def c1349 : Certificate 15 105 := .bad {1,5,8}
private def c1350 : Certificate 15 105 := .bad {3,4,9}
private def c1351 : Certificate 15 105 := .bad {3,4,9}
private def c1352 : Certificate 15 105 := .bad {3,4,13}
private def c1353 : Certificate 15 105 := .bad {3,4,13}
private def c1354 : Certificate 15 105 := .bad {6,8,14}
private def c1355 : Certificate 15 105 := .bad {6,8,14}
private def c1356 : Certificate 15 105 := .leaf 42
private def c1357 : Certificate 15 105 := .split 14 c1354 c1355 c1356
private def c1358 : Certificate 15 105 := .split 13 c1352 c1353 c1357
private def c1359 : Certificate 15 105 := .split 9 c1350 c1351 c1358
private def c1360 : Certificate 15 105 := .bad {1,5,8}
private def c1361 : Certificate 15 105 := .split 8 c1349 c1359 c1360
private def c1362 : Certificate 15 105 := .bad {3,4,5}
private def c1363 : Certificate 15 105 := .split 5 c1348 c1361 c1362
private def c1364 : Certificate 15 105 := .bad {3,4,5}
private def c1365 : Certificate 15 105 := .bad {3,4,5}
private def c1366 : Certificate 15 105 := .bad {1,5,8}
private def c1367 : Certificate 15 105 := .bad {1,5,8}
private def c1368 : Certificate 15 105 := .bad {3,4,9}
private def c1369 : Certificate 15 105 := .bad {3,4,9}
private def c1370 : Certificate 15 105 := .bad {3,4,13}
private def c1371 : Certificate 15 105 := .bad {3,4,13}
private def c1372 : Certificate 15 105 := .bad {6,8,14}
private def c1373 : Certificate 15 105 := .bad {6,8,14}
private def c1374 : Certificate 15 105 := .leaf 3
private def c1375 : Certificate 15 105 := .split 14 c1372 c1373 c1374
private def c1376 : Certificate 15 105 := .split 13 c1370 c1371 c1375
private def c1377 : Certificate 15 105 := .split 9 c1368 c1369 c1376
private def c1378 : Certificate 15 105 := .split 8 c1366 c1367 c1377
private def c1379 : Certificate 15 105 := .split 5 c1364 c1365 c1378
private def c1380 : Certificate 15 105 := .split 4 c1347 c1363 c1379
private def c1381 : Certificate 15 105 := .bad {0,3,6}
private def c1382 : Certificate 15 105 := .bad {0,3,6}
private def c1383 : Certificate 15 105 := .split 6 c1380 c1381 c1382
private def c1384 : Certificate 15 105 := .bad {0,3,6}
private def c1385 : Certificate 15 105 := .bad {3,4,5}
private def c1386 : Certificate 15 105 := .bad {3,4,5}
private def c1387 : Certificate 15 105 := .bad {1,5,8}
private def c1388 : Certificate 15 105 := .bad {1,5,8}
private def c1389 : Certificate 15 105 := .bad {3,4,9}
private def c1390 : Certificate 15 105 := .bad {3,4,13}
private def c1391 : Certificate 15 105 := .bad {6,8,14}
private def c1392 : Certificate 15 105 := .leaf 61
private def c1393 : Certificate 15 105 := .bad {6,8,14}
private def c1394 : Certificate 15 105 := .split 14 c1391 c1392 c1393
private def c1395 : Certificate 15 105 := .bad {3,4,13}
private def c1396 : Certificate 15 105 := .split 13 c1390 c1394 c1395
private def c1397 : Certificate 15 105 := .bad {3,4,9}
private def c1398 : Certificate 15 105 := .split 9 c1389 c1396 c1397
private def c1399 : Certificate 15 105 := .split 8 c1387 c1388 c1398
private def c1400 : Certificate 15 105 := .split 5 c1385 c1386 c1399
private def c1401 : Certificate 15 105 := .leaf 50
private def c1402 : Certificate 15 105 := .bad {6,8,14}
private def c1403 : Certificate 15 105 := .bad {6,8,14}
private def c1404 : Certificate 15 105 := .split 14 c1401 c1402 c1403
private def c1405 : Certificate 15 105 := .bad {3,5,13}
private def c1406 : Certificate 15 105 := .bad {3,5,13}
private def c1407 : Certificate 15 105 := .split 13 c1404 c1405 c1406
private def c1408 : Certificate 15 105 := .bad {1,5,8}
private def c1409 : Certificate 15 105 := .bad {1,5,8}
private def c1410 : Certificate 15 105 := .split 8 c1407 c1408 c1409
private def c1411 : Certificate 15 105 := .bad {1,5,8}
private def c1412 : Certificate 15 105 := .bad {3,5,13}
private def c1413 : Certificate 15 105 := .bad {3,5,13}
private def c1414 : Certificate 15 105 := .bad {6,8,14}
private def c1415 : Certificate 15 105 := .bad {6,8,14}
private def c1416 : Certificate 15 105 := .leaf 43
private def c1417 : Certificate 15 105 := .split 14 c1414 c1415 c1416
private def c1418 : Certificate 15 105 := .split 13 c1412 c1413 c1417
private def c1419 : Certificate 15 105 := .bad {1,5,8}
private def c1420 : Certificate 15 105 := .split 8 c1411 c1418 c1419
private def c1421 : Certificate 15 105 := .bad {1,5,8}
private def c1422 : Certificate 15 105 := .bad {1,5,8}
private def c1423 : Certificate 15 105 := .bad {3,5,13}
private def c1424 : Certificate 15 105 := .bad {6,8,14}
private def c1425 : Certificate 15 105 := .leaf 22
private def c1426 : Certificate 15 105 := .bad {6,8,14}
private def c1427 : Certificate 15 105 := .split 14 c1424 c1425 c1426
private def c1428 : Certificate 15 105 := .bad {3,5,13}
private def c1429 : Certificate 15 105 := .split 13 c1423 c1427 c1428
private def c1430 : Certificate 15 105 := .split 8 c1421 c1422 c1429
private def c1431 : Certificate 15 105 := .split 5 c1410 c1420 c1430
private def c1432 : Certificate 15 105 := .bad {3,4,9}
private def c1433 : Certificate 15 105 := .bad {3,4,9}
private def c1434 : Certificate 15 105 := .split 9 c1431 c1432 c1433
private def c1435 : Certificate 15 105 := .bad {3,4,5}
private def c1436 : Certificate 15 105 := .bad {3,4,5}
private def c1437 : Certificate 15 105 := .bad {1,5,8}
private def c1438 : Certificate 15 105 := .bad {1,5,8}
private def c1439 : Certificate 15 105 := .bad {3,4,9}
private def c1440 : Certificate 15 105 := .bad {3,4,9}
private def c1441 : Certificate 15 105 := .bad {3,4,13}
private def c1442 : Certificate 15 105 := .bad {6,8,14}
private def c1443 : Certificate 15 105 := .leaf 10
private def c1444 : Certificate 15 105 := .bad {6,8,14}
private def c1445 : Certificate 15 105 := .split 14 c1442 c1443 c1444
private def c1446 : Certificate 15 105 := .bad {3,4,13}
private def c1447 : Certificate 15 105 := .split 13 c1441 c1445 c1446
private def c1448 : Certificate 15 105 := .split 9 c1439 c1440 c1447
private def c1449 : Certificate 15 105 := .split 8 c1437 c1438 c1448
private def c1450 : Certificate 15 105 := .split 5 c1435 c1436 c1449
private def c1451 : Certificate 15 105 := .split 4 c1400 c1434 c1450
private def c1452 : Certificate 15 105 := .bad {0,3,6}
private def c1453 : Certificate 15 105 := .split 6 c1384 c1451 c1452
private def c1454 : Certificate 15 105 := .bad {0,3,6}
private def c1455 : Certificate 15 105 := .bad {0,3,6}
private def c1456 : Certificate 15 105 := .bad {3,4,5}
private def c1457 : Certificate 15 105 := .bad {1,5,8}
private def c1458 : Certificate 15 105 := .bad {3,4,9}
private def c1459 : Certificate 15 105 := .bad {3,4,13}
private def c1460 : Certificate 15 105 := .bad {10,13,14}
private def c1461 : Certificate 15 105 := .leaf 65
private def c1462 : Certificate 15 105 := .bad {10,13,14}
private def c1463 : Certificate 15 105 := .split 14 c1460 c1461 c1462
private def c1464 : Certificate 15 105 := .bad {3,4,13}
private def c1465 : Certificate 15 105 := .split 13 c1459 c1463 c1464
private def c1466 : Certificate 15 105 := .bad {3,4,9}
private def c1467 : Certificate 15 105 := .split 9 c1458 c1465 c1466
private def c1468 : Certificate 15 105 := .bad {1,5,8}
private def c1469 : Certificate 15 105 := .split 8 c1457 c1467 c1468
private def c1470 : Certificate 15 105 := .bad {3,4,5}
private def c1471 : Certificate 15 105 := .split 5 c1456 c1469 c1470
private def c1472 : Certificate 15 105 := .bad {3,4,5}
private def c1473 : Certificate 15 105 := .bad {1,5,8}
private def c1474 : Certificate 15 105 := .bad {3,4,9}
private def c1475 : Certificate 15 105 := .bad {3,4,13}
private def c1476 : Certificate 15 105 := .bad {3,4,13}
private def c1477 : Certificate 15 105 := .bad {10,13,14}
private def c1478 : Certificate 15 105 := .bad {10,13,14}
private def c1479 : Certificate 15 105 := .leaf 44
private def c1480 : Certificate 15 105 := .split 14 c1477 c1478 c1479
private def c1481 : Certificate 15 105 := .split 13 c1475 c1476 c1480
private def c1482 : Certificate 15 105 := .bad {3,4,9}
private def c1483 : Certificate 15 105 := .split 9 c1474 c1481 c1482
private def c1484 : Certificate 15 105 := .bad {1,5,8}
private def c1485 : Certificate 15 105 := .split 8 c1473 c1483 c1484
private def c1486 : Certificate 15 105 := .bad {3,4,5}
private def c1487 : Certificate 15 105 := .split 5 c1472 c1485 c1486
private def c1488 : Certificate 15 105 := .leaf 46
private def c1489 : Certificate 15 105 := .bad {3,5,9}
private def c1490 : Certificate 15 105 := .bad {3,5,9}
private def c1491 : Certificate 15 105 := .split 9 c1488 c1489 c1490
private def c1492 : Certificate 15 105 := .bad {1,5,8}
private def c1493 : Certificate 15 105 := .bad {1,5,8}
private def c1494 : Certificate 15 105 := .split 8 c1491 c1492 c1493
private def c1495 : Certificate 15 105 := .bad {1,5,8}
private def c1496 : Certificate 15 105 := .bad {3,5,9}
private def c1497 : Certificate 15 105 := .leaf 25
private def c1498 : Certificate 15 105 := .bad {3,5,9}
private def c1499 : Certificate 15 105 := .split 9 c1496 c1497 c1498
private def c1500 : Certificate 15 105 := .bad {1,5,8}
private def c1501 : Certificate 15 105 := .split 8 c1495 c1499 c1500
private def c1502 : Certificate 15 105 := .bad {1,5,8}
private def c1503 : Certificate 15 105 := .bad {1,5,8}
private def c1504 : Certificate 15 105 := .bad {3,5,9}
private def c1505 : Certificate 15 105 := .bad {3,5,9}
private def c1506 : Certificate 15 105 := .leaf 7
private def c1507 : Certificate 15 105 := .split 9 c1504 c1505 c1506
private def c1508 : Certificate 15 105 := .split 8 c1502 c1503 c1507
private def c1509 : Certificate 15 105 := .split 5 c1494 c1501 c1508
private def c1510 : Certificate 15 105 := .bad {10,13,14}
private def c1511 : Certificate 15 105 := .bad {10,13,14}
private def c1512 : Certificate 15 105 := .split 14 c1509 c1510 c1511
private def c1513 : Certificate 15 105 := .bad {3,4,13}
private def c1514 : Certificate 15 105 := .bad {3,4,13}
private def c1515 : Certificate 15 105 := .split 13 c1512 c1513 c1514
private def c1516 : Certificate 15 105 := .split 4 c1471 c1487 c1515
private def c1517 : Certificate 15 105 := .split 6 c1454 c1455 c1516
private def c1518 : Certificate 15 105 := .split 3 c1383 c1453 c1517
private def c1519 : Certificate 15 105 := .bad {1,2,12}
private def c1520 : Certificate 15 105 := .bad {1,2,12}
private def c1521 : Certificate 15 105 := .split 12 c1518 c1519 c1520
private def c1522 : Certificate 15 105 := .bad {0,2,11}
private def c1523 : Certificate 15 105 := .bad {0,2,11}
private def c1524 : Certificate 15 105 := .split 11 c1521 c1522 c1523
private def c1525 : Certificate 15 105 := .split 2 c1276 c1319 c1524
private def c1526 : Certificate 15 105 := .bad {0,1,10}
private def c1527 : Certificate 15 105 := .bad {0,1,10}
private def c1528 : Certificate 15 105 := .split 10 c1525 c1526 c1527
private def c1529 : Certificate 15 105 := .split 1 c1130 c1233 c1528
private def c1530 : Certificate 15 105 := .split 0 c489 c1027 c1529

def SixHole7Certificate : Certificate 15 105 := c1530

private def p1530 : Fin 15 → Option (Fin 3) := fun _ => none
private def p489 : Fin 15 → Option (Fin 3) := Function.update p1530 0 (some 0)
private def p282 : Fin 15 → Option (Fin 3) := Function.update p489 1 (some 0)
private def p279 : Fin 15 → Option (Fin 3) := Function.update p282 3 (some 0)
private def p192 : Fin 15 → Option (Fin 3) := Function.update p279 2 (some 0)
private def p189 : Fin 15 → Option (Fin 3) := Function.update p192 4 (some 0)
private def p186 : Fin 15 → Option (Fin 3) := Function.update p189 5 (some 0)
private def p63 : Fin 15 → Option (Fin 3) := Function.update p186 6 (some 0)
private def p60 : Fin 15 → Option (Fin 3) := Function.update p63 10 (some 0)
private def p27 : Fin 15 → Option (Fin 3) := Function.update p60 8 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked27 : checkCertificateUsing sixRows domain allow p27 c27 = true := by
  decide +kernel

private def p43 : Fin 15 → Option (Fin 3) := Function.update p60 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkCertificateUsing sixRows domain allow p43 c43 = true := by
  decide +kernel

private def p59 : Fin 15 → Option (Fin 3) := Function.update p60 8 (some 2)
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

private def p127 : Fin 15 → Option (Fin 3) := Function.update p186 6 (some 1)
private def p64 : Fin 15 → Option (Fin 3) := Function.update p127 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked64 : checkCertificateUsing sixRows domain allow p64 c64 = true := by
  decide +kernel

private def p125 : Fin 15 → Option (Fin 3) := Function.update p127 10 (some 1)
private def p80 : Fin 15 → Option (Fin 3) := Function.update p125 8 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked80 : checkCertificateUsing sixRows domain allow p80 c80 = true := by
  decide +kernel

private def p96 : Fin 15 → Option (Fin 3) := Function.update p125 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked96 : checkCertificateUsing sixRows domain allow p96 c96 = true := by
  decide +kernel

private def p124 : Fin 15 → Option (Fin 3) := Function.update p125 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked124 : checkCertificateUsing sixRows domain allow p124 c124 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked125 : checkCertificateUsing sixRows domain allow p125 c125 = true := by
  change (checkCertificateUsing sixRows domain allow p80 c80 && checkCertificateUsing sixRows domain allow p96 c96 && checkCertificateUsing sixRows domain allow p124 c124) = true
  simp only [checked80, checked96, checked124] <;> rfl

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

private def p185 : Fin 15 → Option (Fin 3) := Function.update p186 6 (some 2)
private def p128 : Fin 15 → Option (Fin 3) := Function.update p185 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked128 : checkCertificateUsing sixRows domain allow p128 c128 = true := by
  decide +kernel

private def p129 : Fin 15 → Option (Fin 3) := Function.update p185 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked129 : checkCertificateUsing sixRows domain allow p129 c129 = true := by
  decide +kernel

private def p184 : Fin 15 → Option (Fin 3) := Function.update p185 10 (some 2)
private def p145 : Fin 15 → Option (Fin 3) := Function.update p184 8 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked145 : checkCertificateUsing sixRows domain allow p145 c145 = true := by
  decide +kernel

private def p167 : Fin 15 → Option (Fin 3) := Function.update p184 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked167 : checkCertificateUsing sixRows domain allow p167 c167 = true := by
  decide +kernel

private def p183 : Fin 15 → Option (Fin 3) := Function.update p184 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked183 : checkCertificateUsing sixRows domain allow p183 c183 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked184 : checkCertificateUsing sixRows domain allow p184 c184 = true := by
  change (checkCertificateUsing sixRows domain allow p145 c145 && checkCertificateUsing sixRows domain allow p167 c167 && checkCertificateUsing sixRows domain allow p183 c183) = true
  simp only [checked145, checked167, checked183] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked185 : checkCertificateUsing sixRows domain allow p185 c185 = true := by
  change (checkCertificateUsing sixRows domain allow p128 c128 && checkCertificateUsing sixRows domain allow p129 c129 && checkCertificateUsing sixRows domain allow p184 c184) = true
  simp only [checked128, checked129, checked184] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked186 : checkCertificateUsing sixRows domain allow p186 c186 = true := by
  change (checkCertificateUsing sixRows domain allow p63 c63 && checkCertificateUsing sixRows domain allow p127 c127 && checkCertificateUsing sixRows domain allow p185 c185) = true
  simp only [checked63, checked127, checked185] <;> rfl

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

private def p385 : Fin 15 → Option (Fin 3) := Function.update p489 1 (some 1)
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
private def p318 : Fin 15 → Option (Fin 3) := Function.update p381 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked318 : checkCertificateUsing sixRows domain allow p318 c318 = true := by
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
  change (checkCertificateUsing sixRows domain allow p318 c318 && checkCertificateUsing sixRows domain allow p355 c355 && checkCertificateUsing sixRows domain allow p380 c380) = true
  simp only [checked318, checked355, checked380] <;> rfl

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

private def p488 : Fin 15 → Option (Fin 3) := Function.update p489 1 (some 2)
private def p386 : Fin 15 → Option (Fin 3) := Function.update p488 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked386 : checkCertificateUsing sixRows domain allow p386 c386 = true := by
  decide +kernel

private def p387 : Fin 15 → Option (Fin 3) := Function.update p488 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked387 : checkCertificateUsing sixRows domain allow p387 c387 = true := by
  decide +kernel

private def p487 : Fin 15 → Option (Fin 3) := Function.update p488 3 (some 2)
private def p388 : Fin 15 → Option (Fin 3) := Function.update p487 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked388 : checkCertificateUsing sixRows domain allow p388 c388 = true := by
  decide +kernel

private def p389 : Fin 15 → Option (Fin 3) := Function.update p487 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked389 : checkCertificateUsing sixRows domain allow p389 c389 = true := by
  decide +kernel

private def p486 : Fin 15 → Option (Fin 3) := Function.update p487 6 (some 2)
private def p390 : Fin 15 → Option (Fin 3) := Function.update p486 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked390 : checkCertificateUsing sixRows domain allow p390 c390 = true := by
  decide +kernel

private def p391 : Fin 15 → Option (Fin 3) := Function.update p486 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked391 : checkCertificateUsing sixRows domain allow p391 c391 = true := by
  decide +kernel

private def p485 : Fin 15 → Option (Fin 3) := Function.update p486 10 (some 2)
private def p422 : Fin 15 → Option (Fin 3) := Function.update p485 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked422 : checkCertificateUsing sixRows domain allow p422 c422 = true := by
  decide +kernel

private def p447 : Fin 15 → Option (Fin 3) := Function.update p485 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked447 : checkCertificateUsing sixRows domain allow p447 c447 = true := by
  decide +kernel

private def p484 : Fin 15 → Option (Fin 3) := Function.update p485 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked484 : checkCertificateUsing sixRows domain allow p484 c484 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked485 : checkCertificateUsing sixRows domain allow p485 c485 = true := by
  change (checkCertificateUsing sixRows domain allow p422 c422 && checkCertificateUsing sixRows domain allow p447 c447 && checkCertificateUsing sixRows domain allow p484 c484) = true
  simp only [checked422, checked447, checked484] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked486 : checkCertificateUsing sixRows domain allow p486 c486 = true := by
  change (checkCertificateUsing sixRows domain allow p390 c390 && checkCertificateUsing sixRows domain allow p391 c391 && checkCertificateUsing sixRows domain allow p485 c485) = true
  simp only [checked390, checked391, checked485] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked487 : checkCertificateUsing sixRows domain allow p487 c487 = true := by
  change (checkCertificateUsing sixRows domain allow p388 c388 && checkCertificateUsing sixRows domain allow p389 c389 && checkCertificateUsing sixRows domain allow p486 c486) = true
  simp only [checked388, checked389, checked486] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked488 : checkCertificateUsing sixRows domain allow p488 c488 = true := by
  change (checkCertificateUsing sixRows domain allow p386 c386 && checkCertificateUsing sixRows domain allow p387 c387 && checkCertificateUsing sixRows domain allow p487 c487) = true
  simp only [checked386, checked387, checked487] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked489 : checkCertificateUsing sixRows domain allow p489 c489 = true := by
  change (checkCertificateUsing sixRows domain allow p282 c282 && checkCertificateUsing sixRows domain allow p385 c385 && checkCertificateUsing sixRows domain allow p488 c488) = true
  simp only [checked282, checked385, checked488] <;> rfl

private def p1027 : Fin 15 → Option (Fin 3) := Function.update p1530 0 (some 1)
private def p598 : Fin 15 → Option (Fin 3) := Function.update p1027 1 (some 0)
private def p490 : Fin 15 → Option (Fin 3) := Function.update p598 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked490 : checkCertificateUsing sixRows domain allow p490 c490 = true := by
  decide +kernel

private def p491 : Fin 15 → Option (Fin 3) := Function.update p598 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked491 : checkCertificateUsing sixRows domain allow p491 c491 = true := by
  decide +kernel

private def p597 : Fin 15 → Option (Fin 3) := Function.update p598 3 (some 2)
private def p492 : Fin 15 → Option (Fin 3) := Function.update p597 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked492 : checkCertificateUsing sixRows domain allow p492 c492 = true := by
  decide +kernel

private def p595 : Fin 15 → Option (Fin 3) := Function.update p597 6 (some 1)
private def p493 : Fin 15 → Option (Fin 3) := Function.update p595 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked493 : checkCertificateUsing sixRows domain allow p493 c493 = true := by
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
  change (checkCertificateUsing sixRows domain allow p493 c493 && checkCertificateUsing sixRows domain allow p593 c593 && checkCertificateUsing sixRows domain allow p594 c594) = true
  simp only [checked493, checked593, checked594] <;> rfl

private def p596 : Fin 15 → Option (Fin 3) := Function.update p597 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked596 : checkCertificateUsing sixRows domain allow p596 c596 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked597 : checkCertificateUsing sixRows domain allow p597 c597 = true := by
  change (checkCertificateUsing sixRows domain allow p492 c492 && checkCertificateUsing sixRows domain allow p595 c595 && checkCertificateUsing sixRows domain allow p596 c596) = true
  simp only [checked492, checked595, checked596] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked598 : checkCertificateUsing sixRows domain allow p598 c598 = true := by
  change (checkCertificateUsing sixRows domain allow p490 c490 && checkCertificateUsing sixRows domain allow p491 c491 && checkCertificateUsing sixRows domain allow p597 c597) = true
  simp only [checked490, checked491, checked597] <;> rfl

private def p917 : Fin 15 → Option (Fin 3) := Function.update p1027 1 (some 1)
private def p914 : Fin 15 → Option (Fin 3) := Function.update p917 6 (some 0)
private def p641 : Fin 15 → Option (Fin 3) := Function.update p914 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked641 : checkCertificateUsing sixRows domain allow p641 c641 = true := by
  decide +kernel

private def p870 : Fin 15 → Option (Fin 3) := Function.update p914 2 (some 1)
private def p867 : Fin 15 → Option (Fin 3) := Function.update p870 8 (some 0)
private def p714 : Fin 15 → Option (Fin 3) := Function.update p867 3 (some 0)
private def p711 : Fin 15 → Option (Fin 3) := Function.update p714 10 (some 0)
private def p672 : Fin 15 → Option (Fin 3) := Function.update p711 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked672 : checkCertificateUsing sixRows domain allow p672 c672 = true := by
  decide +kernel

private def p691 : Fin 15 → Option (Fin 3) := Function.update p711 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked691 : checkCertificateUsing sixRows domain allow p691 c691 = true := by
  decide +kernel

private def p710 : Fin 15 → Option (Fin 3) := Function.update p711 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked710 : checkCertificateUsing sixRows domain allow p710 c710 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked711 : checkCertificateUsing sixRows domain allow p711 c711 = true := by
  change (checkCertificateUsing sixRows domain allow p672 c672 && checkCertificateUsing sixRows domain allow p691 c691 && checkCertificateUsing sixRows domain allow p710 c710) = true
  simp only [checked672, checked691, checked710] <;> rfl

private def p712 : Fin 15 → Option (Fin 3) := Function.update p714 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked712 : checkCertificateUsing sixRows domain allow p712 c712 = true := by
  decide +kernel

private def p713 : Fin 15 → Option (Fin 3) := Function.update p714 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked713 : checkCertificateUsing sixRows domain allow p713 c713 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked714 : checkCertificateUsing sixRows domain allow p714 c714 = true := by
  change (checkCertificateUsing sixRows domain allow p711 c711 && checkCertificateUsing sixRows domain allow p712 c712 && checkCertificateUsing sixRows domain allow p713 c713) = true
  simp only [checked711, checked712, checked713] <;> rfl

private def p787 : Fin 15 → Option (Fin 3) := Function.update p867 3 (some 1)
private def p715 : Fin 15 → Option (Fin 3) := Function.update p787 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked715 : checkCertificateUsing sixRows domain allow p715 c715 = true := by
  decide +kernel

private def p716 : Fin 15 → Option (Fin 3) := Function.update p787 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked716 : checkCertificateUsing sixRows domain allow p716 c716 = true := by
  decide +kernel

private def p786 : Fin 15 → Option (Fin 3) := Function.update p787 10 (some 2)
private def p735 : Fin 15 → Option (Fin 3) := Function.update p786 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked735 : checkCertificateUsing sixRows domain allow p735 c735 = true := by
  decide +kernel

private def p766 : Fin 15 → Option (Fin 3) := Function.update p786 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked766 : checkCertificateUsing sixRows domain allow p766 c766 = true := by
  decide +kernel

private def p785 : Fin 15 → Option (Fin 3) := Function.update p786 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked785 : checkCertificateUsing sixRows domain allow p785 c785 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked786 : checkCertificateUsing sixRows domain allow p786 c786 = true := by
  change (checkCertificateUsing sixRows domain allow p735 c735 && checkCertificateUsing sixRows domain allow p766 c766 && checkCertificateUsing sixRows domain allow p785 c785) = true
  simp only [checked735, checked766, checked785] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked787 : checkCertificateUsing sixRows domain allow p787 c787 = true := by
  change (checkCertificateUsing sixRows domain allow p715 c715 && checkCertificateUsing sixRows domain allow p716 c716 && checkCertificateUsing sixRows domain allow p786 c786) = true
  simp only [checked715, checked716, checked786] <;> rfl

private def p866 : Fin 15 → Option (Fin 3) := Function.update p867 3 (some 2)
private def p788 : Fin 15 → Option (Fin 3) := Function.update p866 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked788 : checkCertificateUsing sixRows domain allow p788 c788 = true := by
  decide +kernel

private def p864 : Fin 15 → Option (Fin 3) := Function.update p866 10 (some 1)
private def p807 : Fin 15 → Option (Fin 3) := Function.update p864 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked807 : checkCertificateUsing sixRows domain allow p807 c807 = true := by
  decide +kernel

private def p826 : Fin 15 → Option (Fin 3) := Function.update p864 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked826 : checkCertificateUsing sixRows domain allow p826 c826 = true := by
  decide +kernel

private def p863 : Fin 15 → Option (Fin 3) := Function.update p864 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked863 : checkCertificateUsing sixRows domain allow p863 c863 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked864 : checkCertificateUsing sixRows domain allow p864 c864 = true := by
  change (checkCertificateUsing sixRows domain allow p807 c807 && checkCertificateUsing sixRows domain allow p826 c826 && checkCertificateUsing sixRows domain allow p863 c863) = true
  simp only [checked807, checked826, checked863] <;> rfl

private def p865 : Fin 15 → Option (Fin 3) := Function.update p866 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked865 : checkCertificateUsing sixRows domain allow p865 c865 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked866 : checkCertificateUsing sixRows domain allow p866 c866 = true := by
  change (checkCertificateUsing sixRows domain allow p788 c788 && checkCertificateUsing sixRows domain allow p864 c864 && checkCertificateUsing sixRows domain allow p865 c865) = true
  simp only [checked788, checked864, checked865] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked867 : checkCertificateUsing sixRows domain allow p867 c867 = true := by
  change (checkCertificateUsing sixRows domain allow p714 c714 && checkCertificateUsing sixRows domain allow p787 c787 && checkCertificateUsing sixRows domain allow p866 c866) = true
  simp only [checked714, checked787, checked866] <;> rfl

private def p868 : Fin 15 → Option (Fin 3) := Function.update p870 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked868 : checkCertificateUsing sixRows domain allow p868 c868 = true := by
  decide +kernel

private def p869 : Fin 15 → Option (Fin 3) := Function.update p870 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked869 : checkCertificateUsing sixRows domain allow p869 c869 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked870 : checkCertificateUsing sixRows domain allow p870 c870 = true := by
  change (checkCertificateUsing sixRows domain allow p867 c867 && checkCertificateUsing sixRows domain allow p868 c868 && checkCertificateUsing sixRows domain allow p869 c869) = true
  simp only [checked867, checked868, checked869] <;> rfl

private def p913 : Fin 15 → Option (Fin 3) := Function.update p914 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked913 : checkCertificateUsing sixRows domain allow p913 c913 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked914 : checkCertificateUsing sixRows domain allow p914 c914 = true := by
  change (checkCertificateUsing sixRows domain allow p641 c641 && checkCertificateUsing sixRows domain allow p870 c870 && checkCertificateUsing sixRows domain allow p913 c913) = true
  simp only [checked641, checked870, checked913] <;> rfl

private def p915 : Fin 15 → Option (Fin 3) := Function.update p917 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked915 : checkCertificateUsing sixRows domain allow p915 c915 = true := by
  decide +kernel

private def p916 : Fin 15 → Option (Fin 3) := Function.update p917 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked916 : checkCertificateUsing sixRows domain allow p916 c916 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked917 : checkCertificateUsing sixRows domain allow p917 c917 = true := by
  change (checkCertificateUsing sixRows domain allow p914 c914 && checkCertificateUsing sixRows domain allow p915 c915 && checkCertificateUsing sixRows domain allow p916 c916) = true
  simp only [checked914, checked915, checked916] <;> rfl

private def p1026 : Fin 15 → Option (Fin 3) := Function.update p1027 1 (some 2)
private def p918 : Fin 15 → Option (Fin 3) := Function.update p1026 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked918 : checkCertificateUsing sixRows domain allow p918 c918 = true := by
  decide +kernel

private def p919 : Fin 15 → Option (Fin 3) := Function.update p1026 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked919 : checkCertificateUsing sixRows domain allow p919 c919 = true := by
  decide +kernel

private def p1025 : Fin 15 → Option (Fin 3) := Function.update p1026 3 (some 2)
private def p920 : Fin 15 → Option (Fin 3) := Function.update p1025 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked920 : checkCertificateUsing sixRows domain allow p920 c920 = true := by
  decide +kernel

private def p921 : Fin 15 → Option (Fin 3) := Function.update p1025 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked921 : checkCertificateUsing sixRows domain allow p921 c921 = true := by
  decide +kernel

private def p1024 : Fin 15 → Option (Fin 3) := Function.update p1025 6 (some 2)
private def p922 : Fin 15 → Option (Fin 3) := Function.update p1024 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked922 : checkCertificateUsing sixRows domain allow p922 c922 = true := by
  decide +kernel

private def p1022 : Fin 15 → Option (Fin 3) := Function.update p1024 10 (some 1)
private def p947 : Fin 15 → Option (Fin 3) := Function.update p1022 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked947 : checkCertificateUsing sixRows domain allow p947 c947 = true := by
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
  change (checkCertificateUsing sixRows domain allow p947 c947 && checkCertificateUsing sixRows domain allow p984 c984 && checkCertificateUsing sixRows domain allow p1021 c1021) = true
  simp only [checked947, checked984, checked1021] <;> rfl

private def p1023 : Fin 15 → Option (Fin 3) := Function.update p1024 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1023 : checkCertificateUsing sixRows domain allow p1023 c1023 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1024 : checkCertificateUsing sixRows domain allow p1024 c1024 = true := by
  change (checkCertificateUsing sixRows domain allow p922 c922 && checkCertificateUsing sixRows domain allow p1022 c1022 && checkCertificateUsing sixRows domain allow p1023 c1023) = true
  simp only [checked922, checked1022, checked1023] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1025 : checkCertificateUsing sixRows domain allow p1025 c1025 = true := by
  change (checkCertificateUsing sixRows domain allow p920 c920 && checkCertificateUsing sixRows domain allow p921 c921 && checkCertificateUsing sixRows domain allow p1024 c1024) = true
  simp only [checked920, checked921, checked1024] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1026 : checkCertificateUsing sixRows domain allow p1026 c1026 = true := by
  change (checkCertificateUsing sixRows domain allow p918 c918 && checkCertificateUsing sixRows domain allow p919 c919 && checkCertificateUsing sixRows domain allow p1025 c1025) = true
  simp only [checked918, checked919, checked1025] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1027 : checkCertificateUsing sixRows domain allow p1027 c1027 = true := by
  change (checkCertificateUsing sixRows domain allow p598 c598 && checkCertificateUsing sixRows domain allow p917 c917 && checkCertificateUsing sixRows domain allow p1026 c1026) = true
  simp only [checked598, checked917, checked1026] <;> rfl

private def p1529 : Fin 15 → Option (Fin 3) := Function.update p1530 0 (some 2)
private def p1130 : Fin 15 → Option (Fin 3) := Function.update p1529 1 (some 0)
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

private def p1233 : Fin 15 → Option (Fin 3) := Function.update p1529 1 (some 1)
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

private def p1528 : Fin 15 → Option (Fin 3) := Function.update p1529 1 (some 2)
private def p1525 : Fin 15 → Option (Fin 3) := Function.update p1528 10 (some 0)
private def p1276 : Fin 15 → Option (Fin 3) := Function.update p1525 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1276 : checkCertificateUsing sixRows domain allow p1276 c1276 = true := by
  decide +kernel

private def p1319 : Fin 15 → Option (Fin 3) := Function.update p1525 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1319 : checkCertificateUsing sixRows domain allow p1319 c1319 = true := by
  decide +kernel

private def p1524 : Fin 15 → Option (Fin 3) := Function.update p1525 2 (some 2)
private def p1521 : Fin 15 → Option (Fin 3) := Function.update p1524 11 (some 0)
private def p1518 : Fin 15 → Option (Fin 3) := Function.update p1521 12 (some 0)
private def p1383 : Fin 15 → Option (Fin 3) := Function.update p1518 3 (some 0)
private def p1380 : Fin 15 → Option (Fin 3) := Function.update p1383 6 (some 0)
private def p1347 : Fin 15 → Option (Fin 3) := Function.update p1380 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1347 : checkCertificateUsing sixRows domain allow p1347 c1347 = true := by
  decide +kernel

private def p1363 : Fin 15 → Option (Fin 3) := Function.update p1380 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1363 : checkCertificateUsing sixRows domain allow p1363 c1363 = true := by
  decide +kernel

private def p1379 : Fin 15 → Option (Fin 3) := Function.update p1380 4 (some 2)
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

private def p1453 : Fin 15 → Option (Fin 3) := Function.update p1518 3 (some 1)
private def p1384 : Fin 15 → Option (Fin 3) := Function.update p1453 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1384 : checkCertificateUsing sixRows domain allow p1384 c1384 = true := by
  decide +kernel

private def p1451 : Fin 15 → Option (Fin 3) := Function.update p1453 6 (some 1)
private def p1400 : Fin 15 → Option (Fin 3) := Function.update p1451 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1400 : checkCertificateUsing sixRows domain allow p1400 c1400 = true := by
  decide +kernel

private def p1434 : Fin 15 → Option (Fin 3) := Function.update p1451 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1434 : checkCertificateUsing sixRows domain allow p1434 c1434 = true := by
  decide +kernel

private def p1450 : Fin 15 → Option (Fin 3) := Function.update p1451 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1450 : checkCertificateUsing sixRows domain allow p1450 c1450 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1451 : checkCertificateUsing sixRows domain allow p1451 c1451 = true := by
  change (checkCertificateUsing sixRows domain allow p1400 c1400 && checkCertificateUsing sixRows domain allow p1434 c1434 && checkCertificateUsing sixRows domain allow p1450 c1450) = true
  simp only [checked1400, checked1434, checked1450] <;> rfl

private def p1452 : Fin 15 → Option (Fin 3) := Function.update p1453 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1452 : checkCertificateUsing sixRows domain allow p1452 c1452 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1453 : checkCertificateUsing sixRows domain allow p1453 c1453 = true := by
  change (checkCertificateUsing sixRows domain allow p1384 c1384 && checkCertificateUsing sixRows domain allow p1451 c1451 && checkCertificateUsing sixRows domain allow p1452 c1452) = true
  simp only [checked1384, checked1451, checked1452] <;> rfl

private def p1517 : Fin 15 → Option (Fin 3) := Function.update p1518 3 (some 2)
private def p1454 : Fin 15 → Option (Fin 3) := Function.update p1517 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1454 : checkCertificateUsing sixRows domain allow p1454 c1454 = true := by
  decide +kernel

private def p1455 : Fin 15 → Option (Fin 3) := Function.update p1517 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1455 : checkCertificateUsing sixRows domain allow p1455 c1455 = true := by
  decide +kernel

private def p1516 : Fin 15 → Option (Fin 3) := Function.update p1517 6 (some 2)
private def p1471 : Fin 15 → Option (Fin 3) := Function.update p1516 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1471 : checkCertificateUsing sixRows domain allow p1471 c1471 = true := by
  decide +kernel

private def p1487 : Fin 15 → Option (Fin 3) := Function.update p1516 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1487 : checkCertificateUsing sixRows domain allow p1487 c1487 = true := by
  decide +kernel

private def p1515 : Fin 15 → Option (Fin 3) := Function.update p1516 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1515 : checkCertificateUsing sixRows domain allow p1515 c1515 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1516 : checkCertificateUsing sixRows domain allow p1516 c1516 = true := by
  change (checkCertificateUsing sixRows domain allow p1471 c1471 && checkCertificateUsing sixRows domain allow p1487 c1487 && checkCertificateUsing sixRows domain allow p1515 c1515) = true
  simp only [checked1471, checked1487, checked1515] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1517 : checkCertificateUsing sixRows domain allow p1517 c1517 = true := by
  change (checkCertificateUsing sixRows domain allow p1454 c1454 && checkCertificateUsing sixRows domain allow p1455 c1455 && checkCertificateUsing sixRows domain allow p1516 c1516) = true
  simp only [checked1454, checked1455, checked1516] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1518 : checkCertificateUsing sixRows domain allow p1518 c1518 = true := by
  change (checkCertificateUsing sixRows domain allow p1383 c1383 && checkCertificateUsing sixRows domain allow p1453 c1453 && checkCertificateUsing sixRows domain allow p1517 c1517) = true
  simp only [checked1383, checked1453, checked1517] <;> rfl

private def p1519 : Fin 15 → Option (Fin 3) := Function.update p1521 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1519 : checkCertificateUsing sixRows domain allow p1519 c1519 = true := by
  decide +kernel

private def p1520 : Fin 15 → Option (Fin 3) := Function.update p1521 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1520 : checkCertificateUsing sixRows domain allow p1520 c1520 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1521 : checkCertificateUsing sixRows domain allow p1521 c1521 = true := by
  change (checkCertificateUsing sixRows domain allow p1518 c1518 && checkCertificateUsing sixRows domain allow p1519 c1519 && checkCertificateUsing sixRows domain allow p1520 c1520) = true
  simp only [checked1518, checked1519, checked1520] <;> rfl

private def p1522 : Fin 15 → Option (Fin 3) := Function.update p1524 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1522 : checkCertificateUsing sixRows domain allow p1522 c1522 = true := by
  decide +kernel

private def p1523 : Fin 15 → Option (Fin 3) := Function.update p1524 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1523 : checkCertificateUsing sixRows domain allow p1523 c1523 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1524 : checkCertificateUsing sixRows domain allow p1524 c1524 = true := by
  change (checkCertificateUsing sixRows domain allow p1521 c1521 && checkCertificateUsing sixRows domain allow p1522 c1522 && checkCertificateUsing sixRows domain allow p1523 c1523) = true
  simp only [checked1521, checked1522, checked1523] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1525 : checkCertificateUsing sixRows domain allow p1525 c1525 = true := by
  change (checkCertificateUsing sixRows domain allow p1276 c1276 && checkCertificateUsing sixRows domain allow p1319 c1319 && checkCertificateUsing sixRows domain allow p1524 c1524) = true
  simp only [checked1276, checked1319, checked1524] <;> rfl

private def p1526 : Fin 15 → Option (Fin 3) := Function.update p1528 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1526 : checkCertificateUsing sixRows domain allow p1526 c1526 = true := by
  decide +kernel

private def p1527 : Fin 15 → Option (Fin 3) := Function.update p1528 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1527 : checkCertificateUsing sixRows domain allow p1527 c1527 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1528 : checkCertificateUsing sixRows domain allow p1528 c1528 = true := by
  change (checkCertificateUsing sixRows domain allow p1525 c1525 && checkCertificateUsing sixRows domain allow p1526 c1526 && checkCertificateUsing sixRows domain allow p1527 c1527) = true
  simp only [checked1525, checked1526, checked1527] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1529 : checkCertificateUsing sixRows domain allow p1529 c1529 = true := by
  change (checkCertificateUsing sixRows domain allow p1130 c1130 && checkCertificateUsing sixRows domain allow p1233 c1233 && checkCertificateUsing sixRows domain allow p1528 c1528) = true
  simp only [checked1130, checked1233, checked1528] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1530 : checkCertificateUsing sixRows domain allow p1530 c1530 = true := by
  change (checkCertificateUsing sixRows domain allow p489 c489 && checkCertificateUsing sixRows domain allow p1027 c1027 && checkCertificateUsing sixRows domain allow p1529 c1529) = true
  simp only [checked489, checked1027, checked1529] <;> rfl

theorem SixHole7_checked :
    checkCertificate sixRows {0,1,2,3,4,5,6,8,9,10,11,12,13,14} SixHole7Constraints
      (fun _ => none) SixHole7Certificate = true := by
  rw [SixHole7Constraints, checkCertificate_triples]
  exact checked1530

end LinearQuartets
