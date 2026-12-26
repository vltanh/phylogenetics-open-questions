module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,2,3,4,5,6,7,8,9}
@[expose] def SixAnchor0Constraints : Finset (Finset (Fin 15)) := triples ({0,1,2,3,4,5,6,7,8,9} : Finset (Fin 15))
private def allow (S : Finset (Fin 15)) : Bool := decide (S ⊆ domain ∧ S.card = 3)

private def c0 : Certificate 15 105 := .leaf 52
private def c1 : Certificate 15 105 := .leaf 67
private def c2 : Certificate 15 105 := .leaf 28
private def c3 : Certificate 15 105 := .split 9 c0 c1 c2
private def c4 : Certificate 15 105 := .bad {6,7,8}
private def c5 : Certificate 15 105 := .bad {6,7,8}
private def c6 : Certificate 15 105 := .split 8 c3 c4 c5
private def c7 : Certificate 15 105 := .bad {6,7,8}
private def c8 : Certificate 15 105 := .bad {6,7,9}
private def c9 : Certificate 15 105 := .bad {6,7,9}
private def c10 : Certificate 15 105 := .leaf 78
private def c11 : Certificate 15 105 := .split 9 c8 c9 c10
private def c12 : Certificate 15 105 := .bad {6,7,8}
private def c13 : Certificate 15 105 := .split 8 c7 c11 c12
private def c14 : Certificate 15 105 := .bad {6,7,8}
private def c15 : Certificate 15 105 := .bad {6,7,8}
private def c16 : Certificate 15 105 := .bad {6,7,9}
private def c17 : Certificate 15 105 := .bad {6,7,9}
private def c18 : Certificate 15 105 := .leaf 15
private def c19 : Certificate 15 105 := .split 9 c16 c17 c18
private def c20 : Certificate 15 105 := .split 8 c14 c15 c19
private def c21 : Certificate 15 105 := .split 7 c6 c13 c20
private def c22 : Certificate 15 105 := .bad {6,7,8}
private def c23 : Certificate 15 105 := .bad {6,7,8}
private def c24 : Certificate 15 105 := .bad {6,7,9}
private def c25 : Certificate 15 105 := .leaf 63
private def c26 : Certificate 15 105 := .bad {6,7,9}
private def c27 : Certificate 15 105 := .split 9 c24 c25 c26
private def c28 : Certificate 15 105 := .split 8 c22 c23 c27
private def c29 : Certificate 15 105 := .leaf 55
private def c30 : Certificate 15 105 := .leaf 82
private def c31 : Certificate 15 105 := .leaf 31
private def c32 : Certificate 15 105 := .split 8 c29 c30 c31
private def c33 : Certificate 15 105 := .bad {6,7,9}
private def c34 : Certificate 15 105 := .bad {6,7,9}
private def c35 : Certificate 15 105 := .split 9 c32 c33 c34
private def c36 : Certificate 15 105 := .bad {6,7,8}
private def c37 : Certificate 15 105 := .bad {6,7,8}
private def c38 : Certificate 15 105 := .bad {6,7,9}
private def c39 : Certificate 15 105 := .bad {6,7,9}
private def c40 : Certificate 15 105 := .leaf 17
private def c41 : Certificate 15 105 := .split 9 c38 c39 c40
private def c42 : Certificate 15 105 := .split 8 c36 c37 c41
private def c43 : Certificate 15 105 := .split 7 c28 c35 c42
private def c44 : Certificate 15 105 := .bad {6,7,8}
private def c45 : Certificate 15 105 := .bad {6,7,9}
private def c46 : Certificate 15 105 := .leaf 70
private def c47 : Certificate 15 105 := .bad {6,7,9}
private def c48 : Certificate 15 105 := .split 9 c45 c46 c47
private def c49 : Certificate 15 105 := .bad {6,7,8}
private def c50 : Certificate 15 105 := .split 8 c44 c48 c49
private def c51 : Certificate 15 105 := .bad {6,7,8}
private def c52 : Certificate 15 105 := .bad {6,7,9}
private def c53 : Certificate 15 105 := .leaf 85
private def c54 : Certificate 15 105 := .bad {6,7,9}
private def c55 : Certificate 15 105 := .split 9 c52 c53 c54
private def c56 : Certificate 15 105 := .bad {6,7,8}
private def c57 : Certificate 15 105 := .split 8 c51 c55 c56
private def c58 : Certificate 15 105 := .leaf 48
private def c59 : Certificate 15 105 := .bad {6,8,9}
private def c60 : Certificate 15 105 := .bad {6,8,9}
private def c61 : Certificate 15 105 := .split 9 c58 c59 c60
private def c62 : Certificate 15 105 := .bad {6,8,9}
private def c63 : Certificate 15 105 := .leaf 34
private def c64 : Certificate 15 105 := .bad {6,8,9}
private def c65 : Certificate 15 105 := .split 9 c62 c63 c64
private def c66 : Certificate 15 105 := .bad {6,8,9}
private def c67 : Certificate 15 105 := .bad {6,8,9}
private def c68 : Certificate 15 105 := .leaf 16
private def c69 : Certificate 15 105 := .split 9 c66 c67 c68
private def c70 : Certificate 15 105 := .split 8 c61 c65 c69
private def c71 : Certificate 15 105 := .split 7 c50 c57 c70
private def c72 : Certificate 15 105 := .split 6 c21 c43 c71
private def c73 : Certificate 15 105 := .bad {1,2,5}
private def c74 : Certificate 15 105 := .bad {1,2,5}
private def c75 : Certificate 15 105 := .split 5 c72 c73 c74
private def c76 : Certificate 15 105 := .bad {0,2,4}
private def c77 : Certificate 15 105 := .bad {0,2,4}
private def c78 : Certificate 15 105 := .split 4 c75 c76 c77
private def c79 : Certificate 15 105 := .bad {0,2,4}
private def c80 : Certificate 15 105 := .bad {1,2,5}
private def c81 : Certificate 15 105 := .bad {0,2,7}
private def c82 : Certificate 15 105 := .bad {0,2,7}
private def c83 : Certificate 15 105 := .bad {1,2,8}
private def c84 : Certificate 15 105 := .bad {1,2,8}
private def c85 : Certificate 15 105 := .bad {3,4,9}
private def c86 : Certificate 15 105 := .bad {3,4,9}
private def c87 : Certificate 15 105 := .leaf 90
private def c88 : Certificate 15 105 := .leaf 92
private def c89 : Certificate 15 105 := .leaf 91
private def c90 : Certificate 15 105 := .split 6 c87 c88 c89
private def c91 : Certificate 15 105 := .split 9 c85 c86 c90
private def c92 : Certificate 15 105 := .split 8 c83 c84 c91
private def c93 : Certificate 15 105 := .split 7 c81 c82 c92
private def c94 : Certificate 15 105 := .bad {1,2,5}
private def c95 : Certificate 15 105 := .split 5 c80 c93 c94
private def c96 : Certificate 15 105 := .bad {0,2,4}
private def c97 : Certificate 15 105 := .split 4 c79 c95 c96
private def c98 : Certificate 15 105 := .bad {0,2,4}
private def c99 : Certificate 15 105 := .bad {0,2,4}
private def c100 : Certificate 15 105 := .bad {1,2,5}
private def c101 : Certificate 15 105 := .bad {1,2,5}
private def c102 : Certificate 15 105 := .bad {0,2,7}
private def c103 : Certificate 15 105 := .bad {0,2,7}
private def c104 : Certificate 15 105 := .bad {1,2,8}
private def c105 : Certificate 15 105 := .bad {1,2,8}
private def c106 : Certificate 15 105 := .bad {3,4,9}
private def c107 : Certificate 15 105 := .bad {3,4,9}
private def c108 : Certificate 15 105 := .leaf 0
private def c109 : Certificate 15 105 := .leaf 2
private def c110 : Certificate 15 105 := .leaf 1
private def c111 : Certificate 15 105 := .split 6 c108 c109 c110
private def c112 : Certificate 15 105 := .split 9 c106 c107 c111
private def c113 : Certificate 15 105 := .split 8 c104 c105 c112
private def c114 : Certificate 15 105 := .split 7 c102 c103 c113
private def c115 : Certificate 15 105 := .split 5 c100 c101 c114
private def c116 : Certificate 15 105 := .split 4 c98 c99 c115
private def c117 : Certificate 15 105 := .split 2 c78 c97 c116
private def c118 : Certificate 15 105 := .bad {0,1,3}
private def c119 : Certificate 15 105 := .bad {0,1,3}
private def c120 : Certificate 15 105 := .split 3 c117 c118 c119
private def c121 : Certificate 15 105 := .bad {0,1,3}
private def c122 : Certificate 15 105 := .bad {0,1,6}
private def c123 : Certificate 15 105 := .bad {0,1,6}
private def c124 : Certificate 15 105 := .bad {1,2,5}
private def c125 : Certificate 15 105 := .bad {1,2,5}
private def c126 : Certificate 15 105 := .bad {1,2,8}
private def c127 : Certificate 15 105 := .bad {3,4,9}
private def c128 : Certificate 15 105 := .leaf 69
private def c129 : Certificate 15 105 := .leaf 84
private def c130 : Certificate 15 105 := .leaf 33
private def c131 : Certificate 15 105 := .split 7 c128 c129 c130
private def c132 : Certificate 15 105 := .bad {3,4,9}
private def c133 : Certificate 15 105 := .split 9 c127 c131 c132
private def c134 : Certificate 15 105 := .bad {1,2,8}
private def c135 : Certificate 15 105 := .split 8 c126 c133 c134
private def c136 : Certificate 15 105 := .split 5 c124 c125 c135
private def c137 : Certificate 15 105 := .bad {0,2,4}
private def c138 : Certificate 15 105 := .bad {0,2,4}
private def c139 : Certificate 15 105 := .split 4 c136 c137 c138
private def c140 : Certificate 15 105 := .bad {0,2,4}
private def c141 : Certificate 15 105 := .bad {0,2,7}
private def c142 : Certificate 15 105 := .bad {0,2,7}
private def c143 : Certificate 15 105 := .leaf 57
private def c144 : Certificate 15 105 := .leaf 96
private def c145 : Certificate 15 105 := .leaf 36
private def c146 : Certificate 15 105 := .split 5 c143 c144 c145
private def c147 : Certificate 15 105 := .bad {3,4,9}
private def c148 : Certificate 15 105 := .bad {3,4,9}
private def c149 : Certificate 15 105 := .split 9 c146 c147 c148
private def c150 : Certificate 15 105 := .bad {1,2,8}
private def c151 : Certificate 15 105 := .bad {1,2,8}
private def c152 : Certificate 15 105 := .split 8 c149 c150 c151
private def c153 : Certificate 15 105 := .split 7 c141 c142 c152
private def c154 : Certificate 15 105 := .bad {0,2,4}
private def c155 : Certificate 15 105 := .split 4 c140 c153 c154
private def c156 : Certificate 15 105 := .bad {0,2,4}
private def c157 : Certificate 15 105 := .bad {0,2,4}
private def c158 : Certificate 15 105 := .bad {1,2,5}
private def c159 : Certificate 15 105 := .bad {1,2,5}
private def c160 : Certificate 15 105 := .bad {0,2,7}
private def c161 : Certificate 15 105 := .bad {0,2,7}
private def c162 : Certificate 15 105 := .bad {1,2,8}
private def c163 : Certificate 15 105 := .bad {1,2,8}
private def c164 : Certificate 15 105 := .bad {3,4,9}
private def c165 : Certificate 15 105 := .bad {3,4,9}
private def c166 : Certificate 15 105 := .leaf 5
private def c167 : Certificate 15 105 := .split 9 c164 c165 c166
private def c168 : Certificate 15 105 := .split 8 c162 c163 c167
private def c169 : Certificate 15 105 := .split 7 c160 c161 c168
private def c170 : Certificate 15 105 := .split 5 c158 c159 c169
private def c171 : Certificate 15 105 := .split 4 c156 c157 c170
private def c172 : Certificate 15 105 := .split 2 c139 c155 c171
private def c173 : Certificate 15 105 := .split 6 c122 c123 c172
private def c174 : Certificate 15 105 := .bad {0,1,3}
private def c175 : Certificate 15 105 := .split 3 c121 c173 c174
private def c176 : Certificate 15 105 := .bad {0,1,3}
private def c177 : Certificate 15 105 := .bad {0,1,3}
private def c178 : Certificate 15 105 := .bad {0,1,6}
private def c179 : Certificate 15 105 := .bad {0,1,6}
private def c180 : Certificate 15 105 := .bad {1,2,5}
private def c181 : Certificate 15 105 := .bad {1,2,8}
private def c182 : Certificate 15 105 := .bad {3,4,9}
private def c183 : Certificate 15 105 := .leaf 71
private def c184 : Certificate 15 105 := .leaf 86
private def c185 : Certificate 15 105 := .leaf 35
private def c186 : Certificate 15 105 := .split 7 c183 c184 c185
private def c187 : Certificate 15 105 := .bad {3,4,9}
private def c188 : Certificate 15 105 := .split 9 c182 c186 c187
private def c189 : Certificate 15 105 := .bad {1,2,8}
private def c190 : Certificate 15 105 := .split 8 c181 c188 c189
private def c191 : Certificate 15 105 := .bad {1,2,5}
private def c192 : Certificate 15 105 := .split 5 c180 c190 c191
private def c193 : Certificate 15 105 := .bad {0,2,4}
private def c194 : Certificate 15 105 := .bad {0,2,4}
private def c195 : Certificate 15 105 := .split 4 c192 c193 c194
private def c196 : Certificate 15 105 := .bad {0,2,4}
private def c197 : Certificate 15 105 := .bad {1,2,5}
private def c198 : Certificate 15 105 := .bad {0,2,7}
private def c199 : Certificate 15 105 := .bad {0,2,7}
private def c200 : Certificate 15 105 := .bad {1,2,8}
private def c201 : Certificate 15 105 := .bad {3,4,9}
private def c202 : Certificate 15 105 := .leaf 95
private def c203 : Certificate 15 105 := .bad {3,4,9}
private def c204 : Certificate 15 105 := .split 9 c201 c202 c203
private def c205 : Certificate 15 105 := .bad {1,2,8}
private def c206 : Certificate 15 105 := .split 8 c200 c204 c205
private def c207 : Certificate 15 105 := .split 7 c198 c199 c206
private def c208 : Certificate 15 105 := .bad {1,2,5}
private def c209 : Certificate 15 105 := .split 5 c197 c207 c208
private def c210 : Certificate 15 105 := .bad {0,2,4}
private def c211 : Certificate 15 105 := .split 4 c196 c209 c210
private def c212 : Certificate 15 105 := .bad {0,2,4}
private def c213 : Certificate 15 105 := .bad {0,2,4}
private def c214 : Certificate 15 105 := .bad {0,2,7}
private def c215 : Certificate 15 105 := .bad {0,2,7}
private def c216 : Certificate 15 105 := .leaf 45
private def c217 : Certificate 15 105 := .bad {3,5,9}
private def c218 : Certificate 15 105 := .bad {3,5,9}
private def c219 : Certificate 15 105 := .split 9 c216 c217 c218
private def c220 : Certificate 15 105 := .bad {1,5,8}
private def c221 : Certificate 15 105 := .bad {1,5,8}
private def c222 : Certificate 15 105 := .split 8 c219 c220 c221
private def c223 : Certificate 15 105 := .bad {1,5,8}
private def c224 : Certificate 15 105 := .bad {3,5,9}
private def c225 : Certificate 15 105 := .leaf 24
private def c226 : Certificate 15 105 := .bad {3,5,9}
private def c227 : Certificate 15 105 := .split 9 c224 c225 c226
private def c228 : Certificate 15 105 := .bad {1,5,8}
private def c229 : Certificate 15 105 := .split 8 c223 c227 c228
private def c230 : Certificate 15 105 := .bad {1,5,8}
private def c231 : Certificate 15 105 := .bad {1,5,8}
private def c232 : Certificate 15 105 := .bad {3,5,9}
private def c233 : Certificate 15 105 := .bad {3,5,9}
private def c234 : Certificate 15 105 := .leaf 6
private def c235 : Certificate 15 105 := .split 9 c232 c233 c234
private def c236 : Certificate 15 105 := .split 8 c230 c231 c235
private def c237 : Certificate 15 105 := .split 5 c222 c229 c236
private def c238 : Certificate 15 105 := .split 7 c214 c215 c237
private def c239 : Certificate 15 105 := .split 4 c212 c213 c238
private def c240 : Certificate 15 105 := .split 2 c195 c211 c239
private def c241 : Certificate 15 105 := .split 6 c178 c179 c240
private def c242 : Certificate 15 105 := .split 3 c176 c177 c241
private def c243 : Certificate 15 105 := .split 1 c120 c175 c242
private def c244 : Certificate 15 105 := .bad {0,1,3}
private def c245 : Certificate 15 105 := .bad {0,1,3}
private def c246 : Certificate 15 105 := .bad {0,1,6}
private def c247 : Certificate 15 105 := .bad {0,2,4}
private def c248 : Certificate 15 105 := .bad {0,2,4}
private def c249 : Certificate 15 105 := .bad {0,2,7}
private def c250 : Certificate 15 105 := .leaf 54
private def c251 : Certificate 15 105 := .leaf 81
private def c252 : Certificate 15 105 := .leaf 30
private def c253 : Certificate 15 105 := .split 8 c250 c251 c252
private def c254 : Certificate 15 105 := .bad {3,5,9}
private def c255 : Certificate 15 105 := .bad {3,5,9}
private def c256 : Certificate 15 105 := .split 9 c253 c254 c255
private def c257 : Certificate 15 105 := .bad {0,2,7}
private def c258 : Certificate 15 105 := .split 7 c249 c256 c257
private def c259 : Certificate 15 105 := .bad {1,2,5}
private def c260 : Certificate 15 105 := .bad {1,2,5}
private def c261 : Certificate 15 105 := .split 5 c258 c259 c260
private def c262 : Certificate 15 105 := .split 4 c247 c248 c261
private def c263 : Certificate 15 105 := .bad {1,2,5}
private def c264 : Certificate 15 105 := .bad {1,2,8}
private def c265 : Certificate 15 105 := .bad {1,2,8}
private def c266 : Certificate 15 105 := .bad {3,5,9}
private def c267 : Certificate 15 105 := .leaf 72
private def c268 : Certificate 15 105 := .leaf 99
private def c269 : Certificate 15 105 := .leaf 39
private def c270 : Certificate 15 105 := .split 4 c267 c268 c269
private def c271 : Certificate 15 105 := .bad {3,5,9}
private def c272 : Certificate 15 105 := .split 9 c266 c270 c271
private def c273 : Certificate 15 105 := .split 8 c264 c265 c272
private def c274 : Certificate 15 105 := .bad {0,2,7}
private def c275 : Certificate 15 105 := .bad {0,2,7}
private def c276 : Certificate 15 105 := .split 7 c273 c274 c275
private def c277 : Certificate 15 105 := .bad {1,2,5}
private def c278 : Certificate 15 105 := .split 5 c263 c276 c277
private def c279 : Certificate 15 105 := .bad {0,2,4}
private def c280 : Certificate 15 105 := .bad {0,2,4}
private def c281 : Certificate 15 105 := .bad {1,2,5}
private def c282 : Certificate 15 105 := .bad {1,2,5}
private def c283 : Certificate 15 105 := .bad {0,2,7}
private def c284 : Certificate 15 105 := .bad {0,2,7}
private def c285 : Certificate 15 105 := .bad {1,2,8}
private def c286 : Certificate 15 105 := .bad {1,2,8}
private def c287 : Certificate 15 105 := .bad {3,5,9}
private def c288 : Certificate 15 105 := .bad {3,5,9}
private def c289 : Certificate 15 105 := .leaf 4
private def c290 : Certificate 15 105 := .split 9 c287 c288 c289
private def c291 : Certificate 15 105 := .split 8 c285 c286 c290
private def c292 : Certificate 15 105 := .split 7 c283 c284 c291
private def c293 : Certificate 15 105 := .split 5 c281 c282 c292
private def c294 : Certificate 15 105 := .split 4 c279 c280 c293
private def c295 : Certificate 15 105 := .split 2 c262 c278 c294
private def c296 : Certificate 15 105 := .bad {0,1,6}
private def c297 : Certificate 15 105 := .split 6 c246 c295 c296
private def c298 : Certificate 15 105 := .split 3 c244 c245 c297
private def c299 : Certificate 15 105 := .bad {0,2,4}
private def c300 : Certificate 15 105 := .bad {0,2,4}
private def c301 : Certificate 15 105 := .bad {1,2,5}
private def c302 : Certificate 15 105 := .bad {1,2,5}
private def c303 : Certificate 15 105 := .bad {0,2,7}
private def c304 : Certificate 15 105 := .bad {1,2,8}
private def c305 : Certificate 15 105 := .bad {4,5,9}
private def c306 : Certificate 15 105 := .bad {4,5,9}
private def c307 : Certificate 15 105 := .leaf 75
private def c308 : Certificate 15 105 := .leaf 77
private def c309 : Certificate 15 105 := .leaf 76
private def c310 : Certificate 15 105 := .split 3 c307 c308 c309
private def c311 : Certificate 15 105 := .split 9 c305 c306 c310
private def c312 : Certificate 15 105 := .bad {1,2,8}
private def c313 : Certificate 15 105 := .split 8 c304 c311 c312
private def c314 : Certificate 15 105 := .bad {0,2,7}
private def c315 : Certificate 15 105 := .split 7 c303 c313 c314
private def c316 : Certificate 15 105 := .split 5 c301 c302 c315
private def c317 : Certificate 15 105 := .split 4 c299 c300 c316
private def c318 : Certificate 15 105 := .leaf 53
private def c319 : Certificate 15 105 := .leaf 68
private def c320 : Certificate 15 105 := .leaf 29
private def c321 : Certificate 15 105 := .split 9 c318 c319 c320
private def c322 : Certificate 15 105 := .bad {3,4,5}
private def c323 : Certificate 15 105 := .bad {3,4,5}
private def c324 : Certificate 15 105 := .split 5 c321 c322 c323
private def c325 : Certificate 15 105 := .bad {3,4,5}
private def c326 : Certificate 15 105 := .bad {3,4,9}
private def c327 : Certificate 15 105 := .bad {3,4,9}
private def c328 : Certificate 15 105 := .leaf 93
private def c329 : Certificate 15 105 := .split 9 c326 c327 c328
private def c330 : Certificate 15 105 := .bad {3,4,5}
private def c331 : Certificate 15 105 := .split 5 c325 c329 c330
private def c332 : Certificate 15 105 := .bad {3,4,5}
private def c333 : Certificate 15 105 := .bad {3,4,5}
private def c334 : Certificate 15 105 := .bad {3,4,9}
private def c335 : Certificate 15 105 := .bad {3,4,9}
private def c336 : Certificate 15 105 := .leaf 18
private def c337 : Certificate 15 105 := .split 9 c334 c335 c336
private def c338 : Certificate 15 105 := .split 5 c332 c333 c337
private def c339 : Certificate 15 105 := .split 4 c324 c331 c338
private def c340 : Certificate 15 105 := .bad {3,4,5}
private def c341 : Certificate 15 105 := .bad {3,4,5}
private def c342 : Certificate 15 105 := .bad {3,4,9}
private def c343 : Certificate 15 105 := .leaf 64
private def c344 : Certificate 15 105 := .bad {3,4,9}
private def c345 : Certificate 15 105 := .split 9 c342 c343 c344
private def c346 : Certificate 15 105 := .split 5 c340 c341 c345
private def c347 : Certificate 15 105 := .leaf 58
private def c348 : Certificate 15 105 := .leaf 97
private def c349 : Certificate 15 105 := .leaf 37
private def c350 : Certificate 15 105 := .split 5 c347 c348 c349
private def c351 : Certificate 15 105 := .bad {3,4,9}
private def c352 : Certificate 15 105 := .bad {3,4,9}
private def c353 : Certificate 15 105 := .split 9 c350 c351 c352
private def c354 : Certificate 15 105 := .bad {3,4,5}
private def c355 : Certificate 15 105 := .bad {3,4,5}
private def c356 : Certificate 15 105 := .bad {3,4,9}
private def c357 : Certificate 15 105 := .bad {3,4,9}
private def c358 : Certificate 15 105 := .leaf 20
private def c359 : Certificate 15 105 := .split 9 c356 c357 c358
private def c360 : Certificate 15 105 := .split 5 c354 c355 c359
private def c361 : Certificate 15 105 := .split 4 c346 c353 c360
private def c362 : Certificate 15 105 := .bad {3,4,5}
private def c363 : Certificate 15 105 := .bad {3,4,9}
private def c364 : Certificate 15 105 := .leaf 73
private def c365 : Certificate 15 105 := .bad {3,4,9}
private def c366 : Certificate 15 105 := .split 9 c363 c364 c365
private def c367 : Certificate 15 105 := .bad {3,4,5}
private def c368 : Certificate 15 105 := .split 5 c362 c366 c367
private def c369 : Certificate 15 105 := .bad {3,4,5}
private def c370 : Certificate 15 105 := .bad {3,4,9}
private def c371 : Certificate 15 105 := .leaf 100
private def c372 : Certificate 15 105 := .bad {3,4,9}
private def c373 : Certificate 15 105 := .split 9 c370 c371 c372
private def c374 : Certificate 15 105 := .bad {3,4,5}
private def c375 : Certificate 15 105 := .split 5 c369 c373 c374
private def c376 : Certificate 15 105 := .leaf 49
private def c377 : Certificate 15 105 := .bad {3,5,9}
private def c378 : Certificate 15 105 := .bad {3,5,9}
private def c379 : Certificate 15 105 := .split 9 c376 c377 c378
private def c380 : Certificate 15 105 := .bad {3,5,9}
private def c381 : Certificate 15 105 := .leaf 40
private def c382 : Certificate 15 105 := .bad {3,5,9}
private def c383 : Certificate 15 105 := .split 9 c380 c381 c382
private def c384 : Certificate 15 105 := .bad {3,5,9}
private def c385 : Certificate 15 105 := .bad {3,5,9}
private def c386 : Certificate 15 105 := .leaf 19
private def c387 : Certificate 15 105 := .split 9 c384 c385 c386
private def c388 : Certificate 15 105 := .split 5 c379 c383 c387
private def c389 : Certificate 15 105 := .split 4 c368 c375 c388
private def c390 : Certificate 15 105 := .split 3 c339 c361 c389
private def c391 : Certificate 15 105 := .bad {1,2,8}
private def c392 : Certificate 15 105 := .bad {1,2,8}
private def c393 : Certificate 15 105 := .split 8 c390 c391 c392
private def c394 : Certificate 15 105 := .bad {0,2,7}
private def c395 : Certificate 15 105 := .bad {0,2,7}
private def c396 : Certificate 15 105 := .split 7 c393 c394 c395
private def c397 : Certificate 15 105 := .bad {0,2,4}
private def c398 : Certificate 15 105 := .bad {0,2,4}
private def c399 : Certificate 15 105 := .bad {1,2,5}
private def c400 : Certificate 15 105 := .bad {1,2,5}
private def c401 : Certificate 15 105 := .bad {0,2,7}
private def c402 : Certificate 15 105 := .bad {0,2,7}
private def c403 : Certificate 15 105 := .bad {1,2,8}
private def c404 : Certificate 15 105 := .bad {1,2,8}
private def c405 : Certificate 15 105 := .bad {4,5,9}
private def c406 : Certificate 15 105 := .bad {4,5,9}
private def c407 : Certificate 15 105 := .leaf 12
private def c408 : Certificate 15 105 := .leaf 14
private def c409 : Certificate 15 105 := .leaf 13
private def c410 : Certificate 15 105 := .split 3 c407 c408 c409
private def c411 : Certificate 15 105 := .split 9 c405 c406 c410
private def c412 : Certificate 15 105 := .split 8 c403 c404 c411
private def c413 : Certificate 15 105 := .split 7 c401 c402 c412
private def c414 : Certificate 15 105 := .split 5 c399 c400 c413
private def c415 : Certificate 15 105 := .split 4 c397 c398 c414
private def c416 : Certificate 15 105 := .split 2 c317 c396 c415
private def c417 : Certificate 15 105 := .bad {0,1,6}
private def c418 : Certificate 15 105 := .bad {0,1,6}
private def c419 : Certificate 15 105 := .split 6 c416 c417 c418
private def c420 : Certificate 15 105 := .bad {0,1,3}
private def c421 : Certificate 15 105 := .bad {0,1,3}
private def c422 : Certificate 15 105 := .bad {0,1,6}
private def c423 : Certificate 15 105 := .bad {0,1,6}
private def c424 : Certificate 15 105 := .bad {0,2,4}
private def c425 : Certificate 15 105 := .bad {0,2,4}
private def c426 : Certificate 15 105 := .bad {1,2,5}
private def c427 : Certificate 15 105 := .bad {0,2,7}
private def c428 : Certificate 15 105 := .bad {1,2,8}
private def c429 : Certificate 15 105 := .bad {3,5,9}
private def c430 : Certificate 15 105 := .leaf 80
private def c431 : Certificate 15 105 := .bad {3,5,9}
private def c432 : Certificate 15 105 := .split 9 c429 c430 c431
private def c433 : Certificate 15 105 := .bad {1,2,8}
private def c434 : Certificate 15 105 := .split 8 c428 c432 c433
private def c435 : Certificate 15 105 := .bad {0,2,7}
private def c436 : Certificate 15 105 := .split 7 c427 c434 c435
private def c437 : Certificate 15 105 := .bad {1,2,5}
private def c438 : Certificate 15 105 := .split 5 c426 c436 c437
private def c439 : Certificate 15 105 := .split 4 c424 c425 c438
private def c440 : Certificate 15 105 := .bad {1,2,5}
private def c441 : Certificate 15 105 := .bad {1,2,8}
private def c442 : Certificate 15 105 := .bad {3,5,9}
private def c443 : Certificate 15 105 := .leaf 74
private def c444 : Certificate 15 105 := .leaf 101
private def c445 : Certificate 15 105 := .leaf 41
private def c446 : Certificate 15 105 := .split 4 c443 c444 c445
private def c447 : Certificate 15 105 := .bad {3,5,9}
private def c448 : Certificate 15 105 := .split 9 c442 c446 c447
private def c449 : Certificate 15 105 := .bad {1,2,8}
private def c450 : Certificate 15 105 := .split 8 c441 c448 c449
private def c451 : Certificate 15 105 := .bad {0,2,7}
private def c452 : Certificate 15 105 := .bad {0,2,7}
private def c453 : Certificate 15 105 := .split 7 c450 c451 c452
private def c454 : Certificate 15 105 := .bad {1,2,5}
private def c455 : Certificate 15 105 := .split 5 c440 c453 c454
private def c456 : Certificate 15 105 := .bad {0,2,4}
private def c457 : Certificate 15 105 := .bad {0,2,4}
private def c458 : Certificate 15 105 := .bad {0,2,7}
private def c459 : Certificate 15 105 := .bad {0,2,7}
private def c460 : Certificate 15 105 := .leaf 47
private def c461 : Certificate 15 105 := .bad {3,5,9}
private def c462 : Certificate 15 105 := .bad {3,5,9}
private def c463 : Certificate 15 105 := .split 9 c460 c461 c462
private def c464 : Certificate 15 105 := .bad {1,5,8}
private def c465 : Certificate 15 105 := .bad {1,5,8}
private def c466 : Certificate 15 105 := .split 8 c463 c464 c465
private def c467 : Certificate 15 105 := .bad {1,5,8}
private def c468 : Certificate 15 105 := .bad {3,5,9}
private def c469 : Certificate 15 105 := .leaf 26
private def c470 : Certificate 15 105 := .bad {3,5,9}
private def c471 : Certificate 15 105 := .split 9 c468 c469 c470
private def c472 : Certificate 15 105 := .bad {1,5,8}
private def c473 : Certificate 15 105 := .split 8 c467 c471 c472
private def c474 : Certificate 15 105 := .bad {1,5,8}
private def c475 : Certificate 15 105 := .bad {1,5,8}
private def c476 : Certificate 15 105 := .bad {3,5,9}
private def c477 : Certificate 15 105 := .bad {3,5,9}
private def c478 : Certificate 15 105 := .leaf 8
private def c479 : Certificate 15 105 := .split 9 c476 c477 c478
private def c480 : Certificate 15 105 := .split 8 c474 c475 c479
private def c481 : Certificate 15 105 := .split 5 c466 c473 c480
private def c482 : Certificate 15 105 := .split 7 c458 c459 c481
private def c483 : Certificate 15 105 := .split 4 c456 c457 c482
private def c484 : Certificate 15 105 := .split 2 c439 c455 c483
private def c485 : Certificate 15 105 := .split 6 c422 c423 c484
private def c486 : Certificate 15 105 := .split 3 c420 c421 c485
private def c487 : Certificate 15 105 := .split 1 c298 c419 c486
private def c488 : Certificate 15 105 := .bad {0,1,3}
private def c489 : Certificate 15 105 := .bad {0,1,6}
private def c490 : Certificate 15 105 := .bad {0,2,4}
private def c491 : Certificate 15 105 := .bad {0,2,7}
private def c492 : Certificate 15 105 := .leaf 56
private def c493 : Certificate 15 105 := .leaf 83
private def c494 : Certificate 15 105 := .leaf 32
private def c495 : Certificate 15 105 := .split 8 c492 c493 c494
private def c496 : Certificate 15 105 := .bad {3,4,9}
private def c497 : Certificate 15 105 := .bad {3,4,9}
private def c498 : Certificate 15 105 := .split 9 c495 c496 c497
private def c499 : Certificate 15 105 := .bad {0,2,7}
private def c500 : Certificate 15 105 := .split 7 c491 c498 c499
private def c501 : Certificate 15 105 := .bad {1,2,5}
private def c502 : Certificate 15 105 := .bad {1,2,5}
private def c503 : Certificate 15 105 := .split 5 c500 c501 c502
private def c504 : Certificate 15 105 := .bad {0,2,4}
private def c505 : Certificate 15 105 := .split 4 c490 c503 c504
private def c506 : Certificate 15 105 := .bad {0,2,4}
private def c507 : Certificate 15 105 := .bad {1,2,5}
private def c508 : Certificate 15 105 := .bad {0,2,7}
private def c509 : Certificate 15 105 := .bad {1,2,8}
private def c510 : Certificate 15 105 := .bad {1,2,8}
private def c511 : Certificate 15 105 := .leaf 94
private def c512 : Certificate 15 105 := .bad {3,4,9}
private def c513 : Certificate 15 105 := .bad {3,4,9}
private def c514 : Certificate 15 105 := .split 9 c511 c512 c513
private def c515 : Certificate 15 105 := .split 8 c509 c510 c514
private def c516 : Certificate 15 105 := .bad {0,2,7}
private def c517 : Certificate 15 105 := .split 7 c508 c515 c516
private def c518 : Certificate 15 105 := .bad {1,2,5}
private def c519 : Certificate 15 105 := .split 5 c507 c517 c518
private def c520 : Certificate 15 105 := .bad {0,2,4}
private def c521 : Certificate 15 105 := .split 4 c506 c519 c520
private def c522 : Certificate 15 105 := .bad {1,2,5}
private def c523 : Certificate 15 105 := .bad {1,2,5}
private def c524 : Certificate 15 105 := .bad {1,2,8}
private def c525 : Certificate 15 105 := .bad {1,2,8}
private def c526 : Certificate 15 105 := .bad {3,4,9}
private def c527 : Certificate 15 105 := .leaf 60
private def c528 : Certificate 15 105 := .bad {3,4,9}
private def c529 : Certificate 15 105 := .split 9 c526 c527 c528
private def c530 : Certificate 15 105 := .bad {0,4,7}
private def c531 : Certificate 15 105 := .bad {0,4,7}
private def c532 : Certificate 15 105 := .split 7 c529 c530 c531
private def c533 : Certificate 15 105 := .bad {0,4,7}
private def c534 : Certificate 15 105 := .leaf 21
private def c535 : Certificate 15 105 := .bad {3,4,9}
private def c536 : Certificate 15 105 := .bad {3,4,9}
private def c537 : Certificate 15 105 := .split 9 c534 c535 c536
private def c538 : Certificate 15 105 := .bad {0,4,7}
private def c539 : Certificate 15 105 := .split 7 c533 c537 c538
private def c540 : Certificate 15 105 := .bad {0,4,7}
private def c541 : Certificate 15 105 := .bad {0,4,7}
private def c542 : Certificate 15 105 := .bad {3,4,9}
private def c543 : Certificate 15 105 := .bad {3,4,9}
private def c544 : Certificate 15 105 := .leaf 9
private def c545 : Certificate 15 105 := .split 9 c542 c543 c544
private def c546 : Certificate 15 105 := .split 7 c540 c541 c545
private def c547 : Certificate 15 105 := .split 4 c532 c539 c546
private def c548 : Certificate 15 105 := .split 8 c524 c525 c547
private def c549 : Certificate 15 105 := .split 5 c522 c523 c548
private def c550 : Certificate 15 105 := .split 2 c505 c521 c549
private def c551 : Certificate 15 105 := .bad {0,1,6}
private def c552 : Certificate 15 105 := .split 6 c489 c550 c551
private def c553 : Certificate 15 105 := .bad {0,1,3}
private def c554 : Certificate 15 105 := .split 3 c488 c552 c553
private def c555 : Certificate 15 105 := .bad {0,1,3}
private def c556 : Certificate 15 105 := .bad {0,1,6}
private def c557 : Certificate 15 105 := .bad {0,2,4}
private def c558 : Certificate 15 105 := .bad {1,2,5}
private def c559 : Certificate 15 105 := .bad {1,2,5}
private def c560 : Certificate 15 105 := .bad {0,2,7}
private def c561 : Certificate 15 105 := .bad {1,2,8}
private def c562 : Certificate 15 105 := .leaf 79
private def c563 : Certificate 15 105 := .bad {3,4,9}
private def c564 : Certificate 15 105 := .bad {3,4,9}
private def c565 : Certificate 15 105 := .split 9 c562 c563 c564
private def c566 : Certificate 15 105 := .bad {1,2,8}
private def c567 : Certificate 15 105 := .split 8 c561 c565 c566
private def c568 : Certificate 15 105 := .bad {0,2,7}
private def c569 : Certificate 15 105 := .split 7 c560 c567 c568
private def c570 : Certificate 15 105 := .split 5 c558 c559 c569
private def c571 : Certificate 15 105 := .bad {0,2,4}
private def c572 : Certificate 15 105 := .split 4 c557 c570 c571
private def c573 : Certificate 15 105 := .bad {0,2,4}
private def c574 : Certificate 15 105 := .bad {0,2,7}
private def c575 : Certificate 15 105 := .leaf 59
private def c576 : Certificate 15 105 := .leaf 98
private def c577 : Certificate 15 105 := .leaf 38
private def c578 : Certificate 15 105 := .split 5 c575 c576 c577
private def c579 : Certificate 15 105 := .bad {3,4,9}
private def c580 : Certificate 15 105 := .bad {3,4,9}
private def c581 : Certificate 15 105 := .split 9 c578 c579 c580
private def c582 : Certificate 15 105 := .bad {1,2,8}
private def c583 : Certificate 15 105 := .bad {1,2,8}
private def c584 : Certificate 15 105 := .split 8 c581 c582 c583
private def c585 : Certificate 15 105 := .bad {0,2,7}
private def c586 : Certificate 15 105 := .split 7 c574 c584 c585
private def c587 : Certificate 15 105 := .bad {0,2,4}
private def c588 : Certificate 15 105 := .split 4 c573 c586 c587
private def c589 : Certificate 15 105 := .bad {1,2,5}
private def c590 : Certificate 15 105 := .bad {1,2,5}
private def c591 : Certificate 15 105 := .bad {1,2,8}
private def c592 : Certificate 15 105 := .bad {1,2,8}
private def c593 : Certificate 15 105 := .bad {3,4,9}
private def c594 : Certificate 15 105 := .leaf 62
private def c595 : Certificate 15 105 := .bad {3,4,9}
private def c596 : Certificate 15 105 := .split 9 c593 c594 c595
private def c597 : Certificate 15 105 := .bad {0,4,7}
private def c598 : Certificate 15 105 := .bad {0,4,7}
private def c599 : Certificate 15 105 := .split 7 c596 c597 c598
private def c600 : Certificate 15 105 := .bad {0,4,7}
private def c601 : Certificate 15 105 := .leaf 23
private def c602 : Certificate 15 105 := .bad {3,4,9}
private def c603 : Certificate 15 105 := .bad {3,4,9}
private def c604 : Certificate 15 105 := .split 9 c601 c602 c603
private def c605 : Certificate 15 105 := .bad {0,4,7}
private def c606 : Certificate 15 105 := .split 7 c600 c604 c605
private def c607 : Certificate 15 105 := .bad {0,4,7}
private def c608 : Certificate 15 105 := .bad {0,4,7}
private def c609 : Certificate 15 105 := .bad {3,4,9}
private def c610 : Certificate 15 105 := .bad {3,4,9}
private def c611 : Certificate 15 105 := .leaf 11
private def c612 : Certificate 15 105 := .split 9 c609 c610 c611
private def c613 : Certificate 15 105 := .split 7 c607 c608 c612
private def c614 : Certificate 15 105 := .split 4 c599 c606 c613
private def c615 : Certificate 15 105 := .split 8 c591 c592 c614
private def c616 : Certificate 15 105 := .split 5 c589 c590 c615
private def c617 : Certificate 15 105 := .split 2 c572 c588 c616
private def c618 : Certificate 15 105 := .bad {0,1,6}
private def c619 : Certificate 15 105 := .split 6 c556 c617 c618
private def c620 : Certificate 15 105 := .bad {0,1,3}
private def c621 : Certificate 15 105 := .split 3 c555 c619 c620
private def c622 : Certificate 15 105 := .bad {0,2,4}
private def c623 : Certificate 15 105 := .bad {1,2,5}
private def c624 : Certificate 15 105 := .bad {0,2,7}
private def c625 : Certificate 15 105 := .bad {1,2,8}
private def c626 : Certificate 15 105 := .bad {3,4,9}
private def c627 : Certificate 15 105 := .bad {3,4,9}
private def c628 : Certificate 15 105 := .leaf 87
private def c629 : Certificate 15 105 := .split 9 c626 c627 c628
private def c630 : Certificate 15 105 := .bad {0,3,6}
private def c631 : Certificate 15 105 := .bad {0,3,6}
private def c632 : Certificate 15 105 := .split 6 c629 c630 c631
private def c633 : Certificate 15 105 := .bad {0,3,6}
private def c634 : Certificate 15 105 := .leaf 88
private def c635 : Certificate 15 105 := .bad {3,4,9}
private def c636 : Certificate 15 105 := .bad {3,4,9}
private def c637 : Certificate 15 105 := .split 9 c634 c635 c636
private def c638 : Certificate 15 105 := .bad {0,3,6}
private def c639 : Certificate 15 105 := .split 6 c633 c637 c638
private def c640 : Certificate 15 105 := .bad {0,3,6}
private def c641 : Certificate 15 105 := .bad {0,3,6}
private def c642 : Certificate 15 105 := .bad {3,4,9}
private def c643 : Certificate 15 105 := .leaf 89
private def c644 : Certificate 15 105 := .bad {3,4,9}
private def c645 : Certificate 15 105 := .split 9 c642 c643 c644
private def c646 : Certificate 15 105 := .split 6 c640 c641 c645
private def c647 : Certificate 15 105 := .split 3 c632 c639 c646
private def c648 : Certificate 15 105 := .bad {1,2,8}
private def c649 : Certificate 15 105 := .split 8 c625 c647 c648
private def c650 : Certificate 15 105 := .bad {0,2,7}
private def c651 : Certificate 15 105 := .split 7 c624 c649 c650
private def c652 : Certificate 15 105 := .bad {1,2,5}
private def c653 : Certificate 15 105 := .split 5 c623 c651 c652
private def c654 : Certificate 15 105 := .bad {0,2,4}
private def c655 : Certificate 15 105 := .split 4 c622 c653 c654
private def c656 : Certificate 15 105 := .bad {0,2,4}
private def c657 : Certificate 15 105 := .bad {1,2,5}
private def c658 : Certificate 15 105 := .bad {0,2,7}
private def c659 : Certificate 15 105 := .bad {1,2,8}
private def c660 : Certificate 15 105 := .bad {3,4,9}
private def c661 : Certificate 15 105 := .bad {3,4,9}
private def c662 : Certificate 15 105 := .leaf 102
private def c663 : Certificate 15 105 := .split 9 c660 c661 c662
private def c664 : Certificate 15 105 := .bad {0,3,6}
private def c665 : Certificate 15 105 := .bad {0,3,6}
private def c666 : Certificate 15 105 := .split 6 c663 c664 c665
private def c667 : Certificate 15 105 := .bad {0,3,6}
private def c668 : Certificate 15 105 := .leaf 103
private def c669 : Certificate 15 105 := .bad {3,4,9}
private def c670 : Certificate 15 105 := .bad {3,4,9}
private def c671 : Certificate 15 105 := .split 9 c668 c669 c670
private def c672 : Certificate 15 105 := .bad {0,3,6}
private def c673 : Certificate 15 105 := .split 6 c667 c671 c672
private def c674 : Certificate 15 105 := .bad {0,3,6}
private def c675 : Certificate 15 105 := .bad {0,3,6}
private def c676 : Certificate 15 105 := .bad {3,4,9}
private def c677 : Certificate 15 105 := .leaf 104
private def c678 : Certificate 15 105 := .bad {3,4,9}
private def c679 : Certificate 15 105 := .split 9 c676 c677 c678
private def c680 : Certificate 15 105 := .split 6 c674 c675 c679
private def c681 : Certificate 15 105 := .split 3 c666 c673 c680
private def c682 : Certificate 15 105 := .bad {1,2,8}
private def c683 : Certificate 15 105 := .split 8 c659 c681 c682
private def c684 : Certificate 15 105 := .bad {0,2,7}
private def c685 : Certificate 15 105 := .split 7 c658 c683 c684
private def c686 : Certificate 15 105 := .bad {1,2,5}
private def c687 : Certificate 15 105 := .split 5 c657 c685 c686
private def c688 : Certificate 15 105 := .bad {0,2,4}
private def c689 : Certificate 15 105 := .split 4 c656 c687 c688
private def c690 : Certificate 15 105 := .leaf 51
private def c691 : Certificate 15 105 := .leaf 66
private def c692 : Certificate 15 105 := .leaf 27
private def c693 : Certificate 15 105 := .split 9 c690 c691 c692
private def c694 : Certificate 15 105 := .bad {1,5,8}
private def c695 : Certificate 15 105 := .bad {1,5,8}
private def c696 : Certificate 15 105 := .split 8 c693 c694 c695
private def c697 : Certificate 15 105 := .bad {0,4,7}
private def c698 : Certificate 15 105 := .bad {0,4,7}
private def c699 : Certificate 15 105 := .split 7 c696 c697 c698
private def c700 : Certificate 15 105 := .bad {3,4,5}
private def c701 : Certificate 15 105 := .bad {3,4,5}
private def c702 : Certificate 15 105 := .split 5 c699 c700 c701
private def c703 : Certificate 15 105 := .bad {3,4,5}
private def c704 : Certificate 15 105 := .bad {0,4,7}
private def c705 : Certificate 15 105 := .bad {1,5,8}
private def c706 : Certificate 15 105 := .bad {3,4,9}
private def c707 : Certificate 15 105 := .bad {3,4,9}
private def c708 : Certificate 15 105 := .leaf 42
private def c709 : Certificate 15 105 := .split 9 c706 c707 c708
private def c710 : Certificate 15 105 := .bad {1,5,8}
private def c711 : Certificate 15 105 := .split 8 c705 c709 c710
private def c712 : Certificate 15 105 := .bad {0,4,7}
private def c713 : Certificate 15 105 := .split 7 c704 c711 c712
private def c714 : Certificate 15 105 := .bad {3,4,5}
private def c715 : Certificate 15 105 := .split 5 c703 c713 c714
private def c716 : Certificate 15 105 := .bad {3,4,5}
private def c717 : Certificate 15 105 := .bad {3,4,5}
private def c718 : Certificate 15 105 := .bad {0,4,7}
private def c719 : Certificate 15 105 := .bad {0,4,7}
private def c720 : Certificate 15 105 := .bad {1,5,8}
private def c721 : Certificate 15 105 := .bad {1,5,8}
private def c722 : Certificate 15 105 := .bad {3,4,9}
private def c723 : Certificate 15 105 := .bad {3,4,9}
private def c724 : Certificate 15 105 := .leaf 3
private def c725 : Certificate 15 105 := .split 9 c722 c723 c724
private def c726 : Certificate 15 105 := .split 8 c720 c721 c725
private def c727 : Certificate 15 105 := .split 7 c718 c719 c726
private def c728 : Certificate 15 105 := .split 5 c716 c717 c727
private def c729 : Certificate 15 105 := .split 4 c702 c715 c728
private def c730 : Certificate 15 105 := .bad {0,3,6}
private def c731 : Certificate 15 105 := .bad {0,3,6}
private def c732 : Certificate 15 105 := .split 6 c729 c730 c731
private def c733 : Certificate 15 105 := .bad {0,3,6}
private def c734 : Certificate 15 105 := .bad {3,4,5}
private def c735 : Certificate 15 105 := .bad {3,4,5}
private def c736 : Certificate 15 105 := .bad {1,5,8}
private def c737 : Certificate 15 105 := .bad {1,5,8}
private def c738 : Certificate 15 105 := .bad {3,4,9}
private def c739 : Certificate 15 105 := .leaf 61
private def c740 : Certificate 15 105 := .bad {3,4,9}
private def c741 : Certificate 15 105 := .split 9 c738 c739 c740
private def c742 : Certificate 15 105 := .split 8 c736 c737 c741
private def c743 : Certificate 15 105 := .bad {0,4,7}
private def c744 : Certificate 15 105 := .bad {0,4,7}
private def c745 : Certificate 15 105 := .split 7 c742 c743 c744
private def c746 : Certificate 15 105 := .split 5 c734 c735 c745
private def c747 : Certificate 15 105 := .bad {0,4,7}
private def c748 : Certificate 15 105 := .leaf 50
private def c749 : Certificate 15 105 := .bad {1,5,8}
private def c750 : Certificate 15 105 := .bad {1,5,8}
private def c751 : Certificate 15 105 := .split 8 c748 c749 c750
private def c752 : Certificate 15 105 := .bad {1,5,8}
private def c753 : Certificate 15 105 := .leaf 43
private def c754 : Certificate 15 105 := .bad {1,5,8}
private def c755 : Certificate 15 105 := .split 8 c752 c753 c754
private def c756 : Certificate 15 105 := .bad {1,5,8}
private def c757 : Certificate 15 105 := .bad {1,5,8}
private def c758 : Certificate 15 105 := .leaf 22
private def c759 : Certificate 15 105 := .split 8 c756 c757 c758
private def c760 : Certificate 15 105 := .split 5 c751 c755 c759
private def c761 : Certificate 15 105 := .bad {3,4,9}
private def c762 : Certificate 15 105 := .bad {3,4,9}
private def c763 : Certificate 15 105 := .split 9 c760 c761 c762
private def c764 : Certificate 15 105 := .bad {0,4,7}
private def c765 : Certificate 15 105 := .split 7 c747 c763 c764
private def c766 : Certificate 15 105 := .bad {3,4,5}
private def c767 : Certificate 15 105 := .bad {3,4,5}
private def c768 : Certificate 15 105 := .bad {0,4,7}
private def c769 : Certificate 15 105 := .bad {0,4,7}
private def c770 : Certificate 15 105 := .bad {1,5,8}
private def c771 : Certificate 15 105 := .bad {1,5,8}
private def c772 : Certificate 15 105 := .bad {3,4,9}
private def c773 : Certificate 15 105 := .bad {3,4,9}
private def c774 : Certificate 15 105 := .leaf 10
private def c775 : Certificate 15 105 := .split 9 c772 c773 c774
private def c776 : Certificate 15 105 := .split 8 c770 c771 c775
private def c777 : Certificate 15 105 := .split 7 c768 c769 c776
private def c778 : Certificate 15 105 := .split 5 c766 c767 c777
private def c779 : Certificate 15 105 := .split 4 c746 c765 c778
private def c780 : Certificate 15 105 := .bad {0,3,6}
private def c781 : Certificate 15 105 := .split 6 c733 c779 c780
private def c782 : Certificate 15 105 := .bad {0,3,6}
private def c783 : Certificate 15 105 := .bad {0,3,6}
private def c784 : Certificate 15 105 := .bad {3,4,5}
private def c785 : Certificate 15 105 := .bad {1,5,8}
private def c786 : Certificate 15 105 := .bad {3,4,9}
private def c787 : Certificate 15 105 := .leaf 65
private def c788 : Certificate 15 105 := .bad {3,4,9}
private def c789 : Certificate 15 105 := .split 9 c786 c787 c788
private def c790 : Certificate 15 105 := .bad {1,5,8}
private def c791 : Certificate 15 105 := .split 8 c785 c789 c790
private def c792 : Certificate 15 105 := .bad {0,4,7}
private def c793 : Certificate 15 105 := .bad {0,4,7}
private def c794 : Certificate 15 105 := .split 7 c791 c792 c793
private def c795 : Certificate 15 105 := .bad {3,4,5}
private def c796 : Certificate 15 105 := .split 5 c784 c794 c795
private def c797 : Certificate 15 105 := .bad {3,4,5}
private def c798 : Certificate 15 105 := .bad {0,4,7}
private def c799 : Certificate 15 105 := .bad {1,5,8}
private def c800 : Certificate 15 105 := .bad {3,4,9}
private def c801 : Certificate 15 105 := .leaf 44
private def c802 : Certificate 15 105 := .bad {3,4,9}
private def c803 : Certificate 15 105 := .split 9 c800 c801 c802
private def c804 : Certificate 15 105 := .bad {1,5,8}
private def c805 : Certificate 15 105 := .split 8 c799 c803 c804
private def c806 : Certificate 15 105 := .bad {0,4,7}
private def c807 : Certificate 15 105 := .split 7 c798 c805 c806
private def c808 : Certificate 15 105 := .bad {3,4,5}
private def c809 : Certificate 15 105 := .split 5 c797 c807 c808
private def c810 : Certificate 15 105 := .bad {0,4,7}
private def c811 : Certificate 15 105 := .bad {0,4,7}
private def c812 : Certificate 15 105 := .leaf 46
private def c813 : Certificate 15 105 := .bad {3,5,9}
private def c814 : Certificate 15 105 := .bad {3,5,9}
private def c815 : Certificate 15 105 := .split 9 c812 c813 c814
private def c816 : Certificate 15 105 := .bad {1,5,8}
private def c817 : Certificate 15 105 := .bad {1,5,8}
private def c818 : Certificate 15 105 := .split 8 c815 c816 c817
private def c819 : Certificate 15 105 := .bad {1,5,8}
private def c820 : Certificate 15 105 := .bad {3,5,9}
private def c821 : Certificate 15 105 := .leaf 25
private def c822 : Certificate 15 105 := .bad {3,5,9}
private def c823 : Certificate 15 105 := .split 9 c820 c821 c822
private def c824 : Certificate 15 105 := .bad {1,5,8}
private def c825 : Certificate 15 105 := .split 8 c819 c823 c824
private def c826 : Certificate 15 105 := .bad {1,5,8}
private def c827 : Certificate 15 105 := .bad {1,5,8}
private def c828 : Certificate 15 105 := .bad {3,5,9}
private def c829 : Certificate 15 105 := .bad {3,5,9}
private def c830 : Certificate 15 105 := .leaf 7
private def c831 : Certificate 15 105 := .split 9 c828 c829 c830
private def c832 : Certificate 15 105 := .split 8 c826 c827 c831
private def c833 : Certificate 15 105 := .split 5 c818 c825 c832
private def c834 : Certificate 15 105 := .split 7 c810 c811 c833
private def c835 : Certificate 15 105 := .split 4 c796 c809 c834
private def c836 : Certificate 15 105 := .split 6 c782 c783 c835
private def c837 : Certificate 15 105 := .split 3 c732 c781 c836
private def c838 : Certificate 15 105 := .split 2 c655 c689 c837
private def c839 : Certificate 15 105 := .split 1 c554 c621 c838
private def c840 : Certificate 15 105 := .split 0 c243 c487 c839

def SixAnchor0Certificate : Certificate 15 105 := c840

private def p840 : Fin 15 → Option (Fin 3) := fun _ => none
private def p243 : Fin 15 → Option (Fin 3) := Function.update p840 0 (some 0)
private def p120 : Fin 15 → Option (Fin 3) := Function.update p243 1 (some 0)
private def p117 : Fin 15 → Option (Fin 3) := Function.update p120 3 (some 0)
private def p78 : Fin 15 → Option (Fin 3) := Function.update p117 2 (some 0)
private def p75 : Fin 15 → Option (Fin 3) := Function.update p78 4 (some 0)
private def p72 : Fin 15 → Option (Fin 3) := Function.update p75 5 (some 0)
private def p21 : Fin 15 → Option (Fin 3) := Function.update p72 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkCertificateUsing sixRows domain allow p21 c21 = true := by
  decide +kernel

private def p43 : Fin 15 → Option (Fin 3) := Function.update p72 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkCertificateUsing sixRows domain allow p43 c43 = true := by
  decide +kernel

private def p71 : Fin 15 → Option (Fin 3) := Function.update p72 6 (some 2)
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

private def p175 : Fin 15 → Option (Fin 3) := Function.update p243 1 (some 1)
private def p121 : Fin 15 → Option (Fin 3) := Function.update p175 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked121 : checkCertificateUsing sixRows domain allow p121 c121 = true := by
  decide +kernel

private def p173 : Fin 15 → Option (Fin 3) := Function.update p175 3 (some 1)
private def p122 : Fin 15 → Option (Fin 3) := Function.update p173 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked122 : checkCertificateUsing sixRows domain allow p122 c122 = true := by
  decide +kernel

private def p123 : Fin 15 → Option (Fin 3) := Function.update p173 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked123 : checkCertificateUsing sixRows domain allow p123 c123 = true := by
  decide +kernel

private def p172 : Fin 15 → Option (Fin 3) := Function.update p173 6 (some 2)
private def p139 : Fin 15 → Option (Fin 3) := Function.update p172 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked139 : checkCertificateUsing sixRows domain allow p139 c139 = true := by
  decide +kernel

private def p155 : Fin 15 → Option (Fin 3) := Function.update p172 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked155 : checkCertificateUsing sixRows domain allow p155 c155 = true := by
  decide +kernel

private def p171 : Fin 15 → Option (Fin 3) := Function.update p172 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked171 : checkCertificateUsing sixRows domain allow p171 c171 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked172 : checkCertificateUsing sixRows domain allow p172 c172 = true := by
  change (checkCertificateUsing sixRows domain allow p139 c139 && checkCertificateUsing sixRows domain allow p155 c155 && checkCertificateUsing sixRows domain allow p171 c171) = true
  simp only [checked139, checked155, checked171] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked173 : checkCertificateUsing sixRows domain allow p173 c173 = true := by
  change (checkCertificateUsing sixRows domain allow p122 c122 && checkCertificateUsing sixRows domain allow p123 c123 && checkCertificateUsing sixRows domain allow p172 c172) = true
  simp only [checked122, checked123, checked172] <;> rfl

private def p174 : Fin 15 → Option (Fin 3) := Function.update p175 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked174 : checkCertificateUsing sixRows domain allow p174 c174 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked175 : checkCertificateUsing sixRows domain allow p175 c175 = true := by
  change (checkCertificateUsing sixRows domain allow p121 c121 && checkCertificateUsing sixRows domain allow p173 c173 && checkCertificateUsing sixRows domain allow p174 c174) = true
  simp only [checked121, checked173, checked174] <;> rfl

private def p242 : Fin 15 → Option (Fin 3) := Function.update p243 1 (some 2)
private def p176 : Fin 15 → Option (Fin 3) := Function.update p242 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked176 : checkCertificateUsing sixRows domain allow p176 c176 = true := by
  decide +kernel

private def p177 : Fin 15 → Option (Fin 3) := Function.update p242 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked177 : checkCertificateUsing sixRows domain allow p177 c177 = true := by
  decide +kernel

private def p241 : Fin 15 → Option (Fin 3) := Function.update p242 3 (some 2)
private def p178 : Fin 15 → Option (Fin 3) := Function.update p241 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked178 : checkCertificateUsing sixRows domain allow p178 c178 = true := by
  decide +kernel

private def p179 : Fin 15 → Option (Fin 3) := Function.update p241 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked179 : checkCertificateUsing sixRows domain allow p179 c179 = true := by
  decide +kernel

private def p240 : Fin 15 → Option (Fin 3) := Function.update p241 6 (some 2)
private def p195 : Fin 15 → Option (Fin 3) := Function.update p240 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked195 : checkCertificateUsing sixRows domain allow p195 c195 = true := by
  decide +kernel

private def p211 : Fin 15 → Option (Fin 3) := Function.update p240 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked211 : checkCertificateUsing sixRows domain allow p211 c211 = true := by
  decide +kernel

private def p239 : Fin 15 → Option (Fin 3) := Function.update p240 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked239 : checkCertificateUsing sixRows domain allow p239 c239 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked240 : checkCertificateUsing sixRows domain allow p240 c240 = true := by
  change (checkCertificateUsing sixRows domain allow p195 c195 && checkCertificateUsing sixRows domain allow p211 c211 && checkCertificateUsing sixRows domain allow p239 c239) = true
  simp only [checked195, checked211, checked239] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked241 : checkCertificateUsing sixRows domain allow p241 c241 = true := by
  change (checkCertificateUsing sixRows domain allow p178 c178 && checkCertificateUsing sixRows domain allow p179 c179 && checkCertificateUsing sixRows domain allow p240 c240) = true
  simp only [checked178, checked179, checked240] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked242 : checkCertificateUsing sixRows domain allow p242 c242 = true := by
  change (checkCertificateUsing sixRows domain allow p176 c176 && checkCertificateUsing sixRows domain allow p177 c177 && checkCertificateUsing sixRows domain allow p241 c241) = true
  simp only [checked176, checked177, checked241] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked243 : checkCertificateUsing sixRows domain allow p243 c243 = true := by
  change (checkCertificateUsing sixRows domain allow p120 c120 && checkCertificateUsing sixRows domain allow p175 c175 && checkCertificateUsing sixRows domain allow p242 c242) = true
  simp only [checked120, checked175, checked242] <;> rfl

private def p487 : Fin 15 → Option (Fin 3) := Function.update p840 0 (some 1)
private def p298 : Fin 15 → Option (Fin 3) := Function.update p487 1 (some 0)
private def p244 : Fin 15 → Option (Fin 3) := Function.update p298 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked244 : checkCertificateUsing sixRows domain allow p244 c244 = true := by
  decide +kernel

private def p245 : Fin 15 → Option (Fin 3) := Function.update p298 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked245 : checkCertificateUsing sixRows domain allow p245 c245 = true := by
  decide +kernel

private def p297 : Fin 15 → Option (Fin 3) := Function.update p298 3 (some 2)
private def p246 : Fin 15 → Option (Fin 3) := Function.update p297 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked246 : checkCertificateUsing sixRows domain allow p246 c246 = true := by
  decide +kernel

private def p295 : Fin 15 → Option (Fin 3) := Function.update p297 6 (some 1)
private def p262 : Fin 15 → Option (Fin 3) := Function.update p295 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked262 : checkCertificateUsing sixRows domain allow p262 c262 = true := by
  decide +kernel

private def p278 : Fin 15 → Option (Fin 3) := Function.update p295 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked278 : checkCertificateUsing sixRows domain allow p278 c278 = true := by
  decide +kernel

private def p294 : Fin 15 → Option (Fin 3) := Function.update p295 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked294 : checkCertificateUsing sixRows domain allow p294 c294 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked295 : checkCertificateUsing sixRows domain allow p295 c295 = true := by
  change (checkCertificateUsing sixRows domain allow p262 c262 && checkCertificateUsing sixRows domain allow p278 c278 && checkCertificateUsing sixRows domain allow p294 c294) = true
  simp only [checked262, checked278, checked294] <;> rfl

private def p296 : Fin 15 → Option (Fin 3) := Function.update p297 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked296 : checkCertificateUsing sixRows domain allow p296 c296 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked297 : checkCertificateUsing sixRows domain allow p297 c297 = true := by
  change (checkCertificateUsing sixRows domain allow p246 c246 && checkCertificateUsing sixRows domain allow p295 c295 && checkCertificateUsing sixRows domain allow p296 c296) = true
  simp only [checked246, checked295, checked296] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked298 : checkCertificateUsing sixRows domain allow p298 c298 = true := by
  change (checkCertificateUsing sixRows domain allow p244 c244 && checkCertificateUsing sixRows domain allow p245 c245 && checkCertificateUsing sixRows domain allow p297 c297) = true
  simp only [checked244, checked245, checked297] <;> rfl

private def p419 : Fin 15 → Option (Fin 3) := Function.update p487 1 (some 1)
private def p416 : Fin 15 → Option (Fin 3) := Function.update p419 6 (some 0)
private def p317 : Fin 15 → Option (Fin 3) := Function.update p416 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked317 : checkCertificateUsing sixRows domain allow p317 c317 = true := by
  decide +kernel

private def p396 : Fin 15 → Option (Fin 3) := Function.update p416 2 (some 1)
private def p393 : Fin 15 → Option (Fin 3) := Function.update p396 7 (some 0)
private def p390 : Fin 15 → Option (Fin 3) := Function.update p393 8 (some 0)
private def p339 : Fin 15 → Option (Fin 3) := Function.update p390 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked339 : checkCertificateUsing sixRows domain allow p339 c339 = true := by
  decide +kernel

private def p361 : Fin 15 → Option (Fin 3) := Function.update p390 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked361 : checkCertificateUsing sixRows domain allow p361 c361 = true := by
  decide +kernel

private def p389 : Fin 15 → Option (Fin 3) := Function.update p390 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked389 : checkCertificateUsing sixRows domain allow p389 c389 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked390 : checkCertificateUsing sixRows domain allow p390 c390 = true := by
  change (checkCertificateUsing sixRows domain allow p339 c339 && checkCertificateUsing sixRows domain allow p361 c361 && checkCertificateUsing sixRows domain allow p389 c389) = true
  simp only [checked339, checked361, checked389] <;> rfl

private def p391 : Fin 15 → Option (Fin 3) := Function.update p393 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked391 : checkCertificateUsing sixRows domain allow p391 c391 = true := by
  decide +kernel

private def p392 : Fin 15 → Option (Fin 3) := Function.update p393 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked392 : checkCertificateUsing sixRows domain allow p392 c392 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked393 : checkCertificateUsing sixRows domain allow p393 c393 = true := by
  change (checkCertificateUsing sixRows domain allow p390 c390 && checkCertificateUsing sixRows domain allow p391 c391 && checkCertificateUsing sixRows domain allow p392 c392) = true
  simp only [checked390, checked391, checked392] <;> rfl

private def p394 : Fin 15 → Option (Fin 3) := Function.update p396 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked394 : checkCertificateUsing sixRows domain allow p394 c394 = true := by
  decide +kernel

private def p395 : Fin 15 → Option (Fin 3) := Function.update p396 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked395 : checkCertificateUsing sixRows domain allow p395 c395 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked396 : checkCertificateUsing sixRows domain allow p396 c396 = true := by
  change (checkCertificateUsing sixRows domain allow p393 c393 && checkCertificateUsing sixRows domain allow p394 c394 && checkCertificateUsing sixRows domain allow p395 c395) = true
  simp only [checked393, checked394, checked395] <;> rfl

private def p415 : Fin 15 → Option (Fin 3) := Function.update p416 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked415 : checkCertificateUsing sixRows domain allow p415 c415 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked416 : checkCertificateUsing sixRows domain allow p416 c416 = true := by
  change (checkCertificateUsing sixRows domain allow p317 c317 && checkCertificateUsing sixRows domain allow p396 c396 && checkCertificateUsing sixRows domain allow p415 c415) = true
  simp only [checked317, checked396, checked415] <;> rfl

private def p417 : Fin 15 → Option (Fin 3) := Function.update p419 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked417 : checkCertificateUsing sixRows domain allow p417 c417 = true := by
  decide +kernel

private def p418 : Fin 15 → Option (Fin 3) := Function.update p419 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked418 : checkCertificateUsing sixRows domain allow p418 c418 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked419 : checkCertificateUsing sixRows domain allow p419 c419 = true := by
  change (checkCertificateUsing sixRows domain allow p416 c416 && checkCertificateUsing sixRows domain allow p417 c417 && checkCertificateUsing sixRows domain allow p418 c418) = true
  simp only [checked416, checked417, checked418] <;> rfl

private def p486 : Fin 15 → Option (Fin 3) := Function.update p487 1 (some 2)
private def p420 : Fin 15 → Option (Fin 3) := Function.update p486 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked420 : checkCertificateUsing sixRows domain allow p420 c420 = true := by
  decide +kernel

private def p421 : Fin 15 → Option (Fin 3) := Function.update p486 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked421 : checkCertificateUsing sixRows domain allow p421 c421 = true := by
  decide +kernel

private def p485 : Fin 15 → Option (Fin 3) := Function.update p486 3 (some 2)
private def p422 : Fin 15 → Option (Fin 3) := Function.update p485 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked422 : checkCertificateUsing sixRows domain allow p422 c422 = true := by
  decide +kernel

private def p423 : Fin 15 → Option (Fin 3) := Function.update p485 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked423 : checkCertificateUsing sixRows domain allow p423 c423 = true := by
  decide +kernel

private def p484 : Fin 15 → Option (Fin 3) := Function.update p485 6 (some 2)
private def p439 : Fin 15 → Option (Fin 3) := Function.update p484 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked439 : checkCertificateUsing sixRows domain allow p439 c439 = true := by
  decide +kernel

private def p455 : Fin 15 → Option (Fin 3) := Function.update p484 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked455 : checkCertificateUsing sixRows domain allow p455 c455 = true := by
  decide +kernel

private def p483 : Fin 15 → Option (Fin 3) := Function.update p484 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked483 : checkCertificateUsing sixRows domain allow p483 c483 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked484 : checkCertificateUsing sixRows domain allow p484 c484 = true := by
  change (checkCertificateUsing sixRows domain allow p439 c439 && checkCertificateUsing sixRows domain allow p455 c455 && checkCertificateUsing sixRows domain allow p483 c483) = true
  simp only [checked439, checked455, checked483] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked485 : checkCertificateUsing sixRows domain allow p485 c485 = true := by
  change (checkCertificateUsing sixRows domain allow p422 c422 && checkCertificateUsing sixRows domain allow p423 c423 && checkCertificateUsing sixRows domain allow p484 c484) = true
  simp only [checked422, checked423, checked484] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked486 : checkCertificateUsing sixRows domain allow p486 c486 = true := by
  change (checkCertificateUsing sixRows domain allow p420 c420 && checkCertificateUsing sixRows domain allow p421 c421 && checkCertificateUsing sixRows domain allow p485 c485) = true
  simp only [checked420, checked421, checked485] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked487 : checkCertificateUsing sixRows domain allow p487 c487 = true := by
  change (checkCertificateUsing sixRows domain allow p298 c298 && checkCertificateUsing sixRows domain allow p419 c419 && checkCertificateUsing sixRows domain allow p486 c486) = true
  simp only [checked298, checked419, checked486] <;> rfl

private def p839 : Fin 15 → Option (Fin 3) := Function.update p840 0 (some 2)
private def p554 : Fin 15 → Option (Fin 3) := Function.update p839 1 (some 0)
private def p488 : Fin 15 → Option (Fin 3) := Function.update p554 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked488 : checkCertificateUsing sixRows domain allow p488 c488 = true := by
  decide +kernel

private def p552 : Fin 15 → Option (Fin 3) := Function.update p554 3 (some 1)
private def p489 : Fin 15 → Option (Fin 3) := Function.update p552 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked489 : checkCertificateUsing sixRows domain allow p489 c489 = true := by
  decide +kernel

private def p550 : Fin 15 → Option (Fin 3) := Function.update p552 6 (some 1)
private def p505 : Fin 15 → Option (Fin 3) := Function.update p550 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked505 : checkCertificateUsing sixRows domain allow p505 c505 = true := by
  decide +kernel

private def p521 : Fin 15 → Option (Fin 3) := Function.update p550 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked521 : checkCertificateUsing sixRows domain allow p521 c521 = true := by
  decide +kernel

private def p549 : Fin 15 → Option (Fin 3) := Function.update p550 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked549 : checkCertificateUsing sixRows domain allow p549 c549 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked550 : checkCertificateUsing sixRows domain allow p550 c550 = true := by
  change (checkCertificateUsing sixRows domain allow p505 c505 && checkCertificateUsing sixRows domain allow p521 c521 && checkCertificateUsing sixRows domain allow p549 c549) = true
  simp only [checked505, checked521, checked549] <;> rfl

private def p551 : Fin 15 → Option (Fin 3) := Function.update p552 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked551 : checkCertificateUsing sixRows domain allow p551 c551 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked552 : checkCertificateUsing sixRows domain allow p552 c552 = true := by
  change (checkCertificateUsing sixRows domain allow p489 c489 && checkCertificateUsing sixRows domain allow p550 c550 && checkCertificateUsing sixRows domain allow p551 c551) = true
  simp only [checked489, checked550, checked551] <;> rfl

private def p553 : Fin 15 → Option (Fin 3) := Function.update p554 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked553 : checkCertificateUsing sixRows domain allow p553 c553 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked554 : checkCertificateUsing sixRows domain allow p554 c554 = true := by
  change (checkCertificateUsing sixRows domain allow p488 c488 && checkCertificateUsing sixRows domain allow p552 c552 && checkCertificateUsing sixRows domain allow p553 c553) = true
  simp only [checked488, checked552, checked553] <;> rfl

private def p621 : Fin 15 → Option (Fin 3) := Function.update p839 1 (some 1)
private def p555 : Fin 15 → Option (Fin 3) := Function.update p621 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked555 : checkCertificateUsing sixRows domain allow p555 c555 = true := by
  decide +kernel

private def p619 : Fin 15 → Option (Fin 3) := Function.update p621 3 (some 1)
private def p556 : Fin 15 → Option (Fin 3) := Function.update p619 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked556 : checkCertificateUsing sixRows domain allow p556 c556 = true := by
  decide +kernel

private def p617 : Fin 15 → Option (Fin 3) := Function.update p619 6 (some 1)
private def p572 : Fin 15 → Option (Fin 3) := Function.update p617 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked572 : checkCertificateUsing sixRows domain allow p572 c572 = true := by
  decide +kernel

private def p588 : Fin 15 → Option (Fin 3) := Function.update p617 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked588 : checkCertificateUsing sixRows domain allow p588 c588 = true := by
  decide +kernel

private def p616 : Fin 15 → Option (Fin 3) := Function.update p617 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked616 : checkCertificateUsing sixRows domain allow p616 c616 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked617 : checkCertificateUsing sixRows domain allow p617 c617 = true := by
  change (checkCertificateUsing sixRows domain allow p572 c572 && checkCertificateUsing sixRows domain allow p588 c588 && checkCertificateUsing sixRows domain allow p616 c616) = true
  simp only [checked572, checked588, checked616] <;> rfl

private def p618 : Fin 15 → Option (Fin 3) := Function.update p619 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked618 : checkCertificateUsing sixRows domain allow p618 c618 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked619 : checkCertificateUsing sixRows domain allow p619 c619 = true := by
  change (checkCertificateUsing sixRows domain allow p556 c556 && checkCertificateUsing sixRows domain allow p617 c617 && checkCertificateUsing sixRows domain allow p618 c618) = true
  simp only [checked556, checked617, checked618] <;> rfl

private def p620 : Fin 15 → Option (Fin 3) := Function.update p621 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked620 : checkCertificateUsing sixRows domain allow p620 c620 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked621 : checkCertificateUsing sixRows domain allow p621 c621 = true := by
  change (checkCertificateUsing sixRows domain allow p555 c555 && checkCertificateUsing sixRows domain allow p619 c619 && checkCertificateUsing sixRows domain allow p620 c620) = true
  simp only [checked555, checked619, checked620] <;> rfl

private def p838 : Fin 15 → Option (Fin 3) := Function.update p839 1 (some 2)
private def p655 : Fin 15 → Option (Fin 3) := Function.update p838 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked655 : checkCertificateUsing sixRows domain allow p655 c655 = true := by
  decide +kernel

private def p689 : Fin 15 → Option (Fin 3) := Function.update p838 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked689 : checkCertificateUsing sixRows domain allow p689 c689 = true := by
  decide +kernel

private def p837 : Fin 15 → Option (Fin 3) := Function.update p838 2 (some 2)
private def p732 : Fin 15 → Option (Fin 3) := Function.update p837 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked732 : checkCertificateUsing sixRows domain allow p732 c732 = true := by
  decide +kernel

private def p781 : Fin 15 → Option (Fin 3) := Function.update p837 3 (some 1)
private def p733 : Fin 15 → Option (Fin 3) := Function.update p781 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked733 : checkCertificateUsing sixRows domain allow p733 c733 = true := by
  decide +kernel

private def p779 : Fin 15 → Option (Fin 3) := Function.update p781 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked779 : checkCertificateUsing sixRows domain allow p779 c779 = true := by
  decide +kernel

private def p780 : Fin 15 → Option (Fin 3) := Function.update p781 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked780 : checkCertificateUsing sixRows domain allow p780 c780 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked781 : checkCertificateUsing sixRows domain allow p781 c781 = true := by
  change (checkCertificateUsing sixRows domain allow p733 c733 && checkCertificateUsing sixRows domain allow p779 c779 && checkCertificateUsing sixRows domain allow p780 c780) = true
  simp only [checked733, checked779, checked780] <;> rfl

private def p836 : Fin 15 → Option (Fin 3) := Function.update p837 3 (some 2)
private def p782 : Fin 15 → Option (Fin 3) := Function.update p836 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked782 : checkCertificateUsing sixRows domain allow p782 c782 = true := by
  decide +kernel

private def p783 : Fin 15 → Option (Fin 3) := Function.update p836 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked783 : checkCertificateUsing sixRows domain allow p783 c783 = true := by
  decide +kernel

private def p835 : Fin 15 → Option (Fin 3) := Function.update p836 6 (some 2)
private def p796 : Fin 15 → Option (Fin 3) := Function.update p835 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked796 : checkCertificateUsing sixRows domain allow p796 c796 = true := by
  decide +kernel

private def p809 : Fin 15 → Option (Fin 3) := Function.update p835 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked809 : checkCertificateUsing sixRows domain allow p809 c809 = true := by
  decide +kernel

private def p834 : Fin 15 → Option (Fin 3) := Function.update p835 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked834 : checkCertificateUsing sixRows domain allow p834 c834 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked835 : checkCertificateUsing sixRows domain allow p835 c835 = true := by
  change (checkCertificateUsing sixRows domain allow p796 c796 && checkCertificateUsing sixRows domain allow p809 c809 && checkCertificateUsing sixRows domain allow p834 c834) = true
  simp only [checked796, checked809, checked834] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked836 : checkCertificateUsing sixRows domain allow p836 c836 = true := by
  change (checkCertificateUsing sixRows domain allow p782 c782 && checkCertificateUsing sixRows domain allow p783 c783 && checkCertificateUsing sixRows domain allow p835 c835) = true
  simp only [checked782, checked783, checked835] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked837 : checkCertificateUsing sixRows domain allow p837 c837 = true := by
  change (checkCertificateUsing sixRows domain allow p732 c732 && checkCertificateUsing sixRows domain allow p781 c781 && checkCertificateUsing sixRows domain allow p836 c836) = true
  simp only [checked732, checked781, checked836] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked838 : checkCertificateUsing sixRows domain allow p838 c838 = true := by
  change (checkCertificateUsing sixRows domain allow p655 c655 && checkCertificateUsing sixRows domain allow p689 c689 && checkCertificateUsing sixRows domain allow p837 c837) = true
  simp only [checked655, checked689, checked837] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked839 : checkCertificateUsing sixRows domain allow p839 c839 = true := by
  change (checkCertificateUsing sixRows domain allow p554 c554 && checkCertificateUsing sixRows domain allow p621 c621 && checkCertificateUsing sixRows domain allow p838 c838) = true
  simp only [checked554, checked621, checked838] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked840 : checkCertificateUsing sixRows domain allow p840 c840 = true := by
  change (checkCertificateUsing sixRows domain allow p243 c243 && checkCertificateUsing sixRows domain allow p487 c487 && checkCertificateUsing sixRows domain allow p839 c839) = true
  simp only [checked243, checked487, checked839] <;> rfl

theorem SixAnchor0_checked :
    checkCertificate sixRows {0,1,2,3,4,5,6,7,8,9} SixAnchor0Constraints
      (fun _ => none) SixAnchor0Certificate = true := by
  rw [SixAnchor0Constraints, checkCertificate_triples]
  exact checked840

end LinearQuartets
