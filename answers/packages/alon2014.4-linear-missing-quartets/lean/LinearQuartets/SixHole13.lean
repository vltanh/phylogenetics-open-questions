module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,2,3,4,5,6,7,8,9,10,11,12,14}
@[expose] def SixHole13Constraints : Finset (Finset (Fin 15)) := triples ({0,1,2,3,4,5,6,7,8,9,10,11,12,14} : Finset (Fin 15))
private def allow (S : Finset (Fin 15)) : Bool := decide (S ⊆ domain ∧ S.card = 3)

private def c0 : Certificate 15 105 := .leaf 52
private def c1 : Certificate 15 105 := .bad {6,9,14}
private def c2 : Certificate 15 105 := .bad {6,9,14}
private def c3 : Certificate 15 105 := .split 14 c0 c1 c2
private def c4 : Certificate 15 105 := .bad {6,9,14}
private def c5 : Certificate 15 105 := .leaf 67
private def c6 : Certificate 15 105 := .bad {6,9,14}
private def c7 : Certificate 15 105 := .split 14 c4 c5 c6
private def c8 : Certificate 15 105 := .bad {6,9,14}
private def c9 : Certificate 15 105 := .bad {6,9,14}
private def c10 : Certificate 15 105 := .leaf 28
private def c11 : Certificate 15 105 := .split 14 c8 c9 c10
private def c12 : Certificate 15 105 := .split 9 c3 c7 c11
private def c13 : Certificate 15 105 := .bad {1,8,12}
private def c14 : Certificate 15 105 := .bad {1,8,12}
private def c15 : Certificate 15 105 := .split 12 c12 c13 c14
private def c16 : Certificate 15 105 := .bad {0,7,11}
private def c17 : Certificate 15 105 := .bad {0,7,11}
private def c18 : Certificate 15 105 := .split 11 c15 c16 c17
private def c19 : Certificate 15 105 := .bad {6,7,8}
private def c20 : Certificate 15 105 := .bad {6,7,8}
private def c21 : Certificate 15 105 := .split 8 c18 c19 c20
private def c22 : Certificate 15 105 := .bad {6,7,8}
private def c23 : Certificate 15 105 := .bad {6,7,9}
private def c24 : Certificate 15 105 := .bad {6,7,9}
private def c25 : Certificate 15 105 := .bad {0,7,11}
private def c26 : Certificate 15 105 := .bad {1,8,12}
private def c27 : Certificate 15 105 := .bad {6,7,14}
private def c28 : Certificate 15 105 := .bad {6,7,14}
private def c29 : Certificate 15 105 := .leaf 78
private def c30 : Certificate 15 105 := .split 14 c27 c28 c29
private def c31 : Certificate 15 105 := .bad {1,8,12}
private def c32 : Certificate 15 105 := .split 12 c26 c30 c31
private def c33 : Certificate 15 105 := .bad {0,7,11}
private def c34 : Certificate 15 105 := .split 11 c25 c32 c33
private def c35 : Certificate 15 105 := .split 9 c23 c24 c34
private def c36 : Certificate 15 105 := .bad {6,7,8}
private def c37 : Certificate 15 105 := .split 8 c22 c35 c36
private def c38 : Certificate 15 105 := .bad {6,7,8}
private def c39 : Certificate 15 105 := .bad {6,7,8}
private def c40 : Certificate 15 105 := .bad {6,7,9}
private def c41 : Certificate 15 105 := .bad {6,7,9}
private def c42 : Certificate 15 105 := .bad {0,7,11}
private def c43 : Certificate 15 105 := .bad {0,7,11}
private def c44 : Certificate 15 105 := .bad {1,8,12}
private def c45 : Certificate 15 105 := .bad {1,8,12}
private def c46 : Certificate 15 105 := .bad {6,7,14}
private def c47 : Certificate 15 105 := .bad {6,7,14}
private def c48 : Certificate 15 105 := .leaf 15
private def c49 : Certificate 15 105 := .split 14 c46 c47 c48
private def c50 : Certificate 15 105 := .split 12 c44 c45 c49
private def c51 : Certificate 15 105 := .split 11 c42 c43 c50
private def c52 : Certificate 15 105 := .split 9 c40 c41 c51
private def c53 : Certificate 15 105 := .split 8 c38 c39 c52
private def c54 : Certificate 15 105 := .split 7 c21 c37 c53
private def c55 : Certificate 15 105 := .bad {0,6,10}
private def c56 : Certificate 15 105 := .bad {0,6,10}
private def c57 : Certificate 15 105 := .split 10 c54 c55 c56
private def c58 : Certificate 15 105 := .bad {0,6,10}
private def c59 : Certificate 15 105 := .bad {6,7,8}
private def c60 : Certificate 15 105 := .bad {6,7,8}
private def c61 : Certificate 15 105 := .bad {6,7,9}
private def c62 : Certificate 15 105 := .bad {1,8,12}
private def c63 : Certificate 15 105 := .bad {1,8,12}
private def c64 : Certificate 15 105 := .bad {6,7,14}
private def c65 : Certificate 15 105 := .leaf 63
private def c66 : Certificate 15 105 := .bad {6,7,14}
private def c67 : Certificate 15 105 := .split 14 c64 c65 c66
private def c68 : Certificate 15 105 := .split 12 c62 c63 c67
private def c69 : Certificate 15 105 := .bad {0,7,11}
private def c70 : Certificate 15 105 := .bad {0,7,11}
private def c71 : Certificate 15 105 := .split 11 c68 c69 c70
private def c72 : Certificate 15 105 := .bad {6,7,9}
private def c73 : Certificate 15 105 := .split 9 c61 c71 c72
private def c74 : Certificate 15 105 := .split 8 c59 c60 c73
private def c75 : Certificate 15 105 := .bad {0,7,11}
private def c76 : Certificate 15 105 := .leaf 55
private def c77 : Certificate 15 105 := .bad {6,8,14}
private def c78 : Certificate 15 105 := .bad {6,8,14}
private def c79 : Certificate 15 105 := .split 14 c76 c77 c78
private def c80 : Certificate 15 105 := .bad {1,8,12}
private def c81 : Certificate 15 105 := .bad {1,8,12}
private def c82 : Certificate 15 105 := .split 12 c79 c80 c81
private def c83 : Certificate 15 105 := .bad {1,8,12}
private def c84 : Certificate 15 105 := .bad {6,8,14}
private def c85 : Certificate 15 105 := .bad {6,8,14}
private def c86 : Certificate 15 105 := .leaf 82
private def c87 : Certificate 15 105 := .split 14 c84 c85 c86
private def c88 : Certificate 15 105 := .bad {1,8,12}
private def c89 : Certificate 15 105 := .split 12 c83 c87 c88
private def c90 : Certificate 15 105 := .bad {1,8,12}
private def c91 : Certificate 15 105 := .bad {1,8,12}
private def c92 : Certificate 15 105 := .bad {6,8,14}
private def c93 : Certificate 15 105 := .leaf 31
private def c94 : Certificate 15 105 := .bad {6,8,14}
private def c95 : Certificate 15 105 := .split 14 c92 c93 c94
private def c96 : Certificate 15 105 := .split 12 c90 c91 c95
private def c97 : Certificate 15 105 := .split 8 c82 c89 c96
private def c98 : Certificate 15 105 := .bad {0,7,11}
private def c99 : Certificate 15 105 := .split 11 c75 c97 c98
private def c100 : Certificate 15 105 := .bad {6,7,9}
private def c101 : Certificate 15 105 := .bad {6,7,9}
private def c102 : Certificate 15 105 := .split 9 c99 c100 c101
private def c103 : Certificate 15 105 := .bad {6,7,8}
private def c104 : Certificate 15 105 := .bad {6,7,8}
private def c105 : Certificate 15 105 := .bad {6,7,9}
private def c106 : Certificate 15 105 := .bad {6,7,9}
private def c107 : Certificate 15 105 := .bad {0,7,11}
private def c108 : Certificate 15 105 := .bad {0,7,11}
private def c109 : Certificate 15 105 := .bad {1,8,12}
private def c110 : Certificate 15 105 := .bad {1,8,12}
private def c111 : Certificate 15 105 := .bad {6,7,14}
private def c112 : Certificate 15 105 := .leaf 17
private def c113 : Certificate 15 105 := .bad {6,7,14}
private def c114 : Certificate 15 105 := .split 14 c111 c112 c113
private def c115 : Certificate 15 105 := .split 12 c109 c110 c114
private def c116 : Certificate 15 105 := .split 11 c107 c108 c115
private def c117 : Certificate 15 105 := .split 9 c105 c106 c116
private def c118 : Certificate 15 105 := .split 8 c103 c104 c117
private def c119 : Certificate 15 105 := .split 7 c74 c102 c118
private def c120 : Certificate 15 105 := .bad {0,6,10}
private def c121 : Certificate 15 105 := .split 10 c58 c119 c120
private def c122 : Certificate 15 105 := .bad {0,6,10}
private def c123 : Certificate 15 105 := .bad {0,6,10}
private def c124 : Certificate 15 105 := .bad {6,7,8}
private def c125 : Certificate 15 105 := .bad {6,7,9}
private def c126 : Certificate 15 105 := .bad {1,8,12}
private def c127 : Certificate 15 105 := .bad {6,7,14}
private def c128 : Certificate 15 105 := .leaf 70
private def c129 : Certificate 15 105 := .bad {6,7,14}
private def c130 : Certificate 15 105 := .split 14 c127 c128 c129
private def c131 : Certificate 15 105 := .bad {1,8,12}
private def c132 : Certificate 15 105 := .split 12 c126 c130 c131
private def c133 : Certificate 15 105 := .bad {0,7,11}
private def c134 : Certificate 15 105 := .bad {0,7,11}
private def c135 : Certificate 15 105 := .split 11 c132 c133 c134
private def c136 : Certificate 15 105 := .bad {6,7,9}
private def c137 : Certificate 15 105 := .split 9 c125 c135 c136
private def c138 : Certificate 15 105 := .bad {6,7,8}
private def c139 : Certificate 15 105 := .split 8 c124 c137 c138
private def c140 : Certificate 15 105 := .bad {6,7,8}
private def c141 : Certificate 15 105 := .bad {6,7,9}
private def c142 : Certificate 15 105 := .bad {0,7,11}
private def c143 : Certificate 15 105 := .bad {1,8,12}
private def c144 : Certificate 15 105 := .bad {6,7,14}
private def c145 : Certificate 15 105 := .bad {6,7,14}
private def c146 : Certificate 15 105 := .leaf 85
private def c147 : Certificate 15 105 := .split 14 c144 c145 c146
private def c148 : Certificate 15 105 := .bad {1,8,12}
private def c149 : Certificate 15 105 := .split 12 c143 c147 c148
private def c150 : Certificate 15 105 := .bad {0,7,11}
private def c151 : Certificate 15 105 := .split 11 c142 c149 c150
private def c152 : Certificate 15 105 := .bad {6,7,9}
private def c153 : Certificate 15 105 := .split 9 c141 c151 c152
private def c154 : Certificate 15 105 := .bad {6,7,8}
private def c155 : Certificate 15 105 := .split 8 c140 c153 c154
private def c156 : Certificate 15 105 := .bad {0,7,11}
private def c157 : Certificate 15 105 := .bad {0,7,11}
private def c158 : Certificate 15 105 := .leaf 48
private def c159 : Certificate 15 105 := .bad {1,8,12}
private def c160 : Certificate 15 105 := .bad {1,8,12}
private def c161 : Certificate 15 105 := .split 12 c158 c159 c160
private def c162 : Certificate 15 105 := .bad {6,8,9}
private def c163 : Certificate 15 105 := .bad {6,8,9}
private def c164 : Certificate 15 105 := .split 9 c161 c162 c163
private def c165 : Certificate 15 105 := .bad {6,8,9}
private def c166 : Certificate 15 105 := .bad {1,8,12}
private def c167 : Certificate 15 105 := .leaf 34
private def c168 : Certificate 15 105 := .bad {1,8,12}
private def c169 : Certificate 15 105 := .split 12 c166 c167 c168
private def c170 : Certificate 15 105 := .bad {6,8,9}
private def c171 : Certificate 15 105 := .split 9 c165 c169 c170
private def c172 : Certificate 15 105 := .bad {6,8,9}
private def c173 : Certificate 15 105 := .bad {6,8,9}
private def c174 : Certificate 15 105 := .bad {1,8,12}
private def c175 : Certificate 15 105 := .bad {1,8,12}
private def c176 : Certificate 15 105 := .leaf 16
private def c177 : Certificate 15 105 := .split 12 c174 c175 c176
private def c178 : Certificate 15 105 := .split 9 c172 c173 c177
private def c179 : Certificate 15 105 := .split 8 c164 c171 c178
private def c180 : Certificate 15 105 := .bad {6,7,14}
private def c181 : Certificate 15 105 := .bad {6,7,14}
private def c182 : Certificate 15 105 := .split 14 c179 c180 c181
private def c183 : Certificate 15 105 := .split 11 c156 c157 c182
private def c184 : Certificate 15 105 := .split 7 c139 c155 c183
private def c185 : Certificate 15 105 := .split 10 c122 c123 c184
private def c186 : Certificate 15 105 := .split 6 c57 c121 c185
private def c187 : Certificate 15 105 := .bad {1,2,5}
private def c188 : Certificate 15 105 := .bad {1,2,5}
private def c189 : Certificate 15 105 := .split 5 c186 c187 c188
private def c190 : Certificate 15 105 := .bad {0,2,4}
private def c191 : Certificate 15 105 := .bad {0,2,4}
private def c192 : Certificate 15 105 := .split 4 c189 c190 c191
private def c193 : Certificate 15 105 := .bad {0,2,4}
private def c194 : Certificate 15 105 := .bad {1,2,5}
private def c195 : Certificate 15 105 := .bad {0,2,7}
private def c196 : Certificate 15 105 := .bad {0,2,7}
private def c197 : Certificate 15 105 := .bad {1,2,8}
private def c198 : Certificate 15 105 := .bad {1,2,8}
private def c199 : Certificate 15 105 := .bad {3,4,9}
private def c200 : Certificate 15 105 := .bad {3,4,9}
private def c201 : Certificate 15 105 := .bad {0,2,11}
private def c202 : Certificate 15 105 := .bad {0,2,11}
private def c203 : Certificate 15 105 := .bad {1,2,12}
private def c204 : Certificate 15 105 := .bad {1,2,12}
private def c205 : Certificate 15 105 := .bad {6,7,14}
private def c206 : Certificate 15 105 := .bad {6,7,14}
private def c207 : Certificate 15 105 := .leaf 90
private def c208 : Certificate 15 105 := .split 14 c205 c206 c207
private def c209 : Certificate 15 105 := .bad {0,6,10}
private def c210 : Certificate 15 105 := .bad {0,6,10}
private def c211 : Certificate 15 105 := .split 10 c208 c209 c210
private def c212 : Certificate 15 105 := .bad {0,6,10}
private def c213 : Certificate 15 105 := .bad {6,7,14}
private def c214 : Certificate 15 105 := .leaf 92
private def c215 : Certificate 15 105 := .bad {6,7,14}
private def c216 : Certificate 15 105 := .split 14 c213 c214 c215
private def c217 : Certificate 15 105 := .bad {0,6,10}
private def c218 : Certificate 15 105 := .split 10 c212 c216 c217
private def c219 : Certificate 15 105 := .bad {0,6,10}
private def c220 : Certificate 15 105 := .bad {0,6,10}
private def c221 : Certificate 15 105 := .leaf 91
private def c222 : Certificate 15 105 := .bad {6,7,14}
private def c223 : Certificate 15 105 := .bad {6,7,14}
private def c224 : Certificate 15 105 := .split 14 c221 c222 c223
private def c225 : Certificate 15 105 := .split 10 c219 c220 c224
private def c226 : Certificate 15 105 := .split 6 c211 c218 c225
private def c227 : Certificate 15 105 := .split 12 c203 c204 c226
private def c228 : Certificate 15 105 := .split 11 c201 c202 c227
private def c229 : Certificate 15 105 := .split 9 c199 c200 c228
private def c230 : Certificate 15 105 := .split 8 c197 c198 c229
private def c231 : Certificate 15 105 := .split 7 c195 c196 c230
private def c232 : Certificate 15 105 := .bad {1,2,5}
private def c233 : Certificate 15 105 := .split 5 c194 c231 c232
private def c234 : Certificate 15 105 := .bad {0,2,4}
private def c235 : Certificate 15 105 := .split 4 c193 c233 c234
private def c236 : Certificate 15 105 := .bad {0,2,4}
private def c237 : Certificate 15 105 := .bad {0,2,4}
private def c238 : Certificate 15 105 := .bad {1,2,5}
private def c239 : Certificate 15 105 := .bad {1,2,5}
private def c240 : Certificate 15 105 := .bad {0,2,7}
private def c241 : Certificate 15 105 := .bad {0,2,7}
private def c242 : Certificate 15 105 := .bad {1,2,8}
private def c243 : Certificate 15 105 := .bad {1,2,8}
private def c244 : Certificate 15 105 := .bad {3,4,9}
private def c245 : Certificate 15 105 := .bad {3,4,9}
private def c246 : Certificate 15 105 := .bad {0,2,11}
private def c247 : Certificate 15 105 := .bad {0,2,11}
private def c248 : Certificate 15 105 := .bad {1,2,12}
private def c249 : Certificate 15 105 := .bad {1,2,12}
private def c250 : Certificate 15 105 := .bad {6,7,14}
private def c251 : Certificate 15 105 := .bad {6,7,14}
private def c252 : Certificate 15 105 := .leaf 0
private def c253 : Certificate 15 105 := .split 14 c250 c251 c252
private def c254 : Certificate 15 105 := .bad {0,6,10}
private def c255 : Certificate 15 105 := .bad {0,6,10}
private def c256 : Certificate 15 105 := .split 10 c253 c254 c255
private def c257 : Certificate 15 105 := .bad {0,6,10}
private def c258 : Certificate 15 105 := .bad {6,7,14}
private def c259 : Certificate 15 105 := .leaf 2
private def c260 : Certificate 15 105 := .bad {6,7,14}
private def c261 : Certificate 15 105 := .split 14 c258 c259 c260
private def c262 : Certificate 15 105 := .bad {0,6,10}
private def c263 : Certificate 15 105 := .split 10 c257 c261 c262
private def c264 : Certificate 15 105 := .bad {0,6,10}
private def c265 : Certificate 15 105 := .bad {0,6,10}
private def c266 : Certificate 15 105 := .leaf 1
private def c267 : Certificate 15 105 := .bad {6,7,14}
private def c268 : Certificate 15 105 := .bad {6,7,14}
private def c269 : Certificate 15 105 := .split 14 c266 c267 c268
private def c270 : Certificate 15 105 := .split 10 c264 c265 c269
private def c271 : Certificate 15 105 := .split 6 c256 c263 c270
private def c272 : Certificate 15 105 := .split 12 c248 c249 c271
private def c273 : Certificate 15 105 := .split 11 c246 c247 c272
private def c274 : Certificate 15 105 := .split 9 c244 c245 c273
private def c275 : Certificate 15 105 := .split 8 c242 c243 c274
private def c276 : Certificate 15 105 := .split 7 c240 c241 c275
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
private def c293 : Certificate 15 105 := .bad {6,7,14}
private def c294 : Certificate 15 105 := .leaf 69
private def c295 : Certificate 15 105 := .bad {6,7,14}
private def c296 : Certificate 15 105 := .split 14 c293 c294 c295
private def c297 : Certificate 15 105 := .bad {0,7,11}
private def c298 : Certificate 15 105 := .bad {0,7,11}
private def c299 : Certificate 15 105 := .split 11 c296 c297 c298
private def c300 : Certificate 15 105 := .bad {0,7,11}
private def c301 : Certificate 15 105 := .bad {6,7,14}
private def c302 : Certificate 15 105 := .bad {6,7,14}
private def c303 : Certificate 15 105 := .leaf 84
private def c304 : Certificate 15 105 := .split 14 c301 c302 c303
private def c305 : Certificate 15 105 := .bad {0,7,11}
private def c306 : Certificate 15 105 := .split 11 c300 c304 c305
private def c307 : Certificate 15 105 := .bad {0,7,11}
private def c308 : Certificate 15 105 := .bad {0,7,11}
private def c309 : Certificate 15 105 := .leaf 33
private def c310 : Certificate 15 105 := .bad {6,7,14}
private def c311 : Certificate 15 105 := .bad {6,7,14}
private def c312 : Certificate 15 105 := .split 14 c309 c310 c311
private def c313 : Certificate 15 105 := .split 11 c307 c308 c312
private def c314 : Certificate 15 105 := .split 7 c299 c306 c313
private def c315 : Certificate 15 105 := .bad {1,2,12}
private def c316 : Certificate 15 105 := .split 12 c292 c314 c315
private def c317 : Certificate 15 105 := .bad {3,4,9}
private def c318 : Certificate 15 105 := .split 9 c291 c316 c317
private def c319 : Certificate 15 105 := .bad {1,2,8}
private def c320 : Certificate 15 105 := .split 8 c290 c318 c319
private def c321 : Certificate 15 105 := .split 5 c288 c289 c320
private def c322 : Certificate 15 105 := .bad {0,2,4}
private def c323 : Certificate 15 105 := .bad {0,2,4}
private def c324 : Certificate 15 105 := .split 4 c321 c322 c323
private def c325 : Certificate 15 105 := .bad {0,2,4}
private def c326 : Certificate 15 105 := .bad {0,2,7}
private def c327 : Certificate 15 105 := .bad {0,2,7}
private def c328 : Certificate 15 105 := .bad {0,2,11}
private def c329 : Certificate 15 105 := .bad {0,2,11}
private def c330 : Certificate 15 105 := .leaf 57
private def c331 : Certificate 15 105 := .bad {1,5,12}
private def c332 : Certificate 15 105 := .bad {1,5,12}
private def c333 : Certificate 15 105 := .split 12 c330 c331 c332
private def c334 : Certificate 15 105 := .bad {1,5,12}
private def c335 : Certificate 15 105 := .bad {1,5,12}
private def c336 : Certificate 15 105 := .leaf 96
private def c337 : Certificate 15 105 := .split 12 c334 c335 c336
private def c338 : Certificate 15 105 := .bad {1,5,12}
private def c339 : Certificate 15 105 := .leaf 36
private def c340 : Certificate 15 105 := .bad {1,5,12}
private def c341 : Certificate 15 105 := .split 12 c338 c339 c340
private def c342 : Certificate 15 105 := .split 5 c333 c337 c341
private def c343 : Certificate 15 105 := .bad {6,7,14}
private def c344 : Certificate 15 105 := .bad {6,7,14}
private def c345 : Certificate 15 105 := .split 14 c342 c343 c344
private def c346 : Certificate 15 105 := .split 11 c328 c329 c345
private def c347 : Certificate 15 105 := .bad {3,4,9}
private def c348 : Certificate 15 105 := .bad {3,4,9}
private def c349 : Certificate 15 105 := .split 9 c346 c347 c348
private def c350 : Certificate 15 105 := .bad {1,2,8}
private def c351 : Certificate 15 105 := .bad {1,2,8}
private def c352 : Certificate 15 105 := .split 8 c349 c350 c351
private def c353 : Certificate 15 105 := .split 7 c326 c327 c352
private def c354 : Certificate 15 105 := .bad {0,2,4}
private def c355 : Certificate 15 105 := .split 4 c325 c353 c354
private def c356 : Certificate 15 105 := .bad {0,2,4}
private def c357 : Certificate 15 105 := .bad {0,2,4}
private def c358 : Certificate 15 105 := .bad {1,2,5}
private def c359 : Certificate 15 105 := .bad {1,2,5}
private def c360 : Certificate 15 105 := .bad {0,2,7}
private def c361 : Certificate 15 105 := .bad {0,2,7}
private def c362 : Certificate 15 105 := .bad {1,2,8}
private def c363 : Certificate 15 105 := .bad {1,2,8}
private def c364 : Certificate 15 105 := .bad {3,4,9}
private def c365 : Certificate 15 105 := .bad {3,4,9}
private def c366 : Certificate 15 105 := .bad {0,2,11}
private def c367 : Certificate 15 105 := .bad {0,2,11}
private def c368 : Certificate 15 105 := .bad {1,2,12}
private def c369 : Certificate 15 105 := .leaf 5
private def c370 : Certificate 15 105 := .bad {6,7,14}
private def c371 : Certificate 15 105 := .bad {6,7,14}
private def c372 : Certificate 15 105 := .split 14 c369 c370 c371
private def c373 : Certificate 15 105 := .bad {1,2,12}
private def c374 : Certificate 15 105 := .split 12 c368 c372 c373
private def c375 : Certificate 15 105 := .split 11 c366 c367 c374
private def c376 : Certificate 15 105 := .split 9 c364 c365 c375
private def c377 : Certificate 15 105 := .split 8 c362 c363 c376
private def c378 : Certificate 15 105 := .split 7 c360 c361 c377
private def c379 : Certificate 15 105 := .split 5 c358 c359 c378
private def c380 : Certificate 15 105 := .split 4 c356 c357 c379
private def c381 : Certificate 15 105 := .split 2 c324 c355 c380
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
private def c396 : Certificate 15 105 := .bad {6,7,14}
private def c397 : Certificate 15 105 := .leaf 71
private def c398 : Certificate 15 105 := .bad {6,7,14}
private def c399 : Certificate 15 105 := .split 14 c396 c397 c398
private def c400 : Certificate 15 105 := .bad {0,7,11}
private def c401 : Certificate 15 105 := .bad {0,7,11}
private def c402 : Certificate 15 105 := .split 11 c399 c400 c401
private def c403 : Certificate 15 105 := .bad {0,7,11}
private def c404 : Certificate 15 105 := .bad {6,7,14}
private def c405 : Certificate 15 105 := .bad {6,7,14}
private def c406 : Certificate 15 105 := .leaf 86
private def c407 : Certificate 15 105 := .split 14 c404 c405 c406
private def c408 : Certificate 15 105 := .bad {0,7,11}
private def c409 : Certificate 15 105 := .split 11 c403 c407 c408
private def c410 : Certificate 15 105 := .bad {0,7,11}
private def c411 : Certificate 15 105 := .bad {0,7,11}
private def c412 : Certificate 15 105 := .leaf 35
private def c413 : Certificate 15 105 := .bad {6,7,14}
private def c414 : Certificate 15 105 := .bad {6,7,14}
private def c415 : Certificate 15 105 := .split 14 c412 c413 c414
private def c416 : Certificate 15 105 := .split 11 c410 c411 c415
private def c417 : Certificate 15 105 := .split 7 c402 c409 c416
private def c418 : Certificate 15 105 := .bad {1,2,12}
private def c419 : Certificate 15 105 := .split 12 c395 c417 c418
private def c420 : Certificate 15 105 := .bad {3,4,9}
private def c421 : Certificate 15 105 := .split 9 c394 c419 c420
private def c422 : Certificate 15 105 := .bad {1,2,8}
private def c423 : Certificate 15 105 := .split 8 c393 c421 c422
private def c424 : Certificate 15 105 := .bad {1,2,5}
private def c425 : Certificate 15 105 := .split 5 c392 c423 c424
private def c426 : Certificate 15 105 := .bad {0,2,4}
private def c427 : Certificate 15 105 := .bad {0,2,4}
private def c428 : Certificate 15 105 := .split 4 c425 c426 c427
private def c429 : Certificate 15 105 := .bad {0,2,4}
private def c430 : Certificate 15 105 := .bad {1,2,5}
private def c431 : Certificate 15 105 := .bad {0,2,7}
private def c432 : Certificate 15 105 := .bad {0,2,7}
private def c433 : Certificate 15 105 := .bad {1,2,8}
private def c434 : Certificate 15 105 := .bad {3,4,9}
private def c435 : Certificate 15 105 := .bad {0,2,11}
private def c436 : Certificate 15 105 := .bad {0,2,11}
private def c437 : Certificate 15 105 := .bad {1,2,12}
private def c438 : Certificate 15 105 := .bad {1,2,12}
private def c439 : Certificate 15 105 := .leaf 95
private def c440 : Certificate 15 105 := .bad {6,7,14}
private def c441 : Certificate 15 105 := .bad {6,7,14}
private def c442 : Certificate 15 105 := .split 14 c439 c440 c441
private def c443 : Certificate 15 105 := .split 12 c437 c438 c442
private def c444 : Certificate 15 105 := .split 11 c435 c436 c443
private def c445 : Certificate 15 105 := .bad {3,4,9}
private def c446 : Certificate 15 105 := .split 9 c434 c444 c445
private def c447 : Certificate 15 105 := .bad {1,2,8}
private def c448 : Certificate 15 105 := .split 8 c433 c446 c447
private def c449 : Certificate 15 105 := .split 7 c431 c432 c448
private def c450 : Certificate 15 105 := .bad {1,2,5}
private def c451 : Certificate 15 105 := .split 5 c430 c449 c450
private def c452 : Certificate 15 105 := .bad {0,2,4}
private def c453 : Certificate 15 105 := .split 4 c429 c451 c452
private def c454 : Certificate 15 105 := .bad {0,2,4}
private def c455 : Certificate 15 105 := .bad {0,2,4}
private def c456 : Certificate 15 105 := .bad {0,2,7}
private def c457 : Certificate 15 105 := .bad {0,2,7}
private def c458 : Certificate 15 105 := .bad {0,2,11}
private def c459 : Certificate 15 105 := .bad {0,2,11}
private def c460 : Certificate 15 105 := .leaf 45
private def c461 : Certificate 15 105 := .bad {3,5,9}
private def c462 : Certificate 15 105 := .bad {3,5,9}
private def c463 : Certificate 15 105 := .split 9 c460 c461 c462
private def c464 : Certificate 15 105 := .bad {1,5,8}
private def c465 : Certificate 15 105 := .bad {1,5,8}
private def c466 : Certificate 15 105 := .split 8 c463 c464 c465
private def c467 : Certificate 15 105 := .bad {1,5,8}
private def c468 : Certificate 15 105 := .bad {3,5,9}
private def c469 : Certificate 15 105 := .leaf 24
private def c470 : Certificate 15 105 := .bad {3,5,9}
private def c471 : Certificate 15 105 := .split 9 c468 c469 c470
private def c472 : Certificate 15 105 := .bad {1,5,8}
private def c473 : Certificate 15 105 := .split 8 c467 c471 c472
private def c474 : Certificate 15 105 := .bad {1,5,8}
private def c475 : Certificate 15 105 := .bad {1,5,8}
private def c476 : Certificate 15 105 := .bad {3,5,9}
private def c477 : Certificate 15 105 := .bad {3,5,9}
private def c478 : Certificate 15 105 := .leaf 6
private def c479 : Certificate 15 105 := .split 9 c476 c477 c478
private def c480 : Certificate 15 105 := .split 8 c474 c475 c479
private def c481 : Certificate 15 105 := .split 5 c466 c473 c480
private def c482 : Certificate 15 105 := .bad {6,7,14}
private def c483 : Certificate 15 105 := .bad {6,7,14}
private def c484 : Certificate 15 105 := .split 14 c481 c482 c483
private def c485 : Certificate 15 105 := .bad {1,2,12}
private def c486 : Certificate 15 105 := .bad {1,2,12}
private def c487 : Certificate 15 105 := .split 12 c484 c485 c486
private def c488 : Certificate 15 105 := .split 11 c458 c459 c487
private def c489 : Certificate 15 105 := .split 7 c456 c457 c488
private def c490 : Certificate 15 105 := .split 4 c454 c455 c489
private def c491 : Certificate 15 105 := .split 2 c428 c453 c490
private def c492 : Certificate 15 105 := .split 10 c390 c391 c491
private def c493 : Certificate 15 105 := .split 6 c388 c389 c492
private def c494 : Certificate 15 105 := .split 3 c386 c387 c493
private def c495 : Certificate 15 105 := .split 1 c282 c385 c494
private def c496 : Certificate 15 105 := .bad {0,1,3}
private def c497 : Certificate 15 105 := .bad {0,1,3}
private def c498 : Certificate 15 105 := .bad {0,1,6}
private def c499 : Certificate 15 105 := .bad {0,1,10}
private def c500 : Certificate 15 105 := .bad {0,2,4}
private def c501 : Certificate 15 105 := .bad {0,2,4}
private def c502 : Certificate 15 105 := .bad {0,2,7}
private def c503 : Certificate 15 105 := .bad {0,2,11}
private def c504 : Certificate 15 105 := .leaf 54
private def c505 : Certificate 15 105 := .bad {6,8,14}
private def c506 : Certificate 15 105 := .bad {6,8,14}
private def c507 : Certificate 15 105 := .split 14 c504 c505 c506
private def c508 : Certificate 15 105 := .bad {1,8,12}
private def c509 : Certificate 15 105 := .bad {1,8,12}
private def c510 : Certificate 15 105 := .split 12 c507 c508 c509
private def c511 : Certificate 15 105 := .bad {1,8,12}
private def c512 : Certificate 15 105 := .bad {6,8,14}
private def c513 : Certificate 15 105 := .bad {6,8,14}
private def c514 : Certificate 15 105 := .leaf 81
private def c515 : Certificate 15 105 := .split 14 c512 c513 c514
private def c516 : Certificate 15 105 := .bad {1,8,12}
private def c517 : Certificate 15 105 := .split 12 c511 c515 c516
private def c518 : Certificate 15 105 := .bad {1,8,12}
private def c519 : Certificate 15 105 := .bad {1,8,12}
private def c520 : Certificate 15 105 := .bad {6,8,14}
private def c521 : Certificate 15 105 := .leaf 30
private def c522 : Certificate 15 105 := .bad {6,8,14}
private def c523 : Certificate 15 105 := .split 14 c520 c521 c522
private def c524 : Certificate 15 105 := .split 12 c518 c519 c523
private def c525 : Certificate 15 105 := .split 8 c510 c517 c524
private def c526 : Certificate 15 105 := .bad {0,2,11}
private def c527 : Certificate 15 105 := .split 11 c503 c525 c526
private def c528 : Certificate 15 105 := .bad {3,5,9}
private def c529 : Certificate 15 105 := .bad {3,5,9}
private def c530 : Certificate 15 105 := .split 9 c527 c528 c529
private def c531 : Certificate 15 105 := .bad {0,2,7}
private def c532 : Certificate 15 105 := .split 7 c502 c530 c531
private def c533 : Certificate 15 105 := .bad {1,2,5}
private def c534 : Certificate 15 105 := .bad {1,2,5}
private def c535 : Certificate 15 105 := .split 5 c532 c533 c534
private def c536 : Certificate 15 105 := .split 4 c500 c501 c535
private def c537 : Certificate 15 105 := .bad {1,2,5}
private def c538 : Certificate 15 105 := .bad {1,2,8}
private def c539 : Certificate 15 105 := .bad {1,2,8}
private def c540 : Certificate 15 105 := .bad {3,5,9}
private def c541 : Certificate 15 105 := .bad {1,2,12}
private def c542 : Certificate 15 105 := .bad {1,2,12}
private def c543 : Certificate 15 105 := .bad {6,7,14}
private def c544 : Certificate 15 105 := .leaf 72
private def c545 : Certificate 15 105 := .bad {0,4,11}
private def c546 : Certificate 15 105 := .bad {0,4,11}
private def c547 : Certificate 15 105 := .split 11 c544 c545 c546
private def c548 : Certificate 15 105 := .bad {0,4,11}
private def c549 : Certificate 15 105 := .bad {0,4,11}
private def c550 : Certificate 15 105 := .leaf 99
private def c551 : Certificate 15 105 := .split 11 c548 c549 c550
private def c552 : Certificate 15 105 := .bad {0,4,11}
private def c553 : Certificate 15 105 := .leaf 39
private def c554 : Certificate 15 105 := .bad {0,4,11}
private def c555 : Certificate 15 105 := .split 11 c552 c553 c554
private def c556 : Certificate 15 105 := .split 4 c547 c551 c555
private def c557 : Certificate 15 105 := .bad {6,7,14}
private def c558 : Certificate 15 105 := .split 14 c543 c556 c557
private def c559 : Certificate 15 105 := .split 12 c541 c542 c558
private def c560 : Certificate 15 105 := .bad {3,5,9}
private def c561 : Certificate 15 105 := .split 9 c540 c559 c560
private def c562 : Certificate 15 105 := .split 8 c538 c539 c561
private def c563 : Certificate 15 105 := .bad {0,2,7}
private def c564 : Certificate 15 105 := .bad {0,2,7}
private def c565 : Certificate 15 105 := .split 7 c562 c563 c564
private def c566 : Certificate 15 105 := .bad {1,2,5}
private def c567 : Certificate 15 105 := .split 5 c537 c565 c566
private def c568 : Certificate 15 105 := .bad {0,2,4}
private def c569 : Certificate 15 105 := .bad {0,2,4}
private def c570 : Certificate 15 105 := .bad {1,2,5}
private def c571 : Certificate 15 105 := .bad {1,2,5}
private def c572 : Certificate 15 105 := .bad {0,2,7}
private def c573 : Certificate 15 105 := .bad {0,2,7}
private def c574 : Certificate 15 105 := .bad {1,2,8}
private def c575 : Certificate 15 105 := .bad {1,2,8}
private def c576 : Certificate 15 105 := .bad {3,5,9}
private def c577 : Certificate 15 105 := .bad {3,5,9}
private def c578 : Certificate 15 105 := .bad {0,2,11}
private def c579 : Certificate 15 105 := .bad {1,2,12}
private def c580 : Certificate 15 105 := .bad {1,2,12}
private def c581 : Certificate 15 105 := .bad {6,7,14}
private def c582 : Certificate 15 105 := .leaf 4
private def c583 : Certificate 15 105 := .bad {6,7,14}
private def c584 : Certificate 15 105 := .split 14 c581 c582 c583
private def c585 : Certificate 15 105 := .split 12 c579 c580 c584
private def c586 : Certificate 15 105 := .bad {0,2,11}
private def c587 : Certificate 15 105 := .split 11 c578 c585 c586
private def c588 : Certificate 15 105 := .split 9 c576 c577 c587
private def c589 : Certificate 15 105 := .split 8 c574 c575 c588
private def c590 : Certificate 15 105 := .split 7 c572 c573 c589
private def c591 : Certificate 15 105 := .split 5 c570 c571 c590
private def c592 : Certificate 15 105 := .split 4 c568 c569 c591
private def c593 : Certificate 15 105 := .split 2 c536 c567 c592
private def c594 : Certificate 15 105 := .bad {0,1,10}
private def c595 : Certificate 15 105 := .split 10 c499 c593 c594
private def c596 : Certificate 15 105 := .bad {0,1,6}
private def c597 : Certificate 15 105 := .split 6 c498 c595 c596
private def c598 : Certificate 15 105 := .split 3 c496 c497 c597
private def c599 : Certificate 15 105 := .bad {0,2,4}
private def c600 : Certificate 15 105 := .bad {0,2,4}
private def c601 : Certificate 15 105 := .bad {1,2,5}
private def c602 : Certificate 15 105 := .bad {1,2,5}
private def c603 : Certificate 15 105 := .bad {0,2,7}
private def c604 : Certificate 15 105 := .bad {1,2,8}
private def c605 : Certificate 15 105 := .bad {4,5,9}
private def c606 : Certificate 15 105 := .bad {4,5,9}
private def c607 : Certificate 15 105 := .bad {0,2,11}
private def c608 : Certificate 15 105 := .bad {1,2,12}
private def c609 : Certificate 15 105 := .bad {6,7,14}
private def c610 : Certificate 15 105 := .bad {6,7,14}
private def c611 : Certificate 15 105 := .leaf 75
private def c612 : Certificate 15 105 := .bad {0,3,10}
private def c613 : Certificate 15 105 := .bad {0,3,10}
private def c614 : Certificate 15 105 := .split 10 c611 c612 c613
private def c615 : Certificate 15 105 := .bad {0,3,10}
private def c616 : Certificate 15 105 := .bad {0,3,10}
private def c617 : Certificate 15 105 := .leaf 77
private def c618 : Certificate 15 105 := .split 10 c615 c616 c617
private def c619 : Certificate 15 105 := .bad {0,3,10}
private def c620 : Certificate 15 105 := .leaf 76
private def c621 : Certificate 15 105 := .bad {0,3,10}
private def c622 : Certificate 15 105 := .split 10 c619 c620 c621
private def c623 : Certificate 15 105 := .split 3 c614 c618 c622
private def c624 : Certificate 15 105 := .split 14 c609 c610 c623
private def c625 : Certificate 15 105 := .bad {1,2,12}
private def c626 : Certificate 15 105 := .split 12 c608 c624 c625
private def c627 : Certificate 15 105 := .bad {0,2,11}
private def c628 : Certificate 15 105 := .split 11 c607 c626 c627
private def c629 : Certificate 15 105 := .split 9 c605 c606 c628
private def c630 : Certificate 15 105 := .bad {1,2,8}
private def c631 : Certificate 15 105 := .split 8 c604 c629 c630
private def c632 : Certificate 15 105 := .bad {0,2,7}
private def c633 : Certificate 15 105 := .split 7 c603 c631 c632
private def c634 : Certificate 15 105 := .split 5 c601 c602 c633
private def c635 : Certificate 15 105 := .split 4 c599 c600 c634
private def c636 : Certificate 15 105 := .leaf 53
private def c637 : Certificate 15 105 := .bad {6,9,14}
private def c638 : Certificate 15 105 := .bad {6,9,14}
private def c639 : Certificate 15 105 := .split 14 c636 c637 c638
private def c640 : Certificate 15 105 := .bad {6,9,14}
private def c641 : Certificate 15 105 := .leaf 68
private def c642 : Certificate 15 105 := .bad {6,9,14}
private def c643 : Certificate 15 105 := .split 14 c640 c641 c642
private def c644 : Certificate 15 105 := .bad {6,9,14}
private def c645 : Certificate 15 105 := .bad {6,9,14}
private def c646 : Certificate 15 105 := .leaf 29
private def c647 : Certificate 15 105 := .split 14 c644 c645 c646
private def c648 : Certificate 15 105 := .split 9 c639 c643 c647
private def c649 : Certificate 15 105 := .bad {1,5,12}
private def c650 : Certificate 15 105 := .bad {1,5,12}
private def c651 : Certificate 15 105 := .split 12 c648 c649 c650
private def c652 : Certificate 15 105 := .bad {0,4,11}
private def c653 : Certificate 15 105 := .bad {0,4,11}
private def c654 : Certificate 15 105 := .split 11 c651 c652 c653
private def c655 : Certificate 15 105 := .bad {3,4,5}
private def c656 : Certificate 15 105 := .bad {3,4,5}
private def c657 : Certificate 15 105 := .split 5 c654 c655 c656
private def c658 : Certificate 15 105 := .bad {3,4,5}
private def c659 : Certificate 15 105 := .bad {3,4,9}
private def c660 : Certificate 15 105 := .bad {3,4,9}
private def c661 : Certificate 15 105 := .bad {0,4,11}
private def c662 : Certificate 15 105 := .bad {0,4,11}
private def c663 : Certificate 15 105 := .bad {1,5,12}
private def c664 : Certificate 15 105 := .bad {1,5,12}
private def c665 : Certificate 15 105 := .bad {6,9,14}
private def c666 : Certificate 15 105 := .bad {6,9,14}
private def c667 : Certificate 15 105 := .leaf 93
private def c668 : Certificate 15 105 := .split 14 c665 c666 c667
private def c669 : Certificate 15 105 := .split 12 c663 c664 c668
private def c670 : Certificate 15 105 := .split 11 c661 c662 c669
private def c671 : Certificate 15 105 := .split 9 c659 c660 c670
private def c672 : Certificate 15 105 := .bad {3,4,5}
private def c673 : Certificate 15 105 := .split 5 c658 c671 c672
private def c674 : Certificate 15 105 := .bad {3,4,5}
private def c675 : Certificate 15 105 := .bad {3,4,5}
private def c676 : Certificate 15 105 := .bad {3,4,9}
private def c677 : Certificate 15 105 := .bad {3,4,9}
private def c678 : Certificate 15 105 := .bad {0,4,11}
private def c679 : Certificate 15 105 := .bad {1,5,12}
private def c680 : Certificate 15 105 := .bad {6,9,14}
private def c681 : Certificate 15 105 := .bad {6,9,14}
private def c682 : Certificate 15 105 := .leaf 18
private def c683 : Certificate 15 105 := .split 14 c680 c681 c682
private def c684 : Certificate 15 105 := .bad {1,5,12}
private def c685 : Certificate 15 105 := .split 12 c679 c683 c684
private def c686 : Certificate 15 105 := .bad {0,4,11}
private def c687 : Certificate 15 105 := .split 11 c678 c685 c686
private def c688 : Certificate 15 105 := .split 9 c676 c677 c687
private def c689 : Certificate 15 105 := .split 5 c674 c675 c688
private def c690 : Certificate 15 105 := .split 4 c657 c673 c689
private def c691 : Certificate 15 105 := .bad {0,3,10}
private def c692 : Certificate 15 105 := .bad {0,3,10}
private def c693 : Certificate 15 105 := .split 10 c690 c691 c692
private def c694 : Certificate 15 105 := .bad {0,3,10}
private def c695 : Certificate 15 105 := .bad {0,3,10}
private def c696 : Certificate 15 105 := .bad {3,4,5}
private def c697 : Certificate 15 105 := .bad {3,4,5}
private def c698 : Certificate 15 105 := .bad {3,4,9}
private def c699 : Certificate 15 105 := .bad {1,5,12}
private def c700 : Certificate 15 105 := .bad {6,9,14}
private def c701 : Certificate 15 105 := .leaf 64
private def c702 : Certificate 15 105 := .bad {6,9,14}
private def c703 : Certificate 15 105 := .split 14 c700 c701 c702
private def c704 : Certificate 15 105 := .bad {1,5,12}
private def c705 : Certificate 15 105 := .split 12 c699 c703 c704
private def c706 : Certificate 15 105 := .bad {0,4,11}
private def c707 : Certificate 15 105 := .bad {0,4,11}
private def c708 : Certificate 15 105 := .split 11 c705 c706 c707
private def c709 : Certificate 15 105 := .bad {3,4,9}
private def c710 : Certificate 15 105 := .split 9 c698 c708 c709
private def c711 : Certificate 15 105 := .split 5 c696 c697 c710
private def c712 : Certificate 15 105 := .bad {0,4,11}
private def c713 : Certificate 15 105 := .bad {0,4,11}
private def c714 : Certificate 15 105 := .leaf 58
private def c715 : Certificate 15 105 := .bad {1,5,12}
private def c716 : Certificate 15 105 := .bad {1,5,12}
private def c717 : Certificate 15 105 := .split 12 c714 c715 c716
private def c718 : Certificate 15 105 := .bad {1,5,12}
private def c719 : Certificate 15 105 := .bad {1,5,12}
private def c720 : Certificate 15 105 := .leaf 97
private def c721 : Certificate 15 105 := .split 12 c718 c719 c720
private def c722 : Certificate 15 105 := .bad {1,5,12}
private def c723 : Certificate 15 105 := .leaf 37
private def c724 : Certificate 15 105 := .bad {1,5,12}
private def c725 : Certificate 15 105 := .split 12 c722 c723 c724
private def c726 : Certificate 15 105 := .split 5 c717 c721 c725
private def c727 : Certificate 15 105 := .bad {6,9,14}
private def c728 : Certificate 15 105 := .bad {6,9,14}
private def c729 : Certificate 15 105 := .split 14 c726 c727 c728
private def c730 : Certificate 15 105 := .split 11 c712 c713 c729
private def c731 : Certificate 15 105 := .bad {3,4,9}
private def c732 : Certificate 15 105 := .bad {3,4,9}
private def c733 : Certificate 15 105 := .split 9 c730 c731 c732
private def c734 : Certificate 15 105 := .bad {3,4,5}
private def c735 : Certificate 15 105 := .bad {3,4,5}
private def c736 : Certificate 15 105 := .bad {3,4,9}
private def c737 : Certificate 15 105 := .bad {3,4,9}
private def c738 : Certificate 15 105 := .bad {0,4,11}
private def c739 : Certificate 15 105 := .bad {1,5,12}
private def c740 : Certificate 15 105 := .bad {6,9,14}
private def c741 : Certificate 15 105 := .bad {6,9,14}
private def c742 : Certificate 15 105 := .leaf 20
private def c743 : Certificate 15 105 := .split 14 c740 c741 c742
private def c744 : Certificate 15 105 := .bad {1,5,12}
private def c745 : Certificate 15 105 := .split 12 c739 c743 c744
private def c746 : Certificate 15 105 := .bad {0,4,11}
private def c747 : Certificate 15 105 := .split 11 c738 c745 c746
private def c748 : Certificate 15 105 := .split 9 c736 c737 c747
private def c749 : Certificate 15 105 := .split 5 c734 c735 c748
private def c750 : Certificate 15 105 := .split 4 c711 c733 c749
private def c751 : Certificate 15 105 := .split 10 c694 c695 c750
private def c752 : Certificate 15 105 := .bad {0,3,10}
private def c753 : Certificate 15 105 := .bad {3,4,5}
private def c754 : Certificate 15 105 := .bad {3,4,9}
private def c755 : Certificate 15 105 := .bad {1,5,12}
private def c756 : Certificate 15 105 := .bad {1,5,12}
private def c757 : Certificate 15 105 := .bad {6,9,14}
private def c758 : Certificate 15 105 := .leaf 73
private def c759 : Certificate 15 105 := .bad {6,9,14}
private def c760 : Certificate 15 105 := .split 14 c757 c758 c759
private def c761 : Certificate 15 105 := .split 12 c755 c756 c760
private def c762 : Certificate 15 105 := .bad {0,4,11}
private def c763 : Certificate 15 105 := .bad {0,4,11}
private def c764 : Certificate 15 105 := .split 11 c761 c762 c763
private def c765 : Certificate 15 105 := .bad {3,4,9}
private def c766 : Certificate 15 105 := .split 9 c754 c764 c765
private def c767 : Certificate 15 105 := .bad {3,4,5}
private def c768 : Certificate 15 105 := .split 5 c753 c766 c767
private def c769 : Certificate 15 105 := .bad {3,4,5}
private def c770 : Certificate 15 105 := .bad {3,4,9}
private def c771 : Certificate 15 105 := .bad {0,4,11}
private def c772 : Certificate 15 105 := .bad {0,4,11}
private def c773 : Certificate 15 105 := .bad {1,5,12}
private def c774 : Certificate 15 105 := .bad {1,5,12}
private def c775 : Certificate 15 105 := .bad {6,9,14}
private def c776 : Certificate 15 105 := .leaf 100
private def c777 : Certificate 15 105 := .bad {6,9,14}
private def c778 : Certificate 15 105 := .split 14 c775 c776 c777
private def c779 : Certificate 15 105 := .split 12 c773 c774 c778
private def c780 : Certificate 15 105 := .split 11 c771 c772 c779
private def c781 : Certificate 15 105 := .bad {3,4,9}
private def c782 : Certificate 15 105 := .split 9 c770 c780 c781
private def c783 : Certificate 15 105 := .bad {3,4,5}
private def c784 : Certificate 15 105 := .split 5 c769 c782 c783
private def c785 : Certificate 15 105 := .bad {0,4,11}
private def c786 : Certificate 15 105 := .leaf 49
private def c787 : Certificate 15 105 := .bad {6,9,14}
private def c788 : Certificate 15 105 := .bad {6,9,14}
private def c789 : Certificate 15 105 := .split 14 c786 c787 c788
private def c790 : Certificate 15 105 := .bad {1,5,12}
private def c791 : Certificate 15 105 := .bad {1,5,12}
private def c792 : Certificate 15 105 := .split 12 c789 c790 c791
private def c793 : Certificate 15 105 := .bad {3,5,9}
private def c794 : Certificate 15 105 := .bad {3,5,9}
private def c795 : Certificate 15 105 := .split 9 c792 c793 c794
private def c796 : Certificate 15 105 := .bad {3,5,9}
private def c797 : Certificate 15 105 := .bad {1,5,12}
private def c798 : Certificate 15 105 := .bad {1,5,12}
private def c799 : Certificate 15 105 := .bad {6,9,14}
private def c800 : Certificate 15 105 := .leaf 40
private def c801 : Certificate 15 105 := .bad {6,9,14}
private def c802 : Certificate 15 105 := .split 14 c799 c800 c801
private def c803 : Certificate 15 105 := .split 12 c797 c798 c802
private def c804 : Certificate 15 105 := .bad {3,5,9}
private def c805 : Certificate 15 105 := .split 9 c796 c803 c804
private def c806 : Certificate 15 105 := .bad {3,5,9}
private def c807 : Certificate 15 105 := .bad {3,5,9}
private def c808 : Certificate 15 105 := .bad {1,5,12}
private def c809 : Certificate 15 105 := .bad {6,9,14}
private def c810 : Certificate 15 105 := .bad {6,9,14}
private def c811 : Certificate 15 105 := .leaf 19
private def c812 : Certificate 15 105 := .split 14 c809 c810 c811
private def c813 : Certificate 15 105 := .bad {1,5,12}
private def c814 : Certificate 15 105 := .split 12 c808 c812 c813
private def c815 : Certificate 15 105 := .split 9 c806 c807 c814
private def c816 : Certificate 15 105 := .split 5 c795 c805 c815
private def c817 : Certificate 15 105 := .bad {0,4,11}
private def c818 : Certificate 15 105 := .split 11 c785 c816 c817
private def c819 : Certificate 15 105 := .split 4 c768 c784 c818
private def c820 : Certificate 15 105 := .bad {0,3,10}
private def c821 : Certificate 15 105 := .split 10 c752 c819 c820
private def c822 : Certificate 15 105 := .split 3 c693 c751 c821
private def c823 : Certificate 15 105 := .bad {1,2,8}
private def c824 : Certificate 15 105 := .bad {1,2,8}
private def c825 : Certificate 15 105 := .split 8 c822 c823 c824
private def c826 : Certificate 15 105 := .bad {0,2,7}
private def c827 : Certificate 15 105 := .bad {0,2,7}
private def c828 : Certificate 15 105 := .split 7 c825 c826 c827
private def c829 : Certificate 15 105 := .bad {0,2,4}
private def c830 : Certificate 15 105 := .bad {0,2,4}
private def c831 : Certificate 15 105 := .bad {1,2,5}
private def c832 : Certificate 15 105 := .bad {1,2,5}
private def c833 : Certificate 15 105 := .bad {0,2,7}
private def c834 : Certificate 15 105 := .bad {0,2,7}
private def c835 : Certificate 15 105 := .bad {1,2,8}
private def c836 : Certificate 15 105 := .bad {1,2,8}
private def c837 : Certificate 15 105 := .bad {4,5,9}
private def c838 : Certificate 15 105 := .bad {4,5,9}
private def c839 : Certificate 15 105 := .bad {0,2,11}
private def c840 : Certificate 15 105 := .bad {1,2,12}
private def c841 : Certificate 15 105 := .bad {6,7,14}
private def c842 : Certificate 15 105 := .bad {6,7,14}
private def c843 : Certificate 15 105 := .leaf 12
private def c844 : Certificate 15 105 := .bad {0,3,10}
private def c845 : Certificate 15 105 := .bad {0,3,10}
private def c846 : Certificate 15 105 := .split 10 c843 c844 c845
private def c847 : Certificate 15 105 := .bad {0,3,10}
private def c848 : Certificate 15 105 := .bad {0,3,10}
private def c849 : Certificate 15 105 := .leaf 14
private def c850 : Certificate 15 105 := .split 10 c847 c848 c849
private def c851 : Certificate 15 105 := .bad {0,3,10}
private def c852 : Certificate 15 105 := .leaf 13
private def c853 : Certificate 15 105 := .bad {0,3,10}
private def c854 : Certificate 15 105 := .split 10 c851 c852 c853
private def c855 : Certificate 15 105 := .split 3 c846 c850 c854
private def c856 : Certificate 15 105 := .split 14 c841 c842 c855
private def c857 : Certificate 15 105 := .bad {1,2,12}
private def c858 : Certificate 15 105 := .split 12 c840 c856 c857
private def c859 : Certificate 15 105 := .bad {0,2,11}
private def c860 : Certificate 15 105 := .split 11 c839 c858 c859
private def c861 : Certificate 15 105 := .split 9 c837 c838 c860
private def c862 : Certificate 15 105 := .split 8 c835 c836 c861
private def c863 : Certificate 15 105 := .split 7 c833 c834 c862
private def c864 : Certificate 15 105 := .split 5 c831 c832 c863
private def c865 : Certificate 15 105 := .split 4 c829 c830 c864
private def c866 : Certificate 15 105 := .split 2 c635 c828 c865
private def c867 : Certificate 15 105 := .bad {0,1,6}
private def c868 : Certificate 15 105 := .bad {0,1,6}
private def c869 : Certificate 15 105 := .split 6 c866 c867 c868
private def c870 : Certificate 15 105 := .bad {0,1,3}
private def c871 : Certificate 15 105 := .bad {0,1,3}
private def c872 : Certificate 15 105 := .bad {0,1,6}
private def c873 : Certificate 15 105 := .bad {0,1,6}
private def c874 : Certificate 15 105 := .bad {0,1,10}
private def c875 : Certificate 15 105 := .bad {0,2,4}
private def c876 : Certificate 15 105 := .bad {0,2,4}
private def c877 : Certificate 15 105 := .bad {1,2,5}
private def c878 : Certificate 15 105 := .bad {0,2,7}
private def c879 : Certificate 15 105 := .bad {1,2,8}
private def c880 : Certificate 15 105 := .bad {3,5,9}
private def c881 : Certificate 15 105 := .bad {0,2,11}
private def c882 : Certificate 15 105 := .bad {1,2,12}
private def c883 : Certificate 15 105 := .bad {6,7,14}
private def c884 : Certificate 15 105 := .bad {6,7,14}
private def c885 : Certificate 15 105 := .leaf 80
private def c886 : Certificate 15 105 := .split 14 c883 c884 c885
private def c887 : Certificate 15 105 := .bad {1,2,12}
private def c888 : Certificate 15 105 := .split 12 c882 c886 c887
private def c889 : Certificate 15 105 := .bad {0,2,11}
private def c890 : Certificate 15 105 := .split 11 c881 c888 c889
private def c891 : Certificate 15 105 := .bad {3,5,9}
private def c892 : Certificate 15 105 := .split 9 c880 c890 c891
private def c893 : Certificate 15 105 := .bad {1,2,8}
private def c894 : Certificate 15 105 := .split 8 c879 c892 c893
private def c895 : Certificate 15 105 := .bad {0,2,7}
private def c896 : Certificate 15 105 := .split 7 c878 c894 c895
private def c897 : Certificate 15 105 := .bad {1,2,5}
private def c898 : Certificate 15 105 := .split 5 c877 c896 c897
private def c899 : Certificate 15 105 := .split 4 c875 c876 c898
private def c900 : Certificate 15 105 := .bad {1,2,5}
private def c901 : Certificate 15 105 := .bad {1,2,8}
private def c902 : Certificate 15 105 := .bad {3,5,9}
private def c903 : Certificate 15 105 := .bad {1,2,12}
private def c904 : Certificate 15 105 := .bad {1,2,12}
private def c905 : Certificate 15 105 := .bad {6,7,14}
private def c906 : Certificate 15 105 := .leaf 74
private def c907 : Certificate 15 105 := .bad {0,4,11}
private def c908 : Certificate 15 105 := .bad {0,4,11}
private def c909 : Certificate 15 105 := .split 11 c906 c907 c908
private def c910 : Certificate 15 105 := .bad {0,4,11}
private def c911 : Certificate 15 105 := .bad {0,4,11}
private def c912 : Certificate 15 105 := .leaf 101
private def c913 : Certificate 15 105 := .split 11 c910 c911 c912
private def c914 : Certificate 15 105 := .bad {0,4,11}
private def c915 : Certificate 15 105 := .leaf 41
private def c916 : Certificate 15 105 := .bad {0,4,11}
private def c917 : Certificate 15 105 := .split 11 c914 c915 c916
private def c918 : Certificate 15 105 := .split 4 c909 c913 c917
private def c919 : Certificate 15 105 := .bad {6,7,14}
private def c920 : Certificate 15 105 := .split 14 c905 c918 c919
private def c921 : Certificate 15 105 := .split 12 c903 c904 c920
private def c922 : Certificate 15 105 := .bad {3,5,9}
private def c923 : Certificate 15 105 := .split 9 c902 c921 c922
private def c924 : Certificate 15 105 := .bad {1,2,8}
private def c925 : Certificate 15 105 := .split 8 c901 c923 c924
private def c926 : Certificate 15 105 := .bad {0,2,7}
private def c927 : Certificate 15 105 := .bad {0,2,7}
private def c928 : Certificate 15 105 := .split 7 c925 c926 c927
private def c929 : Certificate 15 105 := .bad {1,2,5}
private def c930 : Certificate 15 105 := .split 5 c900 c928 c929
private def c931 : Certificate 15 105 := .bad {0,2,4}
private def c932 : Certificate 15 105 := .bad {0,2,4}
private def c933 : Certificate 15 105 := .bad {0,2,7}
private def c934 : Certificate 15 105 := .bad {0,2,7}
private def c935 : Certificate 15 105 := .bad {0,2,11}
private def c936 : Certificate 15 105 := .leaf 47
private def c937 : Certificate 15 105 := .bad {3,5,9}
private def c938 : Certificate 15 105 := .bad {3,5,9}
private def c939 : Certificate 15 105 := .split 9 c936 c937 c938
private def c940 : Certificate 15 105 := .bad {1,5,8}
private def c941 : Certificate 15 105 := .bad {1,5,8}
private def c942 : Certificate 15 105 := .split 8 c939 c940 c941
private def c943 : Certificate 15 105 := .bad {1,5,8}
private def c944 : Certificate 15 105 := .bad {3,5,9}
private def c945 : Certificate 15 105 := .leaf 26
private def c946 : Certificate 15 105 := .bad {3,5,9}
private def c947 : Certificate 15 105 := .split 9 c944 c945 c946
private def c948 : Certificate 15 105 := .bad {1,5,8}
private def c949 : Certificate 15 105 := .split 8 c943 c947 c948
private def c950 : Certificate 15 105 := .bad {1,5,8}
private def c951 : Certificate 15 105 := .bad {1,5,8}
private def c952 : Certificate 15 105 := .bad {3,5,9}
private def c953 : Certificate 15 105 := .bad {3,5,9}
private def c954 : Certificate 15 105 := .leaf 8
private def c955 : Certificate 15 105 := .split 9 c952 c953 c954
private def c956 : Certificate 15 105 := .split 8 c950 c951 c955
private def c957 : Certificate 15 105 := .split 5 c942 c949 c956
private def c958 : Certificate 15 105 := .bad {6,7,14}
private def c959 : Certificate 15 105 := .bad {6,7,14}
private def c960 : Certificate 15 105 := .split 14 c957 c958 c959
private def c961 : Certificate 15 105 := .bad {1,2,12}
private def c962 : Certificate 15 105 := .bad {1,2,12}
private def c963 : Certificate 15 105 := .split 12 c960 c961 c962
private def c964 : Certificate 15 105 := .bad {0,2,11}
private def c965 : Certificate 15 105 := .split 11 c935 c963 c964
private def c966 : Certificate 15 105 := .split 7 c933 c934 c965
private def c967 : Certificate 15 105 := .split 4 c931 c932 c966
private def c968 : Certificate 15 105 := .split 2 c899 c930 c967
private def c969 : Certificate 15 105 := .bad {0,1,10}
private def c970 : Certificate 15 105 := .split 10 c874 c968 c969
private def c971 : Certificate 15 105 := .split 6 c872 c873 c970
private def c972 : Certificate 15 105 := .split 3 c870 c871 c971
private def c973 : Certificate 15 105 := .split 1 c598 c869 c972
private def c974 : Certificate 15 105 := .bad {0,1,3}
private def c975 : Certificate 15 105 := .bad {0,1,6}
private def c976 : Certificate 15 105 := .bad {0,1,10}
private def c977 : Certificate 15 105 := .bad {0,2,4}
private def c978 : Certificate 15 105 := .bad {0,2,7}
private def c979 : Certificate 15 105 := .bad {0,2,11}
private def c980 : Certificate 15 105 := .leaf 56
private def c981 : Certificate 15 105 := .bad {6,8,14}
private def c982 : Certificate 15 105 := .bad {6,8,14}
private def c983 : Certificate 15 105 := .split 14 c980 c981 c982
private def c984 : Certificate 15 105 := .bad {1,8,12}
private def c985 : Certificate 15 105 := .bad {1,8,12}
private def c986 : Certificate 15 105 := .split 12 c983 c984 c985
private def c987 : Certificate 15 105 := .bad {1,8,12}
private def c988 : Certificate 15 105 := .bad {6,8,14}
private def c989 : Certificate 15 105 := .bad {6,8,14}
private def c990 : Certificate 15 105 := .leaf 83
private def c991 : Certificate 15 105 := .split 14 c988 c989 c990
private def c992 : Certificate 15 105 := .bad {1,8,12}
private def c993 : Certificate 15 105 := .split 12 c987 c991 c992
private def c994 : Certificate 15 105 := .bad {1,8,12}
private def c995 : Certificate 15 105 := .bad {1,8,12}
private def c996 : Certificate 15 105 := .bad {6,8,14}
private def c997 : Certificate 15 105 := .leaf 32
private def c998 : Certificate 15 105 := .bad {6,8,14}
private def c999 : Certificate 15 105 := .split 14 c996 c997 c998
private def c1000 : Certificate 15 105 := .split 12 c994 c995 c999
private def c1001 : Certificate 15 105 := .split 8 c986 c993 c1000
private def c1002 : Certificate 15 105 := .bad {0,2,11}
private def c1003 : Certificate 15 105 := .split 11 c979 c1001 c1002
private def c1004 : Certificate 15 105 := .bad {3,4,9}
private def c1005 : Certificate 15 105 := .bad {3,4,9}
private def c1006 : Certificate 15 105 := .split 9 c1003 c1004 c1005
private def c1007 : Certificate 15 105 := .bad {0,2,7}
private def c1008 : Certificate 15 105 := .split 7 c978 c1006 c1007
private def c1009 : Certificate 15 105 := .bad {1,2,5}
private def c1010 : Certificate 15 105 := .bad {1,2,5}
private def c1011 : Certificate 15 105 := .split 5 c1008 c1009 c1010
private def c1012 : Certificate 15 105 := .bad {0,2,4}
private def c1013 : Certificate 15 105 := .split 4 c977 c1011 c1012
private def c1014 : Certificate 15 105 := .bad {0,2,4}
private def c1015 : Certificate 15 105 := .bad {1,2,5}
private def c1016 : Certificate 15 105 := .bad {0,2,7}
private def c1017 : Certificate 15 105 := .bad {1,2,8}
private def c1018 : Certificate 15 105 := .bad {1,2,8}
private def c1019 : Certificate 15 105 := .bad {0,2,11}
private def c1020 : Certificate 15 105 := .bad {0,2,11}
private def c1021 : Certificate 15 105 := .bad {1,2,12}
private def c1022 : Certificate 15 105 := .bad {1,2,12}
private def c1023 : Certificate 15 105 := .bad {6,8,14}
private def c1024 : Certificate 15 105 := .leaf 94
private def c1025 : Certificate 15 105 := .bad {6,8,14}
private def c1026 : Certificate 15 105 := .split 14 c1023 c1024 c1025
private def c1027 : Certificate 15 105 := .split 12 c1021 c1022 c1026
private def c1028 : Certificate 15 105 := .split 11 c1019 c1020 c1027
private def c1029 : Certificate 15 105 := .bad {3,4,9}
private def c1030 : Certificate 15 105 := .bad {3,4,9}
private def c1031 : Certificate 15 105 := .split 9 c1028 c1029 c1030
private def c1032 : Certificate 15 105 := .split 8 c1017 c1018 c1031
private def c1033 : Certificate 15 105 := .bad {0,2,7}
private def c1034 : Certificate 15 105 := .split 7 c1016 c1032 c1033
private def c1035 : Certificate 15 105 := .bad {1,2,5}
private def c1036 : Certificate 15 105 := .split 5 c1015 c1034 c1035
private def c1037 : Certificate 15 105 := .bad {0,2,4}
private def c1038 : Certificate 15 105 := .split 4 c1014 c1036 c1037
private def c1039 : Certificate 15 105 := .bad {1,2,5}
private def c1040 : Certificate 15 105 := .bad {1,2,5}
private def c1041 : Certificate 15 105 := .bad {1,2,8}
private def c1042 : Certificate 15 105 := .bad {1,2,8}
private def c1043 : Certificate 15 105 := .bad {1,2,12}
private def c1044 : Certificate 15 105 := .bad {1,2,12}
private def c1045 : Certificate 15 105 := .bad {6,8,14}
private def c1046 : Certificate 15 105 := .bad {3,4,9}
private def c1047 : Certificate 15 105 := .leaf 60
private def c1048 : Certificate 15 105 := .bad {3,4,9}
private def c1049 : Certificate 15 105 := .split 9 c1046 c1047 c1048
private def c1050 : Certificate 15 105 := .bad {0,4,7}
private def c1051 : Certificate 15 105 := .bad {0,4,7}
private def c1052 : Certificate 15 105 := .split 7 c1049 c1050 c1051
private def c1053 : Certificate 15 105 := .bad {0,4,7}
private def c1054 : Certificate 15 105 := .leaf 21
private def c1055 : Certificate 15 105 := .bad {3,4,9}
private def c1056 : Certificate 15 105 := .bad {3,4,9}
private def c1057 : Certificate 15 105 := .split 9 c1054 c1055 c1056
private def c1058 : Certificate 15 105 := .bad {0,4,7}
private def c1059 : Certificate 15 105 := .split 7 c1053 c1057 c1058
private def c1060 : Certificate 15 105 := .bad {0,4,7}
private def c1061 : Certificate 15 105 := .bad {0,4,7}
private def c1062 : Certificate 15 105 := .bad {3,4,9}
private def c1063 : Certificate 15 105 := .bad {3,4,9}
private def c1064 : Certificate 15 105 := .leaf 9
private def c1065 : Certificate 15 105 := .split 9 c1062 c1063 c1064
private def c1066 : Certificate 15 105 := .split 7 c1060 c1061 c1065
private def c1067 : Certificate 15 105 := .split 4 c1052 c1059 c1066
private def c1068 : Certificate 15 105 := .bad {6,8,14}
private def c1069 : Certificate 15 105 := .split 14 c1045 c1067 c1068
private def c1070 : Certificate 15 105 := .split 12 c1043 c1044 c1069
private def c1071 : Certificate 15 105 := .bad {0,2,11}
private def c1072 : Certificate 15 105 := .bad {0,2,11}
private def c1073 : Certificate 15 105 := .split 11 c1070 c1071 c1072
private def c1074 : Certificate 15 105 := .split 8 c1041 c1042 c1073
private def c1075 : Certificate 15 105 := .split 5 c1039 c1040 c1074
private def c1076 : Certificate 15 105 := .split 2 c1013 c1038 c1075
private def c1077 : Certificate 15 105 := .bad {0,1,10}
private def c1078 : Certificate 15 105 := .split 10 c976 c1076 c1077
private def c1079 : Certificate 15 105 := .bad {0,1,6}
private def c1080 : Certificate 15 105 := .split 6 c975 c1078 c1079
private def c1081 : Certificate 15 105 := .bad {0,1,3}
private def c1082 : Certificate 15 105 := .split 3 c974 c1080 c1081
private def c1083 : Certificate 15 105 := .bad {0,1,3}
private def c1084 : Certificate 15 105 := .bad {0,1,6}
private def c1085 : Certificate 15 105 := .bad {0,1,10}
private def c1086 : Certificate 15 105 := .bad {0,1,10}
private def c1087 : Certificate 15 105 := .bad {0,2,4}
private def c1088 : Certificate 15 105 := .bad {1,2,5}
private def c1089 : Certificate 15 105 := .bad {1,2,5}
private def c1090 : Certificate 15 105 := .bad {0,2,7}
private def c1091 : Certificate 15 105 := .bad {1,2,8}
private def c1092 : Certificate 15 105 := .bad {0,2,11}
private def c1093 : Certificate 15 105 := .bad {1,2,12}
private def c1094 : Certificate 15 105 := .bad {6,8,14}
private def c1095 : Certificate 15 105 := .bad {6,8,14}
private def c1096 : Certificate 15 105 := .leaf 79
private def c1097 : Certificate 15 105 := .split 14 c1094 c1095 c1096
private def c1098 : Certificate 15 105 := .bad {1,2,12}
private def c1099 : Certificate 15 105 := .split 12 c1093 c1097 c1098
private def c1100 : Certificate 15 105 := .bad {0,2,11}
private def c1101 : Certificate 15 105 := .split 11 c1092 c1099 c1100
private def c1102 : Certificate 15 105 := .bad {3,4,9}
private def c1103 : Certificate 15 105 := .bad {3,4,9}
private def c1104 : Certificate 15 105 := .split 9 c1101 c1102 c1103
private def c1105 : Certificate 15 105 := .bad {1,2,8}
private def c1106 : Certificate 15 105 := .split 8 c1091 c1104 c1105
private def c1107 : Certificate 15 105 := .bad {0,2,7}
private def c1108 : Certificate 15 105 := .split 7 c1090 c1106 c1107
private def c1109 : Certificate 15 105 := .split 5 c1088 c1089 c1108
private def c1110 : Certificate 15 105 := .bad {0,2,4}
private def c1111 : Certificate 15 105 := .split 4 c1087 c1109 c1110
private def c1112 : Certificate 15 105 := .bad {0,2,4}
private def c1113 : Certificate 15 105 := .bad {0,2,7}
private def c1114 : Certificate 15 105 := .bad {0,2,11}
private def c1115 : Certificate 15 105 := .bad {0,2,11}
private def c1116 : Certificate 15 105 := .leaf 59
private def c1117 : Certificate 15 105 := .bad {1,5,12}
private def c1118 : Certificate 15 105 := .bad {1,5,12}
private def c1119 : Certificate 15 105 := .split 12 c1116 c1117 c1118
private def c1120 : Certificate 15 105 := .bad {1,5,12}
private def c1121 : Certificate 15 105 := .bad {1,5,12}
private def c1122 : Certificate 15 105 := .leaf 98
private def c1123 : Certificate 15 105 := .split 12 c1120 c1121 c1122
private def c1124 : Certificate 15 105 := .bad {1,5,12}
private def c1125 : Certificate 15 105 := .leaf 38
private def c1126 : Certificate 15 105 := .bad {1,5,12}
private def c1127 : Certificate 15 105 := .split 12 c1124 c1125 c1126
private def c1128 : Certificate 15 105 := .split 5 c1119 c1123 c1127
private def c1129 : Certificate 15 105 := .bad {6,8,14}
private def c1130 : Certificate 15 105 := .bad {6,8,14}
private def c1131 : Certificate 15 105 := .split 14 c1128 c1129 c1130
private def c1132 : Certificate 15 105 := .split 11 c1114 c1115 c1131
private def c1133 : Certificate 15 105 := .bad {3,4,9}
private def c1134 : Certificate 15 105 := .bad {3,4,9}
private def c1135 : Certificate 15 105 := .split 9 c1132 c1133 c1134
private def c1136 : Certificate 15 105 := .bad {1,2,8}
private def c1137 : Certificate 15 105 := .bad {1,2,8}
private def c1138 : Certificate 15 105 := .split 8 c1135 c1136 c1137
private def c1139 : Certificate 15 105 := .bad {0,2,7}
private def c1140 : Certificate 15 105 := .split 7 c1113 c1138 c1139
private def c1141 : Certificate 15 105 := .bad {0,2,4}
private def c1142 : Certificate 15 105 := .split 4 c1112 c1140 c1141
private def c1143 : Certificate 15 105 := .bad {1,2,5}
private def c1144 : Certificate 15 105 := .bad {1,2,5}
private def c1145 : Certificate 15 105 := .bad {1,2,8}
private def c1146 : Certificate 15 105 := .bad {1,2,8}
private def c1147 : Certificate 15 105 := .bad {1,2,12}
private def c1148 : Certificate 15 105 := .bad {6,8,14}
private def c1149 : Certificate 15 105 := .bad {3,4,9}
private def c1150 : Certificate 15 105 := .leaf 62
private def c1151 : Certificate 15 105 := .bad {3,4,9}
private def c1152 : Certificate 15 105 := .split 9 c1149 c1150 c1151
private def c1153 : Certificate 15 105 := .bad {0,4,7}
private def c1154 : Certificate 15 105 := .bad {0,4,7}
private def c1155 : Certificate 15 105 := .split 7 c1152 c1153 c1154
private def c1156 : Certificate 15 105 := .bad {0,4,7}
private def c1157 : Certificate 15 105 := .leaf 23
private def c1158 : Certificate 15 105 := .bad {3,4,9}
private def c1159 : Certificate 15 105 := .bad {3,4,9}
private def c1160 : Certificate 15 105 := .split 9 c1157 c1158 c1159
private def c1161 : Certificate 15 105 := .bad {0,4,7}
private def c1162 : Certificate 15 105 := .split 7 c1156 c1160 c1161
private def c1163 : Certificate 15 105 := .bad {0,4,7}
private def c1164 : Certificate 15 105 := .bad {0,4,7}
private def c1165 : Certificate 15 105 := .bad {3,4,9}
private def c1166 : Certificate 15 105 := .bad {3,4,9}
private def c1167 : Certificate 15 105 := .leaf 11
private def c1168 : Certificate 15 105 := .split 9 c1165 c1166 c1167
private def c1169 : Certificate 15 105 := .split 7 c1163 c1164 c1168
private def c1170 : Certificate 15 105 := .split 4 c1155 c1162 c1169
private def c1171 : Certificate 15 105 := .bad {6,8,14}
private def c1172 : Certificate 15 105 := .split 14 c1148 c1170 c1171
private def c1173 : Certificate 15 105 := .bad {1,2,12}
private def c1174 : Certificate 15 105 := .split 12 c1147 c1172 c1173
private def c1175 : Certificate 15 105 := .bad {0,2,11}
private def c1176 : Certificate 15 105 := .bad {0,2,11}
private def c1177 : Certificate 15 105 := .split 11 c1174 c1175 c1176
private def c1178 : Certificate 15 105 := .split 8 c1145 c1146 c1177
private def c1179 : Certificate 15 105 := .split 5 c1143 c1144 c1178
private def c1180 : Certificate 15 105 := .split 2 c1111 c1142 c1179
private def c1181 : Certificate 15 105 := .split 10 c1085 c1086 c1180
private def c1182 : Certificate 15 105 := .bad {0,1,6}
private def c1183 : Certificate 15 105 := .split 6 c1084 c1181 c1182
private def c1184 : Certificate 15 105 := .bad {0,1,3}
private def c1185 : Certificate 15 105 := .split 3 c1083 c1183 c1184
private def c1186 : Certificate 15 105 := .bad {0,2,4}
private def c1187 : Certificate 15 105 := .bad {1,2,5}
private def c1188 : Certificate 15 105 := .bad {0,2,7}
private def c1189 : Certificate 15 105 := .bad {1,2,8}
private def c1190 : Certificate 15 105 := .bad {0,2,11}
private def c1191 : Certificate 15 105 := .bad {1,2,12}
private def c1192 : Certificate 15 105 := .bad {7,8,14}
private def c1193 : Certificate 15 105 := .bad {7,8,14}
private def c1194 : Certificate 15 105 := .bad {3,4,9}
private def c1195 : Certificate 15 105 := .bad {3,4,9}
private def c1196 : Certificate 15 105 := .leaf 87
private def c1197 : Certificate 15 105 := .split 9 c1194 c1195 c1196
private def c1198 : Certificate 15 105 := .bad {0,3,6}
private def c1199 : Certificate 15 105 := .bad {0,3,6}
private def c1200 : Certificate 15 105 := .split 6 c1197 c1198 c1199
private def c1201 : Certificate 15 105 := .bad {0,3,6}
private def c1202 : Certificate 15 105 := .leaf 88
private def c1203 : Certificate 15 105 := .bad {3,4,9}
private def c1204 : Certificate 15 105 := .bad {3,4,9}
private def c1205 : Certificate 15 105 := .split 9 c1202 c1203 c1204
private def c1206 : Certificate 15 105 := .bad {0,3,6}
private def c1207 : Certificate 15 105 := .split 6 c1201 c1205 c1206
private def c1208 : Certificate 15 105 := .bad {0,3,6}
private def c1209 : Certificate 15 105 := .bad {0,3,6}
private def c1210 : Certificate 15 105 := .bad {3,4,9}
private def c1211 : Certificate 15 105 := .leaf 89
private def c1212 : Certificate 15 105 := .bad {3,4,9}
private def c1213 : Certificate 15 105 := .split 9 c1210 c1211 c1212
private def c1214 : Certificate 15 105 := .split 6 c1208 c1209 c1213
private def c1215 : Certificate 15 105 := .split 3 c1200 c1207 c1214
private def c1216 : Certificate 15 105 := .split 14 c1192 c1193 c1215
private def c1217 : Certificate 15 105 := .bad {1,2,12}
private def c1218 : Certificate 15 105 := .split 12 c1191 c1216 c1217
private def c1219 : Certificate 15 105 := .bad {0,2,11}
private def c1220 : Certificate 15 105 := .split 11 c1190 c1218 c1219
private def c1221 : Certificate 15 105 := .bad {1,2,8}
private def c1222 : Certificate 15 105 := .split 8 c1189 c1220 c1221
private def c1223 : Certificate 15 105 := .bad {0,2,7}
private def c1224 : Certificate 15 105 := .split 7 c1188 c1222 c1223
private def c1225 : Certificate 15 105 := .bad {1,2,5}
private def c1226 : Certificate 15 105 := .split 5 c1187 c1224 c1225
private def c1227 : Certificate 15 105 := .bad {0,2,4}
private def c1228 : Certificate 15 105 := .split 4 c1186 c1226 c1227
private def c1229 : Certificate 15 105 := .bad {0,2,4}
private def c1230 : Certificate 15 105 := .bad {1,2,5}
private def c1231 : Certificate 15 105 := .bad {0,2,7}
private def c1232 : Certificate 15 105 := .bad {1,2,8}
private def c1233 : Certificate 15 105 := .bad {0,2,11}
private def c1234 : Certificate 15 105 := .bad {0,2,11}
private def c1235 : Certificate 15 105 := .bad {1,2,12}
private def c1236 : Certificate 15 105 := .bad {1,2,12}
private def c1237 : Certificate 15 105 := .bad {7,8,14}
private def c1238 : Certificate 15 105 := .bad {7,8,14}
private def c1239 : Certificate 15 105 := .bad {3,4,9}
private def c1240 : Certificate 15 105 := .bad {3,4,9}
private def c1241 : Certificate 15 105 := .leaf 102
private def c1242 : Certificate 15 105 := .split 9 c1239 c1240 c1241
private def c1243 : Certificate 15 105 := .bad {0,3,6}
private def c1244 : Certificate 15 105 := .bad {0,3,6}
private def c1245 : Certificate 15 105 := .split 6 c1242 c1243 c1244
private def c1246 : Certificate 15 105 := .bad {0,3,6}
private def c1247 : Certificate 15 105 := .leaf 103
private def c1248 : Certificate 15 105 := .bad {3,4,9}
private def c1249 : Certificate 15 105 := .bad {3,4,9}
private def c1250 : Certificate 15 105 := .split 9 c1247 c1248 c1249
private def c1251 : Certificate 15 105 := .bad {0,3,6}
private def c1252 : Certificate 15 105 := .split 6 c1246 c1250 c1251
private def c1253 : Certificate 15 105 := .bad {0,3,6}
private def c1254 : Certificate 15 105 := .bad {0,3,6}
private def c1255 : Certificate 15 105 := .bad {3,4,9}
private def c1256 : Certificate 15 105 := .leaf 104
private def c1257 : Certificate 15 105 := .bad {3,4,9}
private def c1258 : Certificate 15 105 := .split 9 c1255 c1256 c1257
private def c1259 : Certificate 15 105 := .split 6 c1253 c1254 c1258
private def c1260 : Certificate 15 105 := .split 3 c1245 c1252 c1259
private def c1261 : Certificate 15 105 := .split 14 c1237 c1238 c1260
private def c1262 : Certificate 15 105 := .split 12 c1235 c1236 c1261
private def c1263 : Certificate 15 105 := .split 11 c1233 c1234 c1262
private def c1264 : Certificate 15 105 := .bad {1,2,8}
private def c1265 : Certificate 15 105 := .split 8 c1232 c1263 c1264
private def c1266 : Certificate 15 105 := .bad {0,2,7}
private def c1267 : Certificate 15 105 := .split 7 c1231 c1265 c1266
private def c1268 : Certificate 15 105 := .bad {1,2,5}
private def c1269 : Certificate 15 105 := .split 5 c1230 c1267 c1268
private def c1270 : Certificate 15 105 := .bad {0,2,4}
private def c1271 : Certificate 15 105 := .split 4 c1229 c1269 c1270
private def c1272 : Certificate 15 105 := .leaf 51
private def c1273 : Certificate 15 105 := .bad {6,9,14}
private def c1274 : Certificate 15 105 := .bad {6,9,14}
private def c1275 : Certificate 15 105 := .split 14 c1272 c1273 c1274
private def c1276 : Certificate 15 105 := .bad {6,9,14}
private def c1277 : Certificate 15 105 := .leaf 66
private def c1278 : Certificate 15 105 := .bad {6,9,14}
private def c1279 : Certificate 15 105 := .split 14 c1276 c1277 c1278
private def c1280 : Certificate 15 105 := .bad {6,9,14}
private def c1281 : Certificate 15 105 := .bad {6,9,14}
private def c1282 : Certificate 15 105 := .leaf 27
private def c1283 : Certificate 15 105 := .split 14 c1280 c1281 c1282
private def c1284 : Certificate 15 105 := .split 9 c1275 c1279 c1283
private def c1285 : Certificate 15 105 := .bad {1,5,8}
private def c1286 : Certificate 15 105 := .bad {1,5,8}
private def c1287 : Certificate 15 105 := .split 8 c1284 c1285 c1286
private def c1288 : Certificate 15 105 := .bad {0,4,7}
private def c1289 : Certificate 15 105 := .bad {0,4,7}
private def c1290 : Certificate 15 105 := .split 7 c1287 c1288 c1289
private def c1291 : Certificate 15 105 := .bad {3,4,5}
private def c1292 : Certificate 15 105 := .bad {3,4,5}
private def c1293 : Certificate 15 105 := .split 5 c1290 c1291 c1292
private def c1294 : Certificate 15 105 := .bad {3,4,5}
private def c1295 : Certificate 15 105 := .bad {0,4,7}
private def c1296 : Certificate 15 105 := .bad {1,5,8}
private def c1297 : Certificate 15 105 := .bad {3,4,9}
private def c1298 : Certificate 15 105 := .bad {3,4,9}
private def c1299 : Certificate 15 105 := .bad {6,7,14}
private def c1300 : Certificate 15 105 := .bad {6,7,14}
private def c1301 : Certificate 15 105 := .leaf 42
private def c1302 : Certificate 15 105 := .split 14 c1299 c1300 c1301
private def c1303 : Certificate 15 105 := .split 9 c1297 c1298 c1302
private def c1304 : Certificate 15 105 := .bad {1,5,8}
private def c1305 : Certificate 15 105 := .split 8 c1296 c1303 c1304
private def c1306 : Certificate 15 105 := .bad {0,4,7}
private def c1307 : Certificate 15 105 := .split 7 c1295 c1305 c1306
private def c1308 : Certificate 15 105 := .bad {3,4,5}
private def c1309 : Certificate 15 105 := .split 5 c1294 c1307 c1308
private def c1310 : Certificate 15 105 := .bad {3,4,5}
private def c1311 : Certificate 15 105 := .bad {3,4,5}
private def c1312 : Certificate 15 105 := .bad {0,4,7}
private def c1313 : Certificate 15 105 := .bad {0,4,7}
private def c1314 : Certificate 15 105 := .bad {1,5,8}
private def c1315 : Certificate 15 105 := .bad {1,5,8}
private def c1316 : Certificate 15 105 := .bad {3,4,9}
private def c1317 : Certificate 15 105 := .bad {3,4,9}
private def c1318 : Certificate 15 105 := .bad {6,7,14}
private def c1319 : Certificate 15 105 := .bad {6,7,14}
private def c1320 : Certificate 15 105 := .leaf 3
private def c1321 : Certificate 15 105 := .split 14 c1318 c1319 c1320
private def c1322 : Certificate 15 105 := .split 9 c1316 c1317 c1321
private def c1323 : Certificate 15 105 := .split 8 c1314 c1315 c1322
private def c1324 : Certificate 15 105 := .split 7 c1312 c1313 c1323
private def c1325 : Certificate 15 105 := .split 5 c1310 c1311 c1324
private def c1326 : Certificate 15 105 := .split 4 c1293 c1309 c1325
private def c1327 : Certificate 15 105 := .bad {0,3,6}
private def c1328 : Certificate 15 105 := .bad {0,3,6}
private def c1329 : Certificate 15 105 := .split 6 c1326 c1327 c1328
private def c1330 : Certificate 15 105 := .bad {0,3,6}
private def c1331 : Certificate 15 105 := .bad {3,4,5}
private def c1332 : Certificate 15 105 := .bad {3,4,5}
private def c1333 : Certificate 15 105 := .bad {1,5,8}
private def c1334 : Certificate 15 105 := .bad {1,5,8}
private def c1335 : Certificate 15 105 := .bad {3,4,9}
private def c1336 : Certificate 15 105 := .bad {6,7,14}
private def c1337 : Certificate 15 105 := .leaf 61
private def c1338 : Certificate 15 105 := .bad {6,7,14}
private def c1339 : Certificate 15 105 := .split 14 c1336 c1337 c1338
private def c1340 : Certificate 15 105 := .bad {3,4,9}
private def c1341 : Certificate 15 105 := .split 9 c1335 c1339 c1340
private def c1342 : Certificate 15 105 := .split 8 c1333 c1334 c1341
private def c1343 : Certificate 15 105 := .bad {0,4,7}
private def c1344 : Certificate 15 105 := .bad {0,4,7}
private def c1345 : Certificate 15 105 := .split 7 c1342 c1343 c1344
private def c1346 : Certificate 15 105 := .split 5 c1331 c1332 c1345
private def c1347 : Certificate 15 105 := .bad {0,4,7}
private def c1348 : Certificate 15 105 := .leaf 50
private def c1349 : Certificate 15 105 := .bad {6,8,14}
private def c1350 : Certificate 15 105 := .bad {6,8,14}
private def c1351 : Certificate 15 105 := .split 14 c1348 c1349 c1350
private def c1352 : Certificate 15 105 := .bad {1,5,8}
private def c1353 : Certificate 15 105 := .bad {1,5,8}
private def c1354 : Certificate 15 105 := .split 8 c1351 c1352 c1353
private def c1355 : Certificate 15 105 := .bad {1,5,8}
private def c1356 : Certificate 15 105 := .bad {6,8,14}
private def c1357 : Certificate 15 105 := .bad {6,8,14}
private def c1358 : Certificate 15 105 := .leaf 43
private def c1359 : Certificate 15 105 := .split 14 c1356 c1357 c1358
private def c1360 : Certificate 15 105 := .bad {1,5,8}
private def c1361 : Certificate 15 105 := .split 8 c1355 c1359 c1360
private def c1362 : Certificate 15 105 := .bad {1,5,8}
private def c1363 : Certificate 15 105 := .bad {1,5,8}
private def c1364 : Certificate 15 105 := .bad {6,8,14}
private def c1365 : Certificate 15 105 := .leaf 22
private def c1366 : Certificate 15 105 := .bad {6,8,14}
private def c1367 : Certificate 15 105 := .split 14 c1364 c1365 c1366
private def c1368 : Certificate 15 105 := .split 8 c1362 c1363 c1367
private def c1369 : Certificate 15 105 := .split 5 c1354 c1361 c1368
private def c1370 : Certificate 15 105 := .bad {3,4,9}
private def c1371 : Certificate 15 105 := .bad {3,4,9}
private def c1372 : Certificate 15 105 := .split 9 c1369 c1370 c1371
private def c1373 : Certificate 15 105 := .bad {0,4,7}
private def c1374 : Certificate 15 105 := .split 7 c1347 c1372 c1373
private def c1375 : Certificate 15 105 := .bad {3,4,5}
private def c1376 : Certificate 15 105 := .bad {3,4,5}
private def c1377 : Certificate 15 105 := .bad {0,4,7}
private def c1378 : Certificate 15 105 := .bad {0,4,7}
private def c1379 : Certificate 15 105 := .bad {1,5,8}
private def c1380 : Certificate 15 105 := .bad {1,5,8}
private def c1381 : Certificate 15 105 := .bad {3,4,9}
private def c1382 : Certificate 15 105 := .bad {3,4,9}
private def c1383 : Certificate 15 105 := .bad {6,7,14}
private def c1384 : Certificate 15 105 := .leaf 10
private def c1385 : Certificate 15 105 := .bad {6,7,14}
private def c1386 : Certificate 15 105 := .split 14 c1383 c1384 c1385
private def c1387 : Certificate 15 105 := .split 9 c1381 c1382 c1386
private def c1388 : Certificate 15 105 := .split 8 c1379 c1380 c1387
private def c1389 : Certificate 15 105 := .split 7 c1377 c1378 c1388
private def c1390 : Certificate 15 105 := .split 5 c1375 c1376 c1389
private def c1391 : Certificate 15 105 := .split 4 c1346 c1374 c1390
private def c1392 : Certificate 15 105 := .bad {0,3,6}
private def c1393 : Certificate 15 105 := .split 6 c1330 c1391 c1392
private def c1394 : Certificate 15 105 := .bad {0,3,6}
private def c1395 : Certificate 15 105 := .bad {0,3,6}
private def c1396 : Certificate 15 105 := .bad {3,4,5}
private def c1397 : Certificate 15 105 := .bad {1,5,8}
private def c1398 : Certificate 15 105 := .bad {3,4,9}
private def c1399 : Certificate 15 105 := .bad {6,7,14}
private def c1400 : Certificate 15 105 := .leaf 65
private def c1401 : Certificate 15 105 := .bad {6,7,14}
private def c1402 : Certificate 15 105 := .split 14 c1399 c1400 c1401
private def c1403 : Certificate 15 105 := .bad {3,4,9}
private def c1404 : Certificate 15 105 := .split 9 c1398 c1402 c1403
private def c1405 : Certificate 15 105 := .bad {1,5,8}
private def c1406 : Certificate 15 105 := .split 8 c1397 c1404 c1405
private def c1407 : Certificate 15 105 := .bad {0,4,7}
private def c1408 : Certificate 15 105 := .bad {0,4,7}
private def c1409 : Certificate 15 105 := .split 7 c1406 c1407 c1408
private def c1410 : Certificate 15 105 := .bad {3,4,5}
private def c1411 : Certificate 15 105 := .split 5 c1396 c1409 c1410
private def c1412 : Certificate 15 105 := .bad {3,4,5}
private def c1413 : Certificate 15 105 := .bad {0,4,7}
private def c1414 : Certificate 15 105 := .bad {1,5,8}
private def c1415 : Certificate 15 105 := .bad {3,4,9}
private def c1416 : Certificate 15 105 := .bad {6,7,14}
private def c1417 : Certificate 15 105 := .bad {6,7,14}
private def c1418 : Certificate 15 105 := .leaf 44
private def c1419 : Certificate 15 105 := .split 14 c1416 c1417 c1418
private def c1420 : Certificate 15 105 := .bad {3,4,9}
private def c1421 : Certificate 15 105 := .split 9 c1415 c1419 c1420
private def c1422 : Certificate 15 105 := .bad {1,5,8}
private def c1423 : Certificate 15 105 := .split 8 c1414 c1421 c1422
private def c1424 : Certificate 15 105 := .bad {0,4,7}
private def c1425 : Certificate 15 105 := .split 7 c1413 c1423 c1424
private def c1426 : Certificate 15 105 := .bad {3,4,5}
private def c1427 : Certificate 15 105 := .split 5 c1412 c1425 c1426
private def c1428 : Certificate 15 105 := .bad {0,4,7}
private def c1429 : Certificate 15 105 := .bad {0,4,7}
private def c1430 : Certificate 15 105 := .leaf 46
private def c1431 : Certificate 15 105 := .bad {3,5,9}
private def c1432 : Certificate 15 105 := .bad {3,5,9}
private def c1433 : Certificate 15 105 := .split 9 c1430 c1431 c1432
private def c1434 : Certificate 15 105 := .bad {1,5,8}
private def c1435 : Certificate 15 105 := .bad {1,5,8}
private def c1436 : Certificate 15 105 := .split 8 c1433 c1434 c1435
private def c1437 : Certificate 15 105 := .bad {1,5,8}
private def c1438 : Certificate 15 105 := .bad {3,5,9}
private def c1439 : Certificate 15 105 := .leaf 25
private def c1440 : Certificate 15 105 := .bad {3,5,9}
private def c1441 : Certificate 15 105 := .split 9 c1438 c1439 c1440
private def c1442 : Certificate 15 105 := .bad {1,5,8}
private def c1443 : Certificate 15 105 := .split 8 c1437 c1441 c1442
private def c1444 : Certificate 15 105 := .bad {1,5,8}
private def c1445 : Certificate 15 105 := .bad {1,5,8}
private def c1446 : Certificate 15 105 := .bad {3,5,9}
private def c1447 : Certificate 15 105 := .bad {3,5,9}
private def c1448 : Certificate 15 105 := .leaf 7
private def c1449 : Certificate 15 105 := .split 9 c1446 c1447 c1448
private def c1450 : Certificate 15 105 := .split 8 c1444 c1445 c1449
private def c1451 : Certificate 15 105 := .split 5 c1436 c1443 c1450
private def c1452 : Certificate 15 105 := .bad {6,7,14}
private def c1453 : Certificate 15 105 := .bad {6,7,14}
private def c1454 : Certificate 15 105 := .split 14 c1451 c1452 c1453
private def c1455 : Certificate 15 105 := .split 7 c1428 c1429 c1454
private def c1456 : Certificate 15 105 := .split 4 c1411 c1427 c1455
private def c1457 : Certificate 15 105 := .split 6 c1394 c1395 c1456
private def c1458 : Certificate 15 105 := .split 3 c1329 c1393 c1457
private def c1459 : Certificate 15 105 := .bad {1,2,12}
private def c1460 : Certificate 15 105 := .bad {1,2,12}
private def c1461 : Certificate 15 105 := .split 12 c1458 c1459 c1460
private def c1462 : Certificate 15 105 := .bad {0,2,11}
private def c1463 : Certificate 15 105 := .bad {0,2,11}
private def c1464 : Certificate 15 105 := .split 11 c1461 c1462 c1463
private def c1465 : Certificate 15 105 := .split 2 c1228 c1271 c1464
private def c1466 : Certificate 15 105 := .bad {0,1,10}
private def c1467 : Certificate 15 105 := .bad {0,1,10}
private def c1468 : Certificate 15 105 := .split 10 c1465 c1466 c1467
private def c1469 : Certificate 15 105 := .split 1 c1082 c1185 c1468
private def c1470 : Certificate 15 105 := .split 0 c495 c973 c1469

def SixHole13Certificate : Certificate 15 105 := c1470

private def p1470 : Fin 15 → Option (Fin 3) := fun _ => none
private def p495 : Fin 15 → Option (Fin 3) := Function.update p1470 0 (some 0)
private def p282 : Fin 15 → Option (Fin 3) := Function.update p495 1 (some 0)
private def p279 : Fin 15 → Option (Fin 3) := Function.update p282 3 (some 0)
private def p192 : Fin 15 → Option (Fin 3) := Function.update p279 2 (some 0)
private def p189 : Fin 15 → Option (Fin 3) := Function.update p192 4 (some 0)
private def p186 : Fin 15 → Option (Fin 3) := Function.update p189 5 (some 0)
private def p57 : Fin 15 → Option (Fin 3) := Function.update p186 6 (some 0)
private def p54 : Fin 15 → Option (Fin 3) := Function.update p57 10 (some 0)
private def p21 : Fin 15 → Option (Fin 3) := Function.update p54 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked21 : checkCertificateUsing sixRows domain allow p21 c21 = true := by
  decide +kernel

private def p37 : Fin 15 → Option (Fin 3) := Function.update p54 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkCertificateUsing sixRows domain allow p37 c37 = true := by
  decide +kernel

private def p53 : Fin 15 → Option (Fin 3) := Function.update p54 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkCertificateUsing sixRows domain allow p53 c53 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkCertificateUsing sixRows domain allow p54 c54 = true := by
  change (checkCertificateUsing sixRows domain allow p21 c21 && checkCertificateUsing sixRows domain allow p37 c37 && checkCertificateUsing sixRows domain allow p53 c53) = true
  simp only [checked21, checked37, checked53] <;> rfl

private def p55 : Fin 15 → Option (Fin 3) := Function.update p57 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked55 : checkCertificateUsing sixRows domain allow p55 c55 = true := by
  decide +kernel

private def p56 : Fin 15 → Option (Fin 3) := Function.update p57 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkCertificateUsing sixRows domain allow p56 c56 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked57 : checkCertificateUsing sixRows domain allow p57 c57 = true := by
  change (checkCertificateUsing sixRows domain allow p54 c54 && checkCertificateUsing sixRows domain allow p55 c55 && checkCertificateUsing sixRows domain allow p56 c56) = true
  simp only [checked54, checked55, checked56] <;> rfl

private def p121 : Fin 15 → Option (Fin 3) := Function.update p186 6 (some 1)
private def p58 : Fin 15 → Option (Fin 3) := Function.update p121 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked58 : checkCertificateUsing sixRows domain allow p58 c58 = true := by
  decide +kernel

private def p119 : Fin 15 → Option (Fin 3) := Function.update p121 10 (some 1)
private def p74 : Fin 15 → Option (Fin 3) := Function.update p119 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked74 : checkCertificateUsing sixRows domain allow p74 c74 = true := by
  decide +kernel

private def p102 : Fin 15 → Option (Fin 3) := Function.update p119 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked102 : checkCertificateUsing sixRows domain allow p102 c102 = true := by
  decide +kernel

private def p118 : Fin 15 → Option (Fin 3) := Function.update p119 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked118 : checkCertificateUsing sixRows domain allow p118 c118 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked119 : checkCertificateUsing sixRows domain allow p119 c119 = true := by
  change (checkCertificateUsing sixRows domain allow p74 c74 && checkCertificateUsing sixRows domain allow p102 c102 && checkCertificateUsing sixRows domain allow p118 c118) = true
  simp only [checked74, checked102, checked118] <;> rfl

private def p120 : Fin 15 → Option (Fin 3) := Function.update p121 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked120 : checkCertificateUsing sixRows domain allow p120 c120 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked121 : checkCertificateUsing sixRows domain allow p121 c121 = true := by
  change (checkCertificateUsing sixRows domain allow p58 c58 && checkCertificateUsing sixRows domain allow p119 c119 && checkCertificateUsing sixRows domain allow p120 c120) = true
  simp only [checked58, checked119, checked120] <;> rfl

private def p185 : Fin 15 → Option (Fin 3) := Function.update p186 6 (some 2)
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
private def p139 : Fin 15 → Option (Fin 3) := Function.update p184 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked139 : checkCertificateUsing sixRows domain allow p139 c139 = true := by
  decide +kernel

private def p155 : Fin 15 → Option (Fin 3) := Function.update p184 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked155 : checkCertificateUsing sixRows domain allow p155 c155 = true := by
  decide +kernel

private def p183 : Fin 15 → Option (Fin 3) := Function.update p184 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked183 : checkCertificateUsing sixRows domain allow p183 c183 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked184 : checkCertificateUsing sixRows domain allow p184 c184 = true := by
  change (checkCertificateUsing sixRows domain allow p139 c139 && checkCertificateUsing sixRows domain allow p155 c155 && checkCertificateUsing sixRows domain allow p183 c183) = true
  simp only [checked139, checked155, checked183] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked185 : checkCertificateUsing sixRows domain allow p185 c185 = true := by
  change (checkCertificateUsing sixRows domain allow p122 c122 && checkCertificateUsing sixRows domain allow p123 c123 && checkCertificateUsing sixRows domain allow p184 c184) = true
  simp only [checked122, checked123, checked184] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked186 : checkCertificateUsing sixRows domain allow p186 c186 = true := by
  change (checkCertificateUsing sixRows domain allow p57 c57 && checkCertificateUsing sixRows domain allow p121 c121 && checkCertificateUsing sixRows domain allow p185 c185) = true
  simp only [checked57, checked121, checked185] <;> rfl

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

private def p385 : Fin 15 → Option (Fin 3) := Function.update p495 1 (some 1)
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
private def p324 : Fin 15 → Option (Fin 3) := Function.update p381 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked324 : checkCertificateUsing sixRows domain allow p324 c324 = true := by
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
  change (checkCertificateUsing sixRows domain allow p324 c324 && checkCertificateUsing sixRows domain allow p355 c355 && checkCertificateUsing sixRows domain allow p380 c380) = true
  simp only [checked324, checked355, checked380] <;> rfl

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

private def p494 : Fin 15 → Option (Fin 3) := Function.update p495 1 (some 2)
private def p386 : Fin 15 → Option (Fin 3) := Function.update p494 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked386 : checkCertificateUsing sixRows domain allow p386 c386 = true := by
  decide +kernel

private def p387 : Fin 15 → Option (Fin 3) := Function.update p494 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked387 : checkCertificateUsing sixRows domain allow p387 c387 = true := by
  decide +kernel

private def p493 : Fin 15 → Option (Fin 3) := Function.update p494 3 (some 2)
private def p388 : Fin 15 → Option (Fin 3) := Function.update p493 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked388 : checkCertificateUsing sixRows domain allow p388 c388 = true := by
  decide +kernel

private def p389 : Fin 15 → Option (Fin 3) := Function.update p493 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked389 : checkCertificateUsing sixRows domain allow p389 c389 = true := by
  decide +kernel

private def p492 : Fin 15 → Option (Fin 3) := Function.update p493 6 (some 2)
private def p390 : Fin 15 → Option (Fin 3) := Function.update p492 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked390 : checkCertificateUsing sixRows domain allow p390 c390 = true := by
  decide +kernel

private def p391 : Fin 15 → Option (Fin 3) := Function.update p492 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked391 : checkCertificateUsing sixRows domain allow p391 c391 = true := by
  decide +kernel

private def p491 : Fin 15 → Option (Fin 3) := Function.update p492 10 (some 2)
private def p428 : Fin 15 → Option (Fin 3) := Function.update p491 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked428 : checkCertificateUsing sixRows domain allow p428 c428 = true := by
  decide +kernel

private def p453 : Fin 15 → Option (Fin 3) := Function.update p491 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked453 : checkCertificateUsing sixRows domain allow p453 c453 = true := by
  decide +kernel

private def p490 : Fin 15 → Option (Fin 3) := Function.update p491 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked490 : checkCertificateUsing sixRows domain allow p490 c490 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked491 : checkCertificateUsing sixRows domain allow p491 c491 = true := by
  change (checkCertificateUsing sixRows domain allow p428 c428 && checkCertificateUsing sixRows domain allow p453 c453 && checkCertificateUsing sixRows domain allow p490 c490) = true
  simp only [checked428, checked453, checked490] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked492 : checkCertificateUsing sixRows domain allow p492 c492 = true := by
  change (checkCertificateUsing sixRows domain allow p390 c390 && checkCertificateUsing sixRows domain allow p391 c391 && checkCertificateUsing sixRows domain allow p491 c491) = true
  simp only [checked390, checked391, checked491] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked493 : checkCertificateUsing sixRows domain allow p493 c493 = true := by
  change (checkCertificateUsing sixRows domain allow p388 c388 && checkCertificateUsing sixRows domain allow p389 c389 && checkCertificateUsing sixRows domain allow p492 c492) = true
  simp only [checked388, checked389, checked492] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked494 : checkCertificateUsing sixRows domain allow p494 c494 = true := by
  change (checkCertificateUsing sixRows domain allow p386 c386 && checkCertificateUsing sixRows domain allow p387 c387 && checkCertificateUsing sixRows domain allow p493 c493) = true
  simp only [checked386, checked387, checked493] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked495 : checkCertificateUsing sixRows domain allow p495 c495 = true := by
  change (checkCertificateUsing sixRows domain allow p282 c282 && checkCertificateUsing sixRows domain allow p385 c385 && checkCertificateUsing sixRows domain allow p494 c494) = true
  simp only [checked282, checked385, checked494] <;> rfl

private def p973 : Fin 15 → Option (Fin 3) := Function.update p1470 0 (some 1)
private def p598 : Fin 15 → Option (Fin 3) := Function.update p973 1 (some 0)
private def p496 : Fin 15 → Option (Fin 3) := Function.update p598 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked496 : checkCertificateUsing sixRows domain allow p496 c496 = true := by
  decide +kernel

private def p497 : Fin 15 → Option (Fin 3) := Function.update p598 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked497 : checkCertificateUsing sixRows domain allow p497 c497 = true := by
  decide +kernel

private def p597 : Fin 15 → Option (Fin 3) := Function.update p598 3 (some 2)
private def p498 : Fin 15 → Option (Fin 3) := Function.update p597 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked498 : checkCertificateUsing sixRows domain allow p498 c498 = true := by
  decide +kernel

private def p595 : Fin 15 → Option (Fin 3) := Function.update p597 6 (some 1)
private def p499 : Fin 15 → Option (Fin 3) := Function.update p595 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked499 : checkCertificateUsing sixRows domain allow p499 c499 = true := by
  decide +kernel

private def p593 : Fin 15 → Option (Fin 3) := Function.update p595 10 (some 1)
private def p536 : Fin 15 → Option (Fin 3) := Function.update p593 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked536 : checkCertificateUsing sixRows domain allow p536 c536 = true := by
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
  change (checkCertificateUsing sixRows domain allow p536 c536 && checkCertificateUsing sixRows domain allow p567 c567 && checkCertificateUsing sixRows domain allow p592 c592) = true
  simp only [checked536, checked567, checked592] <;> rfl

private def p594 : Fin 15 → Option (Fin 3) := Function.update p595 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked594 : checkCertificateUsing sixRows domain allow p594 c594 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked595 : checkCertificateUsing sixRows domain allow p595 c595 = true := by
  change (checkCertificateUsing sixRows domain allow p499 c499 && checkCertificateUsing sixRows domain allow p593 c593 && checkCertificateUsing sixRows domain allow p594 c594) = true
  simp only [checked499, checked593, checked594] <;> rfl

private def p596 : Fin 15 → Option (Fin 3) := Function.update p597 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked596 : checkCertificateUsing sixRows domain allow p596 c596 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked597 : checkCertificateUsing sixRows domain allow p597 c597 = true := by
  change (checkCertificateUsing sixRows domain allow p498 c498 && checkCertificateUsing sixRows domain allow p595 c595 && checkCertificateUsing sixRows domain allow p596 c596) = true
  simp only [checked498, checked595, checked596] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked598 : checkCertificateUsing sixRows domain allow p598 c598 = true := by
  change (checkCertificateUsing sixRows domain allow p496 c496 && checkCertificateUsing sixRows domain allow p497 c497 && checkCertificateUsing sixRows domain allow p597 c597) = true
  simp only [checked496, checked497, checked597] <;> rfl

private def p869 : Fin 15 → Option (Fin 3) := Function.update p973 1 (some 1)
private def p866 : Fin 15 → Option (Fin 3) := Function.update p869 6 (some 0)
private def p635 : Fin 15 → Option (Fin 3) := Function.update p866 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked635 : checkCertificateUsing sixRows domain allow p635 c635 = true := by
  decide +kernel

private def p828 : Fin 15 → Option (Fin 3) := Function.update p866 2 (some 1)
private def p825 : Fin 15 → Option (Fin 3) := Function.update p828 7 (some 0)
private def p822 : Fin 15 → Option (Fin 3) := Function.update p825 8 (some 0)
private def p693 : Fin 15 → Option (Fin 3) := Function.update p822 3 (some 0)
private def p690 : Fin 15 → Option (Fin 3) := Function.update p693 10 (some 0)
private def p657 : Fin 15 → Option (Fin 3) := Function.update p690 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked657 : checkCertificateUsing sixRows domain allow p657 c657 = true := by
  decide +kernel

private def p673 : Fin 15 → Option (Fin 3) := Function.update p690 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked673 : checkCertificateUsing sixRows domain allow p673 c673 = true := by
  decide +kernel

private def p689 : Fin 15 → Option (Fin 3) := Function.update p690 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked689 : checkCertificateUsing sixRows domain allow p689 c689 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked690 : checkCertificateUsing sixRows domain allow p690 c690 = true := by
  change (checkCertificateUsing sixRows domain allow p657 c657 && checkCertificateUsing sixRows domain allow p673 c673 && checkCertificateUsing sixRows domain allow p689 c689) = true
  simp only [checked657, checked673, checked689] <;> rfl

private def p691 : Fin 15 → Option (Fin 3) := Function.update p693 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked691 : checkCertificateUsing sixRows domain allow p691 c691 = true := by
  decide +kernel

private def p692 : Fin 15 → Option (Fin 3) := Function.update p693 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked692 : checkCertificateUsing sixRows domain allow p692 c692 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked693 : checkCertificateUsing sixRows domain allow p693 c693 = true := by
  change (checkCertificateUsing sixRows domain allow p690 c690 && checkCertificateUsing sixRows domain allow p691 c691 && checkCertificateUsing sixRows domain allow p692 c692) = true
  simp only [checked690, checked691, checked692] <;> rfl

private def p751 : Fin 15 → Option (Fin 3) := Function.update p822 3 (some 1)
private def p694 : Fin 15 → Option (Fin 3) := Function.update p751 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked694 : checkCertificateUsing sixRows domain allow p694 c694 = true := by
  decide +kernel

private def p695 : Fin 15 → Option (Fin 3) := Function.update p751 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked695 : checkCertificateUsing sixRows domain allow p695 c695 = true := by
  decide +kernel

private def p750 : Fin 15 → Option (Fin 3) := Function.update p751 10 (some 2)
private def p711 : Fin 15 → Option (Fin 3) := Function.update p750 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked711 : checkCertificateUsing sixRows domain allow p711 c711 = true := by
  decide +kernel

private def p733 : Fin 15 → Option (Fin 3) := Function.update p750 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked733 : checkCertificateUsing sixRows domain allow p733 c733 = true := by
  decide +kernel

private def p749 : Fin 15 → Option (Fin 3) := Function.update p750 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked749 : checkCertificateUsing sixRows domain allow p749 c749 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked750 : checkCertificateUsing sixRows domain allow p750 c750 = true := by
  change (checkCertificateUsing sixRows domain allow p711 c711 && checkCertificateUsing sixRows domain allow p733 c733 && checkCertificateUsing sixRows domain allow p749 c749) = true
  simp only [checked711, checked733, checked749] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked751 : checkCertificateUsing sixRows domain allow p751 c751 = true := by
  change (checkCertificateUsing sixRows domain allow p694 c694 && checkCertificateUsing sixRows domain allow p695 c695 && checkCertificateUsing sixRows domain allow p750 c750) = true
  simp only [checked694, checked695, checked750] <;> rfl

private def p821 : Fin 15 → Option (Fin 3) := Function.update p822 3 (some 2)
private def p752 : Fin 15 → Option (Fin 3) := Function.update p821 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked752 : checkCertificateUsing sixRows domain allow p752 c752 = true := by
  decide +kernel

private def p819 : Fin 15 → Option (Fin 3) := Function.update p821 10 (some 1)
private def p768 : Fin 15 → Option (Fin 3) := Function.update p819 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked768 : checkCertificateUsing sixRows domain allow p768 c768 = true := by
  decide +kernel

private def p784 : Fin 15 → Option (Fin 3) := Function.update p819 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked784 : checkCertificateUsing sixRows domain allow p784 c784 = true := by
  decide +kernel

private def p818 : Fin 15 → Option (Fin 3) := Function.update p819 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked818 : checkCertificateUsing sixRows domain allow p818 c818 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked819 : checkCertificateUsing sixRows domain allow p819 c819 = true := by
  change (checkCertificateUsing sixRows domain allow p768 c768 && checkCertificateUsing sixRows domain allow p784 c784 && checkCertificateUsing sixRows domain allow p818 c818) = true
  simp only [checked768, checked784, checked818] <;> rfl

private def p820 : Fin 15 → Option (Fin 3) := Function.update p821 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked820 : checkCertificateUsing sixRows domain allow p820 c820 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked821 : checkCertificateUsing sixRows domain allow p821 c821 = true := by
  change (checkCertificateUsing sixRows domain allow p752 c752 && checkCertificateUsing sixRows domain allow p819 c819 && checkCertificateUsing sixRows domain allow p820 c820) = true
  simp only [checked752, checked819, checked820] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked822 : checkCertificateUsing sixRows domain allow p822 c822 = true := by
  change (checkCertificateUsing sixRows domain allow p693 c693 && checkCertificateUsing sixRows domain allow p751 c751 && checkCertificateUsing sixRows domain allow p821 c821) = true
  simp only [checked693, checked751, checked821] <;> rfl

private def p823 : Fin 15 → Option (Fin 3) := Function.update p825 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked823 : checkCertificateUsing sixRows domain allow p823 c823 = true := by
  decide +kernel

private def p824 : Fin 15 → Option (Fin 3) := Function.update p825 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked824 : checkCertificateUsing sixRows domain allow p824 c824 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked825 : checkCertificateUsing sixRows domain allow p825 c825 = true := by
  change (checkCertificateUsing sixRows domain allow p822 c822 && checkCertificateUsing sixRows domain allow p823 c823 && checkCertificateUsing sixRows domain allow p824 c824) = true
  simp only [checked822, checked823, checked824] <;> rfl

private def p826 : Fin 15 → Option (Fin 3) := Function.update p828 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked826 : checkCertificateUsing sixRows domain allow p826 c826 = true := by
  decide +kernel

private def p827 : Fin 15 → Option (Fin 3) := Function.update p828 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked827 : checkCertificateUsing sixRows domain allow p827 c827 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked828 : checkCertificateUsing sixRows domain allow p828 c828 = true := by
  change (checkCertificateUsing sixRows domain allow p825 c825 && checkCertificateUsing sixRows domain allow p826 c826 && checkCertificateUsing sixRows domain allow p827 c827) = true
  simp only [checked825, checked826, checked827] <;> rfl

private def p865 : Fin 15 → Option (Fin 3) := Function.update p866 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked865 : checkCertificateUsing sixRows domain allow p865 c865 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked866 : checkCertificateUsing sixRows domain allow p866 c866 = true := by
  change (checkCertificateUsing sixRows domain allow p635 c635 && checkCertificateUsing sixRows domain allow p828 c828 && checkCertificateUsing sixRows domain allow p865 c865) = true
  simp only [checked635, checked828, checked865] <;> rfl

private def p867 : Fin 15 → Option (Fin 3) := Function.update p869 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked867 : checkCertificateUsing sixRows domain allow p867 c867 = true := by
  decide +kernel

private def p868 : Fin 15 → Option (Fin 3) := Function.update p869 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked868 : checkCertificateUsing sixRows domain allow p868 c868 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked869 : checkCertificateUsing sixRows domain allow p869 c869 = true := by
  change (checkCertificateUsing sixRows domain allow p866 c866 && checkCertificateUsing sixRows domain allow p867 c867 && checkCertificateUsing sixRows domain allow p868 c868) = true
  simp only [checked866, checked867, checked868] <;> rfl

private def p972 : Fin 15 → Option (Fin 3) := Function.update p973 1 (some 2)
private def p870 : Fin 15 → Option (Fin 3) := Function.update p972 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked870 : checkCertificateUsing sixRows domain allow p870 c870 = true := by
  decide +kernel

private def p871 : Fin 15 → Option (Fin 3) := Function.update p972 3 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked871 : checkCertificateUsing sixRows domain allow p871 c871 = true := by
  decide +kernel

private def p971 : Fin 15 → Option (Fin 3) := Function.update p972 3 (some 2)
private def p872 : Fin 15 → Option (Fin 3) := Function.update p971 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked872 : checkCertificateUsing sixRows domain allow p872 c872 = true := by
  decide +kernel

private def p873 : Fin 15 → Option (Fin 3) := Function.update p971 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked873 : checkCertificateUsing sixRows domain allow p873 c873 = true := by
  decide +kernel

private def p970 : Fin 15 → Option (Fin 3) := Function.update p971 6 (some 2)
private def p874 : Fin 15 → Option (Fin 3) := Function.update p970 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked874 : checkCertificateUsing sixRows domain allow p874 c874 = true := by
  decide +kernel

private def p968 : Fin 15 → Option (Fin 3) := Function.update p970 10 (some 1)
private def p899 : Fin 15 → Option (Fin 3) := Function.update p968 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked899 : checkCertificateUsing sixRows domain allow p899 c899 = true := by
  decide +kernel

private def p930 : Fin 15 → Option (Fin 3) := Function.update p968 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked930 : checkCertificateUsing sixRows domain allow p930 c930 = true := by
  decide +kernel

private def p967 : Fin 15 → Option (Fin 3) := Function.update p968 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked967 : checkCertificateUsing sixRows domain allow p967 c967 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked968 : checkCertificateUsing sixRows domain allow p968 c968 = true := by
  change (checkCertificateUsing sixRows domain allow p899 c899 && checkCertificateUsing sixRows domain allow p930 c930 && checkCertificateUsing sixRows domain allow p967 c967) = true
  simp only [checked899, checked930, checked967] <;> rfl

private def p969 : Fin 15 → Option (Fin 3) := Function.update p970 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked969 : checkCertificateUsing sixRows domain allow p969 c969 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked970 : checkCertificateUsing sixRows domain allow p970 c970 = true := by
  change (checkCertificateUsing sixRows domain allow p874 c874 && checkCertificateUsing sixRows domain allow p968 c968 && checkCertificateUsing sixRows domain allow p969 c969) = true
  simp only [checked874, checked968, checked969] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked971 : checkCertificateUsing sixRows domain allow p971 c971 = true := by
  change (checkCertificateUsing sixRows domain allow p872 c872 && checkCertificateUsing sixRows domain allow p873 c873 && checkCertificateUsing sixRows domain allow p970 c970) = true
  simp only [checked872, checked873, checked970] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked972 : checkCertificateUsing sixRows domain allow p972 c972 = true := by
  change (checkCertificateUsing sixRows domain allow p870 c870 && checkCertificateUsing sixRows domain allow p871 c871 && checkCertificateUsing sixRows domain allow p971 c971) = true
  simp only [checked870, checked871, checked971] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked973 : checkCertificateUsing sixRows domain allow p973 c973 = true := by
  change (checkCertificateUsing sixRows domain allow p598 c598 && checkCertificateUsing sixRows domain allow p869 c869 && checkCertificateUsing sixRows domain allow p972 c972) = true
  simp only [checked598, checked869, checked972] <;> rfl

private def p1469 : Fin 15 → Option (Fin 3) := Function.update p1470 0 (some 2)
private def p1082 : Fin 15 → Option (Fin 3) := Function.update p1469 1 (some 0)
private def p974 : Fin 15 → Option (Fin 3) := Function.update p1082 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked974 : checkCertificateUsing sixRows domain allow p974 c974 = true := by
  decide +kernel

private def p1080 : Fin 15 → Option (Fin 3) := Function.update p1082 3 (some 1)
private def p975 : Fin 15 → Option (Fin 3) := Function.update p1080 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked975 : checkCertificateUsing sixRows domain allow p975 c975 = true := by
  decide +kernel

private def p1078 : Fin 15 → Option (Fin 3) := Function.update p1080 6 (some 1)
private def p976 : Fin 15 → Option (Fin 3) := Function.update p1078 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked976 : checkCertificateUsing sixRows domain allow p976 c976 = true := by
  decide +kernel

private def p1076 : Fin 15 → Option (Fin 3) := Function.update p1078 10 (some 1)
private def p1013 : Fin 15 → Option (Fin 3) := Function.update p1076 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1013 : checkCertificateUsing sixRows domain allow p1013 c1013 = true := by
  decide +kernel

private def p1038 : Fin 15 → Option (Fin 3) := Function.update p1076 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1038 : checkCertificateUsing sixRows domain allow p1038 c1038 = true := by
  decide +kernel

private def p1075 : Fin 15 → Option (Fin 3) := Function.update p1076 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1075 : checkCertificateUsing sixRows domain allow p1075 c1075 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1076 : checkCertificateUsing sixRows domain allow p1076 c1076 = true := by
  change (checkCertificateUsing sixRows domain allow p1013 c1013 && checkCertificateUsing sixRows domain allow p1038 c1038 && checkCertificateUsing sixRows domain allow p1075 c1075) = true
  simp only [checked1013, checked1038, checked1075] <;> rfl

private def p1077 : Fin 15 → Option (Fin 3) := Function.update p1078 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1077 : checkCertificateUsing sixRows domain allow p1077 c1077 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1078 : checkCertificateUsing sixRows domain allow p1078 c1078 = true := by
  change (checkCertificateUsing sixRows domain allow p976 c976 && checkCertificateUsing sixRows domain allow p1076 c1076 && checkCertificateUsing sixRows domain allow p1077 c1077) = true
  simp only [checked976, checked1076, checked1077] <;> rfl

private def p1079 : Fin 15 → Option (Fin 3) := Function.update p1080 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1079 : checkCertificateUsing sixRows domain allow p1079 c1079 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1080 : checkCertificateUsing sixRows domain allow p1080 c1080 = true := by
  change (checkCertificateUsing sixRows domain allow p975 c975 && checkCertificateUsing sixRows domain allow p1078 c1078 && checkCertificateUsing sixRows domain allow p1079 c1079) = true
  simp only [checked975, checked1078, checked1079] <;> rfl

private def p1081 : Fin 15 → Option (Fin 3) := Function.update p1082 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1081 : checkCertificateUsing sixRows domain allow p1081 c1081 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1082 : checkCertificateUsing sixRows domain allow p1082 c1082 = true := by
  change (checkCertificateUsing sixRows domain allow p974 c974 && checkCertificateUsing sixRows domain allow p1080 c1080 && checkCertificateUsing sixRows domain allow p1081 c1081) = true
  simp only [checked974, checked1080, checked1081] <;> rfl

private def p1185 : Fin 15 → Option (Fin 3) := Function.update p1469 1 (some 1)
private def p1083 : Fin 15 → Option (Fin 3) := Function.update p1185 3 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1083 : checkCertificateUsing sixRows domain allow p1083 c1083 = true := by
  decide +kernel

private def p1183 : Fin 15 → Option (Fin 3) := Function.update p1185 3 (some 1)
private def p1084 : Fin 15 → Option (Fin 3) := Function.update p1183 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1084 : checkCertificateUsing sixRows domain allow p1084 c1084 = true := by
  decide +kernel

private def p1181 : Fin 15 → Option (Fin 3) := Function.update p1183 6 (some 1)
private def p1085 : Fin 15 → Option (Fin 3) := Function.update p1181 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1085 : checkCertificateUsing sixRows domain allow p1085 c1085 = true := by
  decide +kernel

private def p1086 : Fin 15 → Option (Fin 3) := Function.update p1181 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1086 : checkCertificateUsing sixRows domain allow p1086 c1086 = true := by
  decide +kernel

private def p1180 : Fin 15 → Option (Fin 3) := Function.update p1181 10 (some 2)
private def p1111 : Fin 15 → Option (Fin 3) := Function.update p1180 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1111 : checkCertificateUsing sixRows domain allow p1111 c1111 = true := by
  decide +kernel

private def p1142 : Fin 15 → Option (Fin 3) := Function.update p1180 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1142 : checkCertificateUsing sixRows domain allow p1142 c1142 = true := by
  decide +kernel

private def p1179 : Fin 15 → Option (Fin 3) := Function.update p1180 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1179 : checkCertificateUsing sixRows domain allow p1179 c1179 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1180 : checkCertificateUsing sixRows domain allow p1180 c1180 = true := by
  change (checkCertificateUsing sixRows domain allow p1111 c1111 && checkCertificateUsing sixRows domain allow p1142 c1142 && checkCertificateUsing sixRows domain allow p1179 c1179) = true
  simp only [checked1111, checked1142, checked1179] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1181 : checkCertificateUsing sixRows domain allow p1181 c1181 = true := by
  change (checkCertificateUsing sixRows domain allow p1085 c1085 && checkCertificateUsing sixRows domain allow p1086 c1086 && checkCertificateUsing sixRows domain allow p1180 c1180) = true
  simp only [checked1085, checked1086, checked1180] <;> rfl

private def p1182 : Fin 15 → Option (Fin 3) := Function.update p1183 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1182 : checkCertificateUsing sixRows domain allow p1182 c1182 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1183 : checkCertificateUsing sixRows domain allow p1183 c1183 = true := by
  change (checkCertificateUsing sixRows domain allow p1084 c1084 && checkCertificateUsing sixRows domain allow p1181 c1181 && checkCertificateUsing sixRows domain allow p1182 c1182) = true
  simp only [checked1084, checked1181, checked1182] <;> rfl

private def p1184 : Fin 15 → Option (Fin 3) := Function.update p1185 3 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1184 : checkCertificateUsing sixRows domain allow p1184 c1184 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1185 : checkCertificateUsing sixRows domain allow p1185 c1185 = true := by
  change (checkCertificateUsing sixRows domain allow p1083 c1083 && checkCertificateUsing sixRows domain allow p1183 c1183 && checkCertificateUsing sixRows domain allow p1184 c1184) = true
  simp only [checked1083, checked1183, checked1184] <;> rfl

private def p1468 : Fin 15 → Option (Fin 3) := Function.update p1469 1 (some 2)
private def p1465 : Fin 15 → Option (Fin 3) := Function.update p1468 10 (some 0)
private def p1228 : Fin 15 → Option (Fin 3) := Function.update p1465 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1228 : checkCertificateUsing sixRows domain allow p1228 c1228 = true := by
  decide +kernel

private def p1271 : Fin 15 → Option (Fin 3) := Function.update p1465 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1271 : checkCertificateUsing sixRows domain allow p1271 c1271 = true := by
  decide +kernel

private def p1464 : Fin 15 → Option (Fin 3) := Function.update p1465 2 (some 2)
private def p1461 : Fin 15 → Option (Fin 3) := Function.update p1464 11 (some 0)
private def p1458 : Fin 15 → Option (Fin 3) := Function.update p1461 12 (some 0)
private def p1329 : Fin 15 → Option (Fin 3) := Function.update p1458 3 (some 0)
private def p1326 : Fin 15 → Option (Fin 3) := Function.update p1329 6 (some 0)
private def p1293 : Fin 15 → Option (Fin 3) := Function.update p1326 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1293 : checkCertificateUsing sixRows domain allow p1293 c1293 = true := by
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
  change (checkCertificateUsing sixRows domain allow p1293 c1293 && checkCertificateUsing sixRows domain allow p1309 c1309 && checkCertificateUsing sixRows domain allow p1325 c1325) = true
  simp only [checked1293, checked1309, checked1325] <;> rfl

private def p1327 : Fin 15 → Option (Fin 3) := Function.update p1329 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1327 : checkCertificateUsing sixRows domain allow p1327 c1327 = true := by
  decide +kernel

private def p1328 : Fin 15 → Option (Fin 3) := Function.update p1329 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1328 : checkCertificateUsing sixRows domain allow p1328 c1328 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1329 : checkCertificateUsing sixRows domain allow p1329 c1329 = true := by
  change (checkCertificateUsing sixRows domain allow p1326 c1326 && checkCertificateUsing sixRows domain allow p1327 c1327 && checkCertificateUsing sixRows domain allow p1328 c1328) = true
  simp only [checked1326, checked1327, checked1328] <;> rfl

private def p1393 : Fin 15 → Option (Fin 3) := Function.update p1458 3 (some 1)
private def p1330 : Fin 15 → Option (Fin 3) := Function.update p1393 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1330 : checkCertificateUsing sixRows domain allow p1330 c1330 = true := by
  decide +kernel

private def p1391 : Fin 15 → Option (Fin 3) := Function.update p1393 6 (some 1)
private def p1346 : Fin 15 → Option (Fin 3) := Function.update p1391 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1346 : checkCertificateUsing sixRows domain allow p1346 c1346 = true := by
  decide +kernel

private def p1374 : Fin 15 → Option (Fin 3) := Function.update p1391 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1374 : checkCertificateUsing sixRows domain allow p1374 c1374 = true := by
  decide +kernel

private def p1390 : Fin 15 → Option (Fin 3) := Function.update p1391 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1390 : checkCertificateUsing sixRows domain allow p1390 c1390 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1391 : checkCertificateUsing sixRows domain allow p1391 c1391 = true := by
  change (checkCertificateUsing sixRows domain allow p1346 c1346 && checkCertificateUsing sixRows domain allow p1374 c1374 && checkCertificateUsing sixRows domain allow p1390 c1390) = true
  simp only [checked1346, checked1374, checked1390] <;> rfl

private def p1392 : Fin 15 → Option (Fin 3) := Function.update p1393 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1392 : checkCertificateUsing sixRows domain allow p1392 c1392 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1393 : checkCertificateUsing sixRows domain allow p1393 c1393 = true := by
  change (checkCertificateUsing sixRows domain allow p1330 c1330 && checkCertificateUsing sixRows domain allow p1391 c1391 && checkCertificateUsing sixRows domain allow p1392 c1392) = true
  simp only [checked1330, checked1391, checked1392] <;> rfl

private def p1457 : Fin 15 → Option (Fin 3) := Function.update p1458 3 (some 2)
private def p1394 : Fin 15 → Option (Fin 3) := Function.update p1457 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1394 : checkCertificateUsing sixRows domain allow p1394 c1394 = true := by
  decide +kernel

private def p1395 : Fin 15 → Option (Fin 3) := Function.update p1457 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1395 : checkCertificateUsing sixRows domain allow p1395 c1395 = true := by
  decide +kernel

private def p1456 : Fin 15 → Option (Fin 3) := Function.update p1457 6 (some 2)
private def p1411 : Fin 15 → Option (Fin 3) := Function.update p1456 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1411 : checkCertificateUsing sixRows domain allow p1411 c1411 = true := by
  decide +kernel

private def p1427 : Fin 15 → Option (Fin 3) := Function.update p1456 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1427 : checkCertificateUsing sixRows domain allow p1427 c1427 = true := by
  decide +kernel

private def p1455 : Fin 15 → Option (Fin 3) := Function.update p1456 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1455 : checkCertificateUsing sixRows domain allow p1455 c1455 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1456 : checkCertificateUsing sixRows domain allow p1456 c1456 = true := by
  change (checkCertificateUsing sixRows domain allow p1411 c1411 && checkCertificateUsing sixRows domain allow p1427 c1427 && checkCertificateUsing sixRows domain allow p1455 c1455) = true
  simp only [checked1411, checked1427, checked1455] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1457 : checkCertificateUsing sixRows domain allow p1457 c1457 = true := by
  change (checkCertificateUsing sixRows domain allow p1394 c1394 && checkCertificateUsing sixRows domain allow p1395 c1395 && checkCertificateUsing sixRows domain allow p1456 c1456) = true
  simp only [checked1394, checked1395, checked1456] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1458 : checkCertificateUsing sixRows domain allow p1458 c1458 = true := by
  change (checkCertificateUsing sixRows domain allow p1329 c1329 && checkCertificateUsing sixRows domain allow p1393 c1393 && checkCertificateUsing sixRows domain allow p1457 c1457) = true
  simp only [checked1329, checked1393, checked1457] <;> rfl

private def p1459 : Fin 15 → Option (Fin 3) := Function.update p1461 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1459 : checkCertificateUsing sixRows domain allow p1459 c1459 = true := by
  decide +kernel

private def p1460 : Fin 15 → Option (Fin 3) := Function.update p1461 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1460 : checkCertificateUsing sixRows domain allow p1460 c1460 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1461 : checkCertificateUsing sixRows domain allow p1461 c1461 = true := by
  change (checkCertificateUsing sixRows domain allow p1458 c1458 && checkCertificateUsing sixRows domain allow p1459 c1459 && checkCertificateUsing sixRows domain allow p1460 c1460) = true
  simp only [checked1458, checked1459, checked1460] <;> rfl

private def p1462 : Fin 15 → Option (Fin 3) := Function.update p1464 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1462 : checkCertificateUsing sixRows domain allow p1462 c1462 = true := by
  decide +kernel

private def p1463 : Fin 15 → Option (Fin 3) := Function.update p1464 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1463 : checkCertificateUsing sixRows domain allow p1463 c1463 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1464 : checkCertificateUsing sixRows domain allow p1464 c1464 = true := by
  change (checkCertificateUsing sixRows domain allow p1461 c1461 && checkCertificateUsing sixRows domain allow p1462 c1462 && checkCertificateUsing sixRows domain allow p1463 c1463) = true
  simp only [checked1461, checked1462, checked1463] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1465 : checkCertificateUsing sixRows domain allow p1465 c1465 = true := by
  change (checkCertificateUsing sixRows domain allow p1228 c1228 && checkCertificateUsing sixRows domain allow p1271 c1271 && checkCertificateUsing sixRows domain allow p1464 c1464) = true
  simp only [checked1228, checked1271, checked1464] <;> rfl

private def p1466 : Fin 15 → Option (Fin 3) := Function.update p1468 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1466 : checkCertificateUsing sixRows domain allow p1466 c1466 = true := by
  decide +kernel

private def p1467 : Fin 15 → Option (Fin 3) := Function.update p1468 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1467 : checkCertificateUsing sixRows domain allow p1467 c1467 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1468 : checkCertificateUsing sixRows domain allow p1468 c1468 = true := by
  change (checkCertificateUsing sixRows domain allow p1465 c1465 && checkCertificateUsing sixRows domain allow p1466 c1466 && checkCertificateUsing sixRows domain allow p1467 c1467) = true
  simp only [checked1465, checked1466, checked1467] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1469 : checkCertificateUsing sixRows domain allow p1469 c1469 = true := by
  change (checkCertificateUsing sixRows domain allow p1082 c1082 && checkCertificateUsing sixRows domain allow p1185 c1185 && checkCertificateUsing sixRows domain allow p1468 c1468) = true
  simp only [checked1082, checked1185, checked1468] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1470 : checkCertificateUsing sixRows domain allow p1470 c1470 = true := by
  change (checkCertificateUsing sixRows domain allow p495 c495 && checkCertificateUsing sixRows domain allow p973 c973 && checkCertificateUsing sixRows domain allow p1469 c1469) = true
  simp only [checked495, checked973, checked1469] <;> rfl

theorem SixHole13_checked :
    checkCertificate sixRows {0,1,2,3,4,5,6,7,8,9,10,11,12,14} SixHole13Constraints
      (fun _ => none) SixHole13Certificate = true := by
  rw [SixHole13Constraints, checkCertificate_triples]
  exact checked1470

end LinearQuartets
