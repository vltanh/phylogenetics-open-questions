module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,3,4,6,7,9,10,11,13,14}
@[expose] def SixAnchor3Constraints : Finset (Finset (Fin 15)) := triples ({0,3,4,6,7,9,10,11,13,14} : Finset (Fin 15))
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
private def c22 : Certificate 15 105 := .bad {0,7,11}
private def c23 : Certificate 15 105 := .bad {0,7,11}
private def c24 : Certificate 15 105 := .split 11 c21 c22 c23
private def c25 : Certificate 15 105 := .bad {6,7,9}
private def c26 : Certificate 15 105 := .bad {6,7,9}
private def c27 : Certificate 15 105 := .bad {0,7,11}
private def c28 : Certificate 15 105 := .bad {3,9,13}
private def c29 : Certificate 15 105 := .bad {3,9,13}
private def c30 : Certificate 15 105 := .bad {6,7,14}
private def c31 : Certificate 15 105 := .bad {6,7,14}
private def c32 : Certificate 15 105 := .leaf 78
private def c33 : Certificate 15 105 := .split 14 c30 c31 c32
private def c34 : Certificate 15 105 := .split 13 c28 c29 c33
private def c35 : Certificate 15 105 := .bad {0,7,11}
private def c36 : Certificate 15 105 := .split 11 c27 c34 c35
private def c37 : Certificate 15 105 := .split 9 c25 c26 c36
private def c38 : Certificate 15 105 := .bad {6,7,9}
private def c39 : Certificate 15 105 := .bad {6,7,9}
private def c40 : Certificate 15 105 := .bad {0,7,11}
private def c41 : Certificate 15 105 := .bad {0,7,11}
private def c42 : Certificate 15 105 := .bad {3,9,13}
private def c43 : Certificate 15 105 := .bad {3,9,13}
private def c44 : Certificate 15 105 := .bad {6,7,14}
private def c45 : Certificate 15 105 := .bad {6,7,14}
private def c46 : Certificate 15 105 := .leaf 15
private def c47 : Certificate 15 105 := .split 14 c44 c45 c46
private def c48 : Certificate 15 105 := .split 13 c42 c43 c47
private def c49 : Certificate 15 105 := .split 11 c40 c41 c48
private def c50 : Certificate 15 105 := .split 9 c38 c39 c49
private def c51 : Certificate 15 105 := .split 7 c24 c37 c50
private def c52 : Certificate 15 105 := .bad {0,6,10}
private def c53 : Certificate 15 105 := .bad {0,6,10}
private def c54 : Certificate 15 105 := .split 10 c51 c52 c53
private def c55 : Certificate 15 105 := .bad {0,6,10}
private def c56 : Certificate 15 105 := .bad {6,7,9}
private def c57 : Certificate 15 105 := .bad {3,9,13}
private def c58 : Certificate 15 105 := .bad {6,7,14}
private def c59 : Certificate 15 105 := .leaf 63
private def c60 : Certificate 15 105 := .bad {6,7,14}
private def c61 : Certificate 15 105 := .split 14 c58 c59 c60
private def c62 : Certificate 15 105 := .bad {3,9,13}
private def c63 : Certificate 15 105 := .split 13 c57 c61 c62
private def c64 : Certificate 15 105 := .bad {0,7,11}
private def c65 : Certificate 15 105 := .bad {0,7,11}
private def c66 : Certificate 15 105 := .split 11 c63 c64 c65
private def c67 : Certificate 15 105 := .bad {6,7,9}
private def c68 : Certificate 15 105 := .split 9 c56 c66 c67
private def c69 : Certificate 15 105 := .bad {0,7,11}
private def c70 : Certificate 15 105 := .leaf 55
private def c71 : Certificate 15 105 := .leaf 31
private def c72 : Certificate 15 105 := .leaf 82
private def c73 : Certificate 15 105 := .split 14 c70 c71 c72
private def c74 : Certificate 15 105 := .bad {3,9,13}
private def c75 : Certificate 15 105 := .bad {3,9,13}
private def c76 : Certificate 15 105 := .split 13 c73 c74 c75
private def c77 : Certificate 15 105 := .bad {0,7,11}
private def c78 : Certificate 15 105 := .split 11 c69 c76 c77
private def c79 : Certificate 15 105 := .bad {6,7,9}
private def c80 : Certificate 15 105 := .bad {6,7,9}
private def c81 : Certificate 15 105 := .split 9 c78 c79 c80
private def c82 : Certificate 15 105 := .bad {6,7,9}
private def c83 : Certificate 15 105 := .bad {6,7,9}
private def c84 : Certificate 15 105 := .bad {0,7,11}
private def c85 : Certificate 15 105 := .bad {0,7,11}
private def c86 : Certificate 15 105 := .bad {3,9,13}
private def c87 : Certificate 15 105 := .bad {3,9,13}
private def c88 : Certificate 15 105 := .bad {6,7,14}
private def c89 : Certificate 15 105 := .leaf 17
private def c90 : Certificate 15 105 := .bad {6,7,14}
private def c91 : Certificate 15 105 := .split 14 c88 c89 c90
private def c92 : Certificate 15 105 := .split 13 c86 c87 c91
private def c93 : Certificate 15 105 := .split 11 c84 c85 c92
private def c94 : Certificate 15 105 := .split 9 c82 c83 c93
private def c95 : Certificate 15 105 := .split 7 c68 c81 c94
private def c96 : Certificate 15 105 := .bad {0,6,10}
private def c97 : Certificate 15 105 := .split 10 c55 c95 c96
private def c98 : Certificate 15 105 := .bad {0,6,10}
private def c99 : Certificate 15 105 := .bad {0,6,10}
private def c100 : Certificate 15 105 := .bad {6,7,9}
private def c101 : Certificate 15 105 := .bad {3,9,13}
private def c102 : Certificate 15 105 := .bad {6,7,14}
private def c103 : Certificate 15 105 := .leaf 70
private def c104 : Certificate 15 105 := .bad {6,7,14}
private def c105 : Certificate 15 105 := .split 14 c102 c103 c104
private def c106 : Certificate 15 105 := .bad {3,9,13}
private def c107 : Certificate 15 105 := .split 13 c101 c105 c106
private def c108 : Certificate 15 105 := .bad {0,7,11}
private def c109 : Certificate 15 105 := .bad {0,7,11}
private def c110 : Certificate 15 105 := .split 11 c107 c108 c109
private def c111 : Certificate 15 105 := .bad {6,7,9}
private def c112 : Certificate 15 105 := .split 9 c100 c110 c111
private def c113 : Certificate 15 105 := .bad {6,7,9}
private def c114 : Certificate 15 105 := .bad {0,7,11}
private def c115 : Certificate 15 105 := .bad {3,9,13}
private def c116 : Certificate 15 105 := .bad {6,7,14}
private def c117 : Certificate 15 105 := .bad {6,7,14}
private def c118 : Certificate 15 105 := .leaf 85
private def c119 : Certificate 15 105 := .split 14 c116 c117 c118
private def c120 : Certificate 15 105 := .bad {3,9,13}
private def c121 : Certificate 15 105 := .split 13 c115 c119 c120
private def c122 : Certificate 15 105 := .bad {0,7,11}
private def c123 : Certificate 15 105 := .split 11 c114 c121 c122
private def c124 : Certificate 15 105 := .bad {6,7,9}
private def c125 : Certificate 15 105 := .split 9 c113 c123 c124
private def c126 : Certificate 15 105 := .bad {0,7,11}
private def c127 : Certificate 15 105 := .bad {0,7,11}
private def c128 : Certificate 15 105 := .leaf 48
private def c129 : Certificate 15 105 := .bad {3,9,13}
private def c130 : Certificate 15 105 := .bad {3,9,13}
private def c131 : Certificate 15 105 := .split 13 c128 c129 c130
private def c132 : Certificate 15 105 := .bad {3,9,13}
private def c133 : Certificate 15 105 := .leaf 34
private def c134 : Certificate 15 105 := .bad {3,9,13}
private def c135 : Certificate 15 105 := .split 13 c132 c133 c134
private def c136 : Certificate 15 105 := .bad {3,9,13}
private def c137 : Certificate 15 105 := .bad {3,9,13}
private def c138 : Certificate 15 105 := .leaf 16
private def c139 : Certificate 15 105 := .split 13 c136 c137 c138
private def c140 : Certificate 15 105 := .split 9 c131 c135 c139
private def c141 : Certificate 15 105 := .bad {6,7,14}
private def c142 : Certificate 15 105 := .bad {6,7,14}
private def c143 : Certificate 15 105 := .split 14 c140 c141 c142
private def c144 : Certificate 15 105 := .split 11 c126 c127 c143
private def c145 : Certificate 15 105 := .split 7 c112 c125 c144
private def c146 : Certificate 15 105 := .split 10 c98 c99 c145
private def c147 : Certificate 15 105 := .split 6 c54 c97 c146
private def c148 : Certificate 15 105 := .bad {0,4,7}
private def c149 : Certificate 15 105 := .bad {0,4,7}
private def c150 : Certificate 15 105 := .bad {3,4,9}
private def c151 : Certificate 15 105 := .bad {3,4,9}
private def c152 : Certificate 15 105 := .bad {0,4,11}
private def c153 : Certificate 15 105 := .bad {0,4,11}
private def c154 : Certificate 15 105 := .bad {3,4,13}
private def c155 : Certificate 15 105 := .bad {3,4,13}
private def c156 : Certificate 15 105 := .bad {6,7,14}
private def c157 : Certificate 15 105 := .bad {6,7,14}
private def c158 : Certificate 15 105 := .leaf 90
private def c159 : Certificate 15 105 := .split 14 c156 c157 c158
private def c160 : Certificate 15 105 := .bad {0,6,10}
private def c161 : Certificate 15 105 := .bad {0,6,10}
private def c162 : Certificate 15 105 := .split 10 c159 c160 c161
private def c163 : Certificate 15 105 := .bad {0,6,10}
private def c164 : Certificate 15 105 := .bad {6,7,14}
private def c165 : Certificate 15 105 := .leaf 92
private def c166 : Certificate 15 105 := .bad {6,7,14}
private def c167 : Certificate 15 105 := .split 14 c164 c165 c166
private def c168 : Certificate 15 105 := .bad {0,6,10}
private def c169 : Certificate 15 105 := .split 10 c163 c167 c168
private def c170 : Certificate 15 105 := .bad {0,6,10}
private def c171 : Certificate 15 105 := .bad {0,6,10}
private def c172 : Certificate 15 105 := .leaf 91
private def c173 : Certificate 15 105 := .bad {6,7,14}
private def c174 : Certificate 15 105 := .bad {6,7,14}
private def c175 : Certificate 15 105 := .split 14 c172 c173 c174
private def c176 : Certificate 15 105 := .split 10 c170 c171 c175
private def c177 : Certificate 15 105 := .split 6 c162 c169 c176
private def c178 : Certificate 15 105 := .split 13 c154 c155 c177
private def c179 : Certificate 15 105 := .split 11 c152 c153 c178
private def c180 : Certificate 15 105 := .split 9 c150 c151 c179
private def c181 : Certificate 15 105 := .split 7 c148 c149 c180
private def c182 : Certificate 15 105 := .bad {0,4,7}
private def c183 : Certificate 15 105 := .bad {0,4,7}
private def c184 : Certificate 15 105 := .bad {3,4,9}
private def c185 : Certificate 15 105 := .bad {3,4,9}
private def c186 : Certificate 15 105 := .bad {0,4,11}
private def c187 : Certificate 15 105 := .bad {0,4,11}
private def c188 : Certificate 15 105 := .bad {3,4,13}
private def c189 : Certificate 15 105 := .bad {3,4,13}
private def c190 : Certificate 15 105 := .bad {6,7,14}
private def c191 : Certificate 15 105 := .bad {6,7,14}
private def c192 : Certificate 15 105 := .leaf 0
private def c193 : Certificate 15 105 := .split 14 c190 c191 c192
private def c194 : Certificate 15 105 := .bad {0,6,10}
private def c195 : Certificate 15 105 := .bad {0,6,10}
private def c196 : Certificate 15 105 := .split 10 c193 c194 c195
private def c197 : Certificate 15 105 := .bad {0,6,10}
private def c198 : Certificate 15 105 := .bad {6,7,14}
private def c199 : Certificate 15 105 := .leaf 2
private def c200 : Certificate 15 105 := .bad {6,7,14}
private def c201 : Certificate 15 105 := .split 14 c198 c199 c200
private def c202 : Certificate 15 105 := .bad {0,6,10}
private def c203 : Certificate 15 105 := .split 10 c197 c201 c202
private def c204 : Certificate 15 105 := .bad {0,6,10}
private def c205 : Certificate 15 105 := .bad {0,6,10}
private def c206 : Certificate 15 105 := .leaf 1
private def c207 : Certificate 15 105 := .bad {6,7,14}
private def c208 : Certificate 15 105 := .bad {6,7,14}
private def c209 : Certificate 15 105 := .split 14 c206 c207 c208
private def c210 : Certificate 15 105 := .split 10 c204 c205 c209
private def c211 : Certificate 15 105 := .split 6 c196 c203 c210
private def c212 : Certificate 15 105 := .split 13 c188 c189 c211
private def c213 : Certificate 15 105 := .split 11 c186 c187 c212
private def c214 : Certificate 15 105 := .split 9 c184 c185 c213
private def c215 : Certificate 15 105 := .split 7 c182 c183 c214
private def c216 : Certificate 15 105 := .split 4 c147 c181 c215
private def c217 : Certificate 15 105 := .bad {0,3,6}
private def c218 : Certificate 15 105 := .bad {0,3,6}
private def c219 : Certificate 15 105 := .bad {0,3,10}
private def c220 : Certificate 15 105 := .bad {0,3,10}
private def c221 : Certificate 15 105 := .bad {3,4,9}
private def c222 : Certificate 15 105 := .bad {3,4,13}
private def c223 : Certificate 15 105 := .bad {6,7,14}
private def c224 : Certificate 15 105 := .leaf 69
private def c225 : Certificate 15 105 := .bad {6,7,14}
private def c226 : Certificate 15 105 := .split 14 c223 c224 c225
private def c227 : Certificate 15 105 := .bad {0,7,11}
private def c228 : Certificate 15 105 := .bad {0,7,11}
private def c229 : Certificate 15 105 := .split 11 c226 c227 c228
private def c230 : Certificate 15 105 := .bad {0,7,11}
private def c231 : Certificate 15 105 := .bad {6,7,14}
private def c232 : Certificate 15 105 := .bad {6,7,14}
private def c233 : Certificate 15 105 := .leaf 84
private def c234 : Certificate 15 105 := .split 14 c231 c232 c233
private def c235 : Certificate 15 105 := .bad {0,7,11}
private def c236 : Certificate 15 105 := .split 11 c230 c234 c235
private def c237 : Certificate 15 105 := .bad {0,7,11}
private def c238 : Certificate 15 105 := .bad {0,7,11}
private def c239 : Certificate 15 105 := .leaf 33
private def c240 : Certificate 15 105 := .bad {6,7,14}
private def c241 : Certificate 15 105 := .bad {6,7,14}
private def c242 : Certificate 15 105 := .split 14 c239 c240 c241
private def c243 : Certificate 15 105 := .split 11 c237 c238 c242
private def c244 : Certificate 15 105 := .split 7 c229 c236 c243
private def c245 : Certificate 15 105 := .bad {3,4,13}
private def c246 : Certificate 15 105 := .split 13 c222 c244 c245
private def c247 : Certificate 15 105 := .bad {3,4,9}
private def c248 : Certificate 15 105 := .split 9 c221 c246 c247
private def c249 : Certificate 15 105 := .bad {0,4,7}
private def c250 : Certificate 15 105 := .bad {0,4,7}
private def c251 : Certificate 15 105 := .bad {0,4,11}
private def c252 : Certificate 15 105 := .bad {0,4,11}
private def c253 : Certificate 15 105 := .leaf 57
private def c254 : Certificate 15 105 := .leaf 36
private def c255 : Certificate 15 105 := .leaf 96
private def c256 : Certificate 15 105 := .split 13 c253 c254 c255
private def c257 : Certificate 15 105 := .bad {6,7,14}
private def c258 : Certificate 15 105 := .bad {6,7,14}
private def c259 : Certificate 15 105 := .split 14 c256 c257 c258
private def c260 : Certificate 15 105 := .split 11 c251 c252 c259
private def c261 : Certificate 15 105 := .bad {3,4,9}
private def c262 : Certificate 15 105 := .bad {3,4,9}
private def c263 : Certificate 15 105 := .split 9 c260 c261 c262
private def c264 : Certificate 15 105 := .split 7 c249 c250 c263
private def c265 : Certificate 15 105 := .bad {0,4,7}
private def c266 : Certificate 15 105 := .bad {0,4,7}
private def c267 : Certificate 15 105 := .bad {3,4,9}
private def c268 : Certificate 15 105 := .bad {3,4,9}
private def c269 : Certificate 15 105 := .bad {0,4,11}
private def c270 : Certificate 15 105 := .bad {0,4,11}
private def c271 : Certificate 15 105 := .bad {3,4,13}
private def c272 : Certificate 15 105 := .leaf 5
private def c273 : Certificate 15 105 := .bad {6,7,14}
private def c274 : Certificate 15 105 := .bad {6,7,14}
private def c275 : Certificate 15 105 := .split 14 c272 c273 c274
private def c276 : Certificate 15 105 := .bad {3,4,13}
private def c277 : Certificate 15 105 := .split 13 c271 c275 c276
private def c278 : Certificate 15 105 := .split 11 c269 c270 c277
private def c279 : Certificate 15 105 := .split 9 c267 c268 c278
private def c280 : Certificate 15 105 := .split 7 c265 c266 c279
private def c281 : Certificate 15 105 := .split 4 c248 c264 c280
private def c282 : Certificate 15 105 := .split 10 c219 c220 c281
private def c283 : Certificate 15 105 := .split 6 c217 c218 c282
private def c284 : Certificate 15 105 := .bad {0,3,6}
private def c285 : Certificate 15 105 := .bad {0,3,6}
private def c286 : Certificate 15 105 := .bad {0,3,10}
private def c287 : Certificate 15 105 := .bad {0,3,10}
private def c288 : Certificate 15 105 := .bad {3,4,9}
private def c289 : Certificate 15 105 := .bad {3,4,13}
private def c290 : Certificate 15 105 := .bad {6,7,14}
private def c291 : Certificate 15 105 := .leaf 71
private def c292 : Certificate 15 105 := .bad {6,7,14}
private def c293 : Certificate 15 105 := .split 14 c290 c291 c292
private def c294 : Certificate 15 105 := .bad {0,7,11}
private def c295 : Certificate 15 105 := .bad {0,7,11}
private def c296 : Certificate 15 105 := .split 11 c293 c294 c295
private def c297 : Certificate 15 105 := .bad {0,7,11}
private def c298 : Certificate 15 105 := .bad {6,7,14}
private def c299 : Certificate 15 105 := .bad {6,7,14}
private def c300 : Certificate 15 105 := .leaf 86
private def c301 : Certificate 15 105 := .split 14 c298 c299 c300
private def c302 : Certificate 15 105 := .bad {0,7,11}
private def c303 : Certificate 15 105 := .split 11 c297 c301 c302
private def c304 : Certificate 15 105 := .bad {0,7,11}
private def c305 : Certificate 15 105 := .bad {0,7,11}
private def c306 : Certificate 15 105 := .leaf 35
private def c307 : Certificate 15 105 := .bad {6,7,14}
private def c308 : Certificate 15 105 := .bad {6,7,14}
private def c309 : Certificate 15 105 := .split 14 c306 c307 c308
private def c310 : Certificate 15 105 := .split 11 c304 c305 c309
private def c311 : Certificate 15 105 := .split 7 c296 c303 c310
private def c312 : Certificate 15 105 := .bad {3,4,13}
private def c313 : Certificate 15 105 := .split 13 c289 c311 c312
private def c314 : Certificate 15 105 := .bad {3,4,9}
private def c315 : Certificate 15 105 := .split 9 c288 c313 c314
private def c316 : Certificate 15 105 := .bad {0,4,7}
private def c317 : Certificate 15 105 := .bad {0,4,7}
private def c318 : Certificate 15 105 := .bad {3,4,9}
private def c319 : Certificate 15 105 := .bad {0,4,11}
private def c320 : Certificate 15 105 := .bad {0,4,11}
private def c321 : Certificate 15 105 := .bad {3,4,13}
private def c322 : Certificate 15 105 := .bad {3,4,13}
private def c323 : Certificate 15 105 := .leaf 95
private def c324 : Certificate 15 105 := .bad {6,7,14}
private def c325 : Certificate 15 105 := .bad {6,7,14}
private def c326 : Certificate 15 105 := .split 14 c323 c324 c325
private def c327 : Certificate 15 105 := .split 13 c321 c322 c326
private def c328 : Certificate 15 105 := .split 11 c319 c320 c327
private def c329 : Certificate 15 105 := .bad {3,4,9}
private def c330 : Certificate 15 105 := .split 9 c318 c328 c329
private def c331 : Certificate 15 105 := .split 7 c316 c317 c330
private def c332 : Certificate 15 105 := .bad {0,4,7}
private def c333 : Certificate 15 105 := .bad {0,4,7}
private def c334 : Certificate 15 105 := .bad {0,4,11}
private def c335 : Certificate 15 105 := .bad {0,4,11}
private def c336 : Certificate 15 105 := .leaf 45
private def c337 : Certificate 15 105 := .leaf 24
private def c338 : Certificate 15 105 := .leaf 6
private def c339 : Certificate 15 105 := .split 9 c336 c337 c338
private def c340 : Certificate 15 105 := .bad {6,7,14}
private def c341 : Certificate 15 105 := .bad {6,7,14}
private def c342 : Certificate 15 105 := .split 14 c339 c340 c341
private def c343 : Certificate 15 105 := .bad {3,4,13}
private def c344 : Certificate 15 105 := .bad {3,4,13}
private def c345 : Certificate 15 105 := .split 13 c342 c343 c344
private def c346 : Certificate 15 105 := .split 11 c334 c335 c345
private def c347 : Certificate 15 105 := .split 7 c332 c333 c346
private def c348 : Certificate 15 105 := .split 4 c315 c331 c347
private def c349 : Certificate 15 105 := .split 10 c286 c287 c348
private def c350 : Certificate 15 105 := .split 6 c284 c285 c349
private def c351 : Certificate 15 105 := .split 3 c216 c283 c350
private def c352 : Certificate 15 105 := .leaf 53
private def c353 : Certificate 15 105 := .bad {6,9,14}
private def c354 : Certificate 15 105 := .bad {6,9,14}
private def c355 : Certificate 15 105 := .split 14 c352 c353 c354
private def c356 : Certificate 15 105 := .bad {3,9,13}
private def c357 : Certificate 15 105 := .bad {3,9,13}
private def c358 : Certificate 15 105 := .split 13 c355 c356 c357
private def c359 : Certificate 15 105 := .bad {3,9,13}
private def c360 : Certificate 15 105 := .bad {6,9,14}
private def c361 : Certificate 15 105 := .leaf 68
private def c362 : Certificate 15 105 := .bad {6,9,14}
private def c363 : Certificate 15 105 := .split 14 c360 c361 c362
private def c364 : Certificate 15 105 := .bad {3,9,13}
private def c365 : Certificate 15 105 := .split 13 c359 c363 c364
private def c366 : Certificate 15 105 := .bad {3,9,13}
private def c367 : Certificate 15 105 := .bad {3,9,13}
private def c368 : Certificate 15 105 := .bad {6,9,14}
private def c369 : Certificate 15 105 := .bad {6,9,14}
private def c370 : Certificate 15 105 := .leaf 29
private def c371 : Certificate 15 105 := .split 14 c368 c369 c370
private def c372 : Certificate 15 105 := .split 13 c366 c367 c371
private def c373 : Certificate 15 105 := .split 9 c358 c365 c372
private def c374 : Certificate 15 105 := .bad {0,4,11}
private def c375 : Certificate 15 105 := .bad {0,4,11}
private def c376 : Certificate 15 105 := .split 11 c373 c374 c375
private def c377 : Certificate 15 105 := .bad {0,4,7}
private def c378 : Certificate 15 105 := .bad {0,4,7}
private def c379 : Certificate 15 105 := .split 7 c376 c377 c378
private def c380 : Certificate 15 105 := .bad {3,4,9}
private def c381 : Certificate 15 105 := .bad {3,4,9}
private def c382 : Certificate 15 105 := .bad {0,4,11}
private def c383 : Certificate 15 105 := .bad {0,4,11}
private def c384 : Certificate 15 105 := .bad {3,4,13}
private def c385 : Certificate 15 105 := .bad {3,4,13}
private def c386 : Certificate 15 105 := .bad {6,9,14}
private def c387 : Certificate 15 105 := .bad {6,9,14}
private def c388 : Certificate 15 105 := .leaf 93
private def c389 : Certificate 15 105 := .split 14 c386 c387 c388
private def c390 : Certificate 15 105 := .split 13 c384 c385 c389
private def c391 : Certificate 15 105 := .split 11 c382 c383 c390
private def c392 : Certificate 15 105 := .split 9 c380 c381 c391
private def c393 : Certificate 15 105 := .bad {0,4,7}
private def c394 : Certificate 15 105 := .bad {0,4,7}
private def c395 : Certificate 15 105 := .split 7 c392 c393 c394
private def c396 : Certificate 15 105 := .bad {3,4,9}
private def c397 : Certificate 15 105 := .bad {3,4,9}
private def c398 : Certificate 15 105 := .bad {0,4,11}
private def c399 : Certificate 15 105 := .bad {3,4,13}
private def c400 : Certificate 15 105 := .bad {3,4,13}
private def c401 : Certificate 15 105 := .bad {6,9,14}
private def c402 : Certificate 15 105 := .bad {6,9,14}
private def c403 : Certificate 15 105 := .leaf 18
private def c404 : Certificate 15 105 := .leaf 75
private def c405 : Certificate 15 105 := .leaf 12
private def c406 : Certificate 15 105 := .split 7 c403 c404 c405
private def c407 : Certificate 15 105 := .split 14 c401 c402 c406
private def c408 : Certificate 15 105 := .split 13 c399 c400 c407
private def c409 : Certificate 15 105 := .bad {0,4,11}
private def c410 : Certificate 15 105 := .split 11 c398 c408 c409
private def c411 : Certificate 15 105 := .split 9 c396 c397 c410
private def c412 : Certificate 15 105 := .split 4 c379 c395 c411
private def c413 : Certificate 15 105 := .bad {0,3,10}
private def c414 : Certificate 15 105 := .bad {0,3,10}
private def c415 : Certificate 15 105 := .split 10 c412 c413 c414
private def c416 : Certificate 15 105 := .bad {0,3,6}
private def c417 : Certificate 15 105 := .bad {0,3,6}
private def c418 : Certificate 15 105 := .split 6 c415 c416 c417
private def c419 : Certificate 15 105 := .bad {0,3,10}
private def c420 : Certificate 15 105 := .bad {0,3,10}
private def c421 : Certificate 15 105 := .bad {3,4,9}
private def c422 : Certificate 15 105 := .bad {3,4,13}
private def c423 : Certificate 15 105 := .bad {6,9,14}
private def c424 : Certificate 15 105 := .leaf 64
private def c425 : Certificate 15 105 := .bad {6,9,14}
private def c426 : Certificate 15 105 := .split 14 c423 c424 c425
private def c427 : Certificate 15 105 := .bad {3,4,13}
private def c428 : Certificate 15 105 := .split 13 c422 c426 c427
private def c429 : Certificate 15 105 := .bad {0,4,11}
private def c430 : Certificate 15 105 := .bad {0,4,11}
private def c431 : Certificate 15 105 := .split 11 c428 c429 c430
private def c432 : Certificate 15 105 := .bad {3,4,9}
private def c433 : Certificate 15 105 := .split 9 c421 c431 c432
private def c434 : Certificate 15 105 := .bad {0,4,7}
private def c435 : Certificate 15 105 := .bad {0,4,7}
private def c436 : Certificate 15 105 := .split 7 c433 c434 c435
private def c437 : Certificate 15 105 := .bad {0,4,11}
private def c438 : Certificate 15 105 := .bad {0,4,11}
private def c439 : Certificate 15 105 := .leaf 58
private def c440 : Certificate 15 105 := .leaf 37
private def c441 : Certificate 15 105 := .leaf 97
private def c442 : Certificate 15 105 := .split 13 c439 c440 c441
private def c443 : Certificate 15 105 := .bad {6,9,14}
private def c444 : Certificate 15 105 := .bad {6,9,14}
private def c445 : Certificate 15 105 := .split 14 c442 c443 c444
private def c446 : Certificate 15 105 := .split 11 c437 c438 c445
private def c447 : Certificate 15 105 := .bad {3,4,9}
private def c448 : Certificate 15 105 := .bad {3,4,9}
private def c449 : Certificate 15 105 := .split 9 c446 c447 c448
private def c450 : Certificate 15 105 := .bad {0,4,7}
private def c451 : Certificate 15 105 := .bad {0,4,7}
private def c452 : Certificate 15 105 := .split 7 c449 c450 c451
private def c453 : Certificate 15 105 := .bad {3,4,9}
private def c454 : Certificate 15 105 := .bad {3,4,9}
private def c455 : Certificate 15 105 := .bad {0,4,11}
private def c456 : Certificate 15 105 := .bad {3,4,13}
private def c457 : Certificate 15 105 := .bad {6,9,14}
private def c458 : Certificate 15 105 := .bad {6,9,14}
private def c459 : Certificate 15 105 := .leaf 20
private def c460 : Certificate 15 105 := .leaf 77
private def c461 : Certificate 15 105 := .leaf 14
private def c462 : Certificate 15 105 := .split 7 c459 c460 c461
private def c463 : Certificate 15 105 := .split 14 c457 c458 c462
private def c464 : Certificate 15 105 := .bad {3,4,13}
private def c465 : Certificate 15 105 := .split 13 c456 c463 c464
private def c466 : Certificate 15 105 := .bad {0,4,11}
private def c467 : Certificate 15 105 := .split 11 c455 c465 c466
private def c468 : Certificate 15 105 := .split 9 c453 c454 c467
private def c469 : Certificate 15 105 := .split 4 c436 c452 c468
private def c470 : Certificate 15 105 := .split 10 c419 c420 c469
private def c471 : Certificate 15 105 := .bad {0,3,6}
private def c472 : Certificate 15 105 := .bad {0,3,6}
private def c473 : Certificate 15 105 := .split 6 c470 c471 c472
private def c474 : Certificate 15 105 := .bad {0,3,10}
private def c475 : Certificate 15 105 := .bad {3,4,9}
private def c476 : Certificate 15 105 := .bad {3,4,13}
private def c477 : Certificate 15 105 := .bad {7,9,14}
private def c478 : Certificate 15 105 := .leaf 73
private def c479 : Certificate 15 105 := .leaf 72
private def c480 : Certificate 15 105 := .leaf 74
private def c481 : Certificate 15 105 := .split 6 c478 c479 c480
private def c482 : Certificate 15 105 := .bad {7,9,14}
private def c483 : Certificate 15 105 := .split 14 c477 c481 c482
private def c484 : Certificate 15 105 := .bad {3,4,13}
private def c485 : Certificate 15 105 := .split 13 c476 c483 c484
private def c486 : Certificate 15 105 := .bad {0,4,11}
private def c487 : Certificate 15 105 := .bad {0,4,11}
private def c488 : Certificate 15 105 := .split 11 c485 c486 c487
private def c489 : Certificate 15 105 := .bad {3,4,9}
private def c490 : Certificate 15 105 := .split 9 c475 c488 c489
private def c491 : Certificate 15 105 := .bad {0,4,7}
private def c492 : Certificate 15 105 := .bad {0,4,7}
private def c493 : Certificate 15 105 := .split 7 c490 c491 c492
private def c494 : Certificate 15 105 := .bad {3,4,9}
private def c495 : Certificate 15 105 := .bad {0,4,11}
private def c496 : Certificate 15 105 := .bad {0,4,11}
private def c497 : Certificate 15 105 := .bad {3,4,13}
private def c498 : Certificate 15 105 := .bad {3,4,13}
private def c499 : Certificate 15 105 := .bad {7,9,14}
private def c500 : Certificate 15 105 := .leaf 100
private def c501 : Certificate 15 105 := .leaf 99
private def c502 : Certificate 15 105 := .leaf 101
private def c503 : Certificate 15 105 := .split 6 c500 c501 c502
private def c504 : Certificate 15 105 := .bad {7,9,14}
private def c505 : Certificate 15 105 := .split 14 c499 c503 c504
private def c506 : Certificate 15 105 := .split 13 c497 c498 c505
private def c507 : Certificate 15 105 := .split 11 c495 c496 c506
private def c508 : Certificate 15 105 := .bad {3,4,9}
private def c509 : Certificate 15 105 := .split 9 c494 c507 c508
private def c510 : Certificate 15 105 := .bad {0,4,7}
private def c511 : Certificate 15 105 := .bad {0,4,7}
private def c512 : Certificate 15 105 := .split 7 c509 c510 c511
private def c513 : Certificate 15 105 := .bad {0,4,11}
private def c514 : Certificate 15 105 := .leaf 49
private def c515 : Certificate 15 105 := .bad {6,9,14}
private def c516 : Certificate 15 105 := .bad {6,9,14}
private def c517 : Certificate 15 105 := .split 14 c514 c515 c516
private def c518 : Certificate 15 105 := .bad {6,9,14}
private def c519 : Certificate 15 105 := .leaf 40
private def c520 : Certificate 15 105 := .bad {6,9,14}
private def c521 : Certificate 15 105 := .split 14 c518 c519 c520
private def c522 : Certificate 15 105 := .bad {6,9,14}
private def c523 : Certificate 15 105 := .bad {6,9,14}
private def c524 : Certificate 15 105 := .leaf 19
private def c525 : Certificate 15 105 := .split 14 c522 c523 c524
private def c526 : Certificate 15 105 := .split 9 c517 c521 c525
private def c527 : Certificate 15 105 := .bad {6,7,9}
private def c528 : Certificate 15 105 := .bad {6,7,9}
private def c529 : Certificate 15 105 := .bad {6,7,14}
private def c530 : Certificate 15 105 := .bad {6,7,14}
private def c531 : Certificate 15 105 := .leaf 76
private def c532 : Certificate 15 105 := .split 14 c529 c530 c531
private def c533 : Certificate 15 105 := .split 9 c527 c528 c532
private def c534 : Certificate 15 105 := .bad {6,7,9}
private def c535 : Certificate 15 105 := .bad {6,7,9}
private def c536 : Certificate 15 105 := .bad {6,7,14}
private def c537 : Certificate 15 105 := .bad {6,7,14}
private def c538 : Certificate 15 105 := .leaf 13
private def c539 : Certificate 15 105 := .split 14 c536 c537 c538
private def c540 : Certificate 15 105 := .split 9 c534 c535 c539
private def c541 : Certificate 15 105 := .split 7 c526 c533 c540
private def c542 : Certificate 15 105 := .bad {6,7,9}
private def c543 : Certificate 15 105 := .bad {6,7,14}
private def c544 : Certificate 15 105 := .leaf 39
private def c545 : Certificate 15 105 := .bad {6,7,14}
private def c546 : Certificate 15 105 := .split 14 c543 c544 c545
private def c547 : Certificate 15 105 := .bad {6,7,9}
private def c548 : Certificate 15 105 := .split 9 c542 c546 c547
private def c549 : Certificate 15 105 := .leaf 54
private def c550 : Certificate 15 105 := .leaf 30
private def c551 : Certificate 15 105 := .leaf 81
private def c552 : Certificate 15 105 := .split 14 c549 c550 c551
private def c553 : Certificate 15 105 := .bad {6,7,9}
private def c554 : Certificate 15 105 := .bad {6,7,9}
private def c555 : Certificate 15 105 := .split 9 c552 c553 c554
private def c556 : Certificate 15 105 := .bad {6,7,9}
private def c557 : Certificate 15 105 := .bad {6,7,9}
private def c558 : Certificate 15 105 := .bad {6,7,14}
private def c559 : Certificate 15 105 := .leaf 4
private def c560 : Certificate 15 105 := .bad {6,7,14}
private def c561 : Certificate 15 105 := .split 14 c558 c559 c560
private def c562 : Certificate 15 105 := .split 9 c556 c557 c561
private def c563 : Certificate 15 105 := .split 7 c548 c555 c562
private def c564 : Certificate 15 105 := .bad {6,7,9}
private def c565 : Certificate 15 105 := .bad {6,7,14}
private def c566 : Certificate 15 105 := .leaf 41
private def c567 : Certificate 15 105 := .bad {6,7,14}
private def c568 : Certificate 15 105 := .split 14 c565 c566 c567
private def c569 : Certificate 15 105 := .bad {6,7,9}
private def c570 : Certificate 15 105 := .split 9 c564 c568 c569
private def c571 : Certificate 15 105 := .bad {6,7,9}
private def c572 : Certificate 15 105 := .bad {6,7,14}
private def c573 : Certificate 15 105 := .bad {6,7,14}
private def c574 : Certificate 15 105 := .leaf 80
private def c575 : Certificate 15 105 := .split 14 c572 c573 c574
private def c576 : Certificate 15 105 := .bad {6,7,9}
private def c577 : Certificate 15 105 := .split 9 c571 c575 c576
private def c578 : Certificate 15 105 := .leaf 47
private def c579 : Certificate 15 105 := .leaf 26
private def c580 : Certificate 15 105 := .leaf 8
private def c581 : Certificate 15 105 := .split 9 c578 c579 c580
private def c582 : Certificate 15 105 := .bad {6,7,14}
private def c583 : Certificate 15 105 := .bad {6,7,14}
private def c584 : Certificate 15 105 := .split 14 c581 c582 c583
private def c585 : Certificate 15 105 := .split 7 c570 c577 c584
private def c586 : Certificate 15 105 := .split 6 c541 c563 c585
private def c587 : Certificate 15 105 := .bad {3,4,13}
private def c588 : Certificate 15 105 := .bad {3,4,13}
private def c589 : Certificate 15 105 := .split 13 c586 c587 c588
private def c590 : Certificate 15 105 := .bad {0,4,11}
private def c591 : Certificate 15 105 := .split 11 c513 c589 c590
private def c592 : Certificate 15 105 := .split 4 c493 c512 c591
private def c593 : Certificate 15 105 := .bad {0,3,10}
private def c594 : Certificate 15 105 := .split 10 c474 c592 c593
private def c595 : Certificate 15 105 := .split 3 c418 c473 c594
private def c596 : Certificate 15 105 := .leaf 51
private def c597 : Certificate 15 105 := .bad {6,9,14}
private def c598 : Certificate 15 105 := .bad {6,9,14}
private def c599 : Certificate 15 105 := .split 14 c596 c597 c598
private def c600 : Certificate 15 105 := .bad {3,9,13}
private def c601 : Certificate 15 105 := .bad {3,9,13}
private def c602 : Certificate 15 105 := .split 13 c599 c600 c601
private def c603 : Certificate 15 105 := .bad {3,9,13}
private def c604 : Certificate 15 105 := .bad {6,9,14}
private def c605 : Certificate 15 105 := .leaf 66
private def c606 : Certificate 15 105 := .bad {6,9,14}
private def c607 : Certificate 15 105 := .split 14 c604 c605 c606
private def c608 : Certificate 15 105 := .bad {3,9,13}
private def c609 : Certificate 15 105 := .split 13 c603 c607 c608
private def c610 : Certificate 15 105 := .bad {3,9,13}
private def c611 : Certificate 15 105 := .bad {3,9,13}
private def c612 : Certificate 15 105 := .bad {6,9,14}
private def c613 : Certificate 15 105 := .bad {6,9,14}
private def c614 : Certificate 15 105 := .leaf 27
private def c615 : Certificate 15 105 := .split 14 c612 c613 c614
private def c616 : Certificate 15 105 := .split 13 c610 c611 c615
private def c617 : Certificate 15 105 := .split 9 c602 c609 c616
private def c618 : Certificate 15 105 := .bad {0,4,11}
private def c619 : Certificate 15 105 := .bad {0,4,11}
private def c620 : Certificate 15 105 := .split 11 c617 c618 c619
private def c621 : Certificate 15 105 := .bad {0,4,7}
private def c622 : Certificate 15 105 := .bad {0,4,7}
private def c623 : Certificate 15 105 := .split 7 c620 c621 c622
private def c624 : Certificate 15 105 := .bad {0,4,7}
private def c625 : Certificate 15 105 := .bad {3,4,9}
private def c626 : Certificate 15 105 := .bad {3,4,9}
private def c627 : Certificate 15 105 := .bad {3,4,13}
private def c628 : Certificate 15 105 := .bad {3,4,13}
private def c629 : Certificate 15 105 := .bad {6,7,14}
private def c630 : Certificate 15 105 := .bad {6,7,14}
private def c631 : Certificate 15 105 := .leaf 42
private def c632 : Certificate 15 105 := .leaf 87
private def c633 : Certificate 15 105 := .leaf 102
private def c634 : Certificate 15 105 := .split 11 c631 c632 c633
private def c635 : Certificate 15 105 := .split 14 c629 c630 c634
private def c636 : Certificate 15 105 := .split 13 c627 c628 c635
private def c637 : Certificate 15 105 := .split 9 c625 c626 c636
private def c638 : Certificate 15 105 := .bad {0,4,7}
private def c639 : Certificate 15 105 := .split 7 c624 c637 c638
private def c640 : Certificate 15 105 := .bad {0,4,7}
private def c641 : Certificate 15 105 := .bad {0,4,7}
private def c642 : Certificate 15 105 := .bad {3,4,9}
private def c643 : Certificate 15 105 := .bad {3,4,9}
private def c644 : Certificate 15 105 := .bad {3,4,13}
private def c645 : Certificate 15 105 := .bad {3,4,13}
private def c646 : Certificate 15 105 := .bad {6,7,14}
private def c647 : Certificate 15 105 := .bad {6,7,14}
private def c648 : Certificate 15 105 := .leaf 3
private def c649 : Certificate 15 105 := .split 14 c646 c647 c648
private def c650 : Certificate 15 105 := .split 13 c644 c645 c649
private def c651 : Certificate 15 105 := .bad {0,4,11}
private def c652 : Certificate 15 105 := .bad {0,4,11}
private def c653 : Certificate 15 105 := .split 11 c650 c651 c652
private def c654 : Certificate 15 105 := .split 9 c642 c643 c653
private def c655 : Certificate 15 105 := .split 7 c640 c641 c654
private def c656 : Certificate 15 105 := .split 4 c623 c639 c655
private def c657 : Certificate 15 105 := .bad {0,3,10}
private def c658 : Certificate 15 105 := .bad {0,3,10}
private def c659 : Certificate 15 105 := .split 10 c656 c657 c658
private def c660 : Certificate 15 105 := .bad {0,3,6}
private def c661 : Certificate 15 105 := .bad {0,3,6}
private def c662 : Certificate 15 105 := .split 6 c659 c660 c661
private def c663 : Certificate 15 105 := .bad {0,3,6}
private def c664 : Certificate 15 105 := .bad {3,4,9}
private def c665 : Certificate 15 105 := .bad {3,4,13}
private def c666 : Certificate 15 105 := .bad {6,7,14}
private def c667 : Certificate 15 105 := .leaf 61
private def c668 : Certificate 15 105 := .leaf 60
private def c669 : Certificate 15 105 := .leaf 62
private def c670 : Certificate 15 105 := .split 10 c667 c668 c669
private def c671 : Certificate 15 105 := .bad {6,7,14}
private def c672 : Certificate 15 105 := .split 14 c666 c670 c671
private def c673 : Certificate 15 105 := .bad {3,4,13}
private def c674 : Certificate 15 105 := .split 13 c665 c672 c673
private def c675 : Certificate 15 105 := .bad {0,4,11}
private def c676 : Certificate 15 105 := .bad {0,4,11}
private def c677 : Certificate 15 105 := .split 11 c674 c675 c676
private def c678 : Certificate 15 105 := .bad {3,4,9}
private def c679 : Certificate 15 105 := .split 9 c664 c677 c678
private def c680 : Certificate 15 105 := .bad {0,4,7}
private def c681 : Certificate 15 105 := .bad {0,4,7}
private def c682 : Certificate 15 105 := .split 7 c679 c680 c681
private def c683 : Certificate 15 105 := .bad {0,4,7}
private def c684 : Certificate 15 105 := .leaf 50
private def c685 : Certificate 15 105 := .bad {10,13,14}
private def c686 : Certificate 15 105 := .bad {10,13,14}
private def c687 : Certificate 15 105 := .split 14 c684 c685 c686
private def c688 : Certificate 15 105 := .bad {10,13,14}
private def c689 : Certificate 15 105 := .leaf 22
private def c690 : Certificate 15 105 := .bad {10,13,14}
private def c691 : Certificate 15 105 := .split 14 c688 c689 c690
private def c692 : Certificate 15 105 := .bad {10,13,14}
private def c693 : Certificate 15 105 := .bad {10,13,14}
private def c694 : Certificate 15 105 := .leaf 43
private def c695 : Certificate 15 105 := .split 14 c692 c693 c694
private def c696 : Certificate 15 105 := .split 13 c687 c691 c695
private def c697 : Certificate 15 105 := .bad {10,11,13}
private def c698 : Certificate 15 105 := .bad {10,11,13}
private def c699 : Certificate 15 105 := .bad {10,11,14}
private def c700 : Certificate 15 105 := .bad {10,11,14}
private def c701 : Certificate 15 105 := .leaf 88
private def c702 : Certificate 15 105 := .split 14 c699 c700 c701
private def c703 : Certificate 15 105 := .split 13 c697 c698 c702
private def c704 : Certificate 15 105 := .bad {10,11,13}
private def c705 : Certificate 15 105 := .bad {10,11,13}
private def c706 : Certificate 15 105 := .bad {10,11,14}
private def c707 : Certificate 15 105 := .bad {10,11,14}
private def c708 : Certificate 15 105 := .leaf 103
private def c709 : Certificate 15 105 := .split 14 c706 c707 c708
private def c710 : Certificate 15 105 := .split 13 c704 c705 c709
private def c711 : Certificate 15 105 := .split 11 c696 c703 c710
private def c712 : Certificate 15 105 := .bad {10,11,13}
private def c713 : Certificate 15 105 := .bad {10,11,14}
private def c714 : Certificate 15 105 := .leaf 21
private def c715 : Certificate 15 105 := .bad {10,11,14}
private def c716 : Certificate 15 105 := .split 14 c713 c714 c715
private def c717 : Certificate 15 105 := .bad {10,11,13}
private def c718 : Certificate 15 105 := .split 13 c712 c716 c717
private def c719 : Certificate 15 105 := .leaf 56
private def c720 : Certificate 15 105 := .leaf 32
private def c721 : Certificate 15 105 := .leaf 83
private def c722 : Certificate 15 105 := .split 14 c719 c720 c721
private def c723 : Certificate 15 105 := .bad {10,11,13}
private def c724 : Certificate 15 105 := .bad {10,11,13}
private def c725 : Certificate 15 105 := .split 13 c722 c723 c724
private def c726 : Certificate 15 105 := .bad {10,11,13}
private def c727 : Certificate 15 105 := .bad {10,11,13}
private def c728 : Certificate 15 105 := .bad {10,11,14}
private def c729 : Certificate 15 105 := .leaf 94
private def c730 : Certificate 15 105 := .bad {10,11,14}
private def c731 : Certificate 15 105 := .split 14 c728 c729 c730
private def c732 : Certificate 15 105 := .split 13 c726 c727 c731
private def c733 : Certificate 15 105 := .split 11 c718 c725 c732
private def c734 : Certificate 15 105 := .bad {10,11,13}
private def c735 : Certificate 15 105 := .bad {10,11,14}
private def c736 : Certificate 15 105 := .leaf 23
private def c737 : Certificate 15 105 := .bad {10,11,14}
private def c738 : Certificate 15 105 := .split 14 c735 c736 c737
private def c739 : Certificate 15 105 := .bad {10,11,13}
private def c740 : Certificate 15 105 := .split 13 c734 c738 c739
private def c741 : Certificate 15 105 := .bad {10,11,13}
private def c742 : Certificate 15 105 := .bad {10,11,14}
private def c743 : Certificate 15 105 := .bad {10,11,14}
private def c744 : Certificate 15 105 := .leaf 79
private def c745 : Certificate 15 105 := .split 14 c742 c743 c744
private def c746 : Certificate 15 105 := .bad {10,11,13}
private def c747 : Certificate 15 105 := .split 13 c741 c745 c746
private def c748 : Certificate 15 105 := .leaf 59
private def c749 : Certificate 15 105 := .leaf 38
private def c750 : Certificate 15 105 := .leaf 98
private def c751 : Certificate 15 105 := .split 13 c748 c749 c750
private def c752 : Certificate 15 105 := .bad {10,11,14}
private def c753 : Certificate 15 105 := .bad {10,11,14}
private def c754 : Certificate 15 105 := .split 14 c751 c752 c753
private def c755 : Certificate 15 105 := .split 11 c740 c747 c754
private def c756 : Certificate 15 105 := .split 10 c711 c733 c755
private def c757 : Certificate 15 105 := .bad {3,4,9}
private def c758 : Certificate 15 105 := .bad {3,4,9}
private def c759 : Certificate 15 105 := .split 9 c756 c757 c758
private def c760 : Certificate 15 105 := .bad {0,4,7}
private def c761 : Certificate 15 105 := .split 7 c683 c759 c760
private def c762 : Certificate 15 105 := .bad {0,4,7}
private def c763 : Certificate 15 105 := .bad {0,4,7}
private def c764 : Certificate 15 105 := .bad {3,4,9}
private def c765 : Certificate 15 105 := .bad {3,4,9}
private def c766 : Certificate 15 105 := .bad {3,4,13}
private def c767 : Certificate 15 105 := .bad {6,7,14}
private def c768 : Certificate 15 105 := .leaf 10
private def c769 : Certificate 15 105 := .leaf 9
private def c770 : Certificate 15 105 := .leaf 11
private def c771 : Certificate 15 105 := .split 10 c768 c769 c770
private def c772 : Certificate 15 105 := .bad {6,7,14}
private def c773 : Certificate 15 105 := .split 14 c767 c771 c772
private def c774 : Certificate 15 105 := .bad {3,4,13}
private def c775 : Certificate 15 105 := .split 13 c766 c773 c774
private def c776 : Certificate 15 105 := .bad {0,4,11}
private def c777 : Certificate 15 105 := .bad {0,4,11}
private def c778 : Certificate 15 105 := .split 11 c775 c776 c777
private def c779 : Certificate 15 105 := .split 9 c764 c765 c778
private def c780 : Certificate 15 105 := .split 7 c762 c763 c779
private def c781 : Certificate 15 105 := .split 4 c682 c761 c780
private def c782 : Certificate 15 105 := .bad {0,3,6}
private def c783 : Certificate 15 105 := .split 6 c663 c781 c782
private def c784 : Certificate 15 105 := .bad {0,3,6}
private def c785 : Certificate 15 105 := .bad {0,3,6}
private def c786 : Certificate 15 105 := .bad {3,4,9}
private def c787 : Certificate 15 105 := .bad {3,4,13}
private def c788 : Certificate 15 105 := .bad {6,7,14}
private def c789 : Certificate 15 105 := .leaf 65
private def c790 : Certificate 15 105 := .bad {6,7,14}
private def c791 : Certificate 15 105 := .split 14 c788 c789 c790
private def c792 : Certificate 15 105 := .bad {3,4,13}
private def c793 : Certificate 15 105 := .split 13 c787 c791 c792
private def c794 : Certificate 15 105 := .bad {0,4,11}
private def c795 : Certificate 15 105 := .bad {0,4,11}
private def c796 : Certificate 15 105 := .split 11 c793 c794 c795
private def c797 : Certificate 15 105 := .bad {3,4,9}
private def c798 : Certificate 15 105 := .split 9 c786 c796 c797
private def c799 : Certificate 15 105 := .bad {0,4,7}
private def c800 : Certificate 15 105 := .bad {0,4,7}
private def c801 : Certificate 15 105 := .split 7 c798 c799 c800
private def c802 : Certificate 15 105 := .bad {0,4,7}
private def c803 : Certificate 15 105 := .bad {3,4,9}
private def c804 : Certificate 15 105 := .bad {3,4,13}
private def c805 : Certificate 15 105 := .bad {3,4,13}
private def c806 : Certificate 15 105 := .bad {6,7,14}
private def c807 : Certificate 15 105 := .bad {6,7,14}
private def c808 : Certificate 15 105 := .leaf 44
private def c809 : Certificate 15 105 := .leaf 89
private def c810 : Certificate 15 105 := .leaf 104
private def c811 : Certificate 15 105 := .split 11 c808 c809 c810
private def c812 : Certificate 15 105 := .split 14 c806 c807 c811
private def c813 : Certificate 15 105 := .split 13 c804 c805 c812
private def c814 : Certificate 15 105 := .bad {3,4,9}
private def c815 : Certificate 15 105 := .split 9 c803 c813 c814
private def c816 : Certificate 15 105 := .bad {0,4,7}
private def c817 : Certificate 15 105 := .split 7 c802 c815 c816
private def c818 : Certificate 15 105 := .bad {0,4,7}
private def c819 : Certificate 15 105 := .bad {0,4,7}
private def c820 : Certificate 15 105 := .leaf 46
private def c821 : Certificate 15 105 := .leaf 25
private def c822 : Certificate 15 105 := .leaf 7
private def c823 : Certificate 15 105 := .split 9 c820 c821 c822
private def c824 : Certificate 15 105 := .bad {6,7,14}
private def c825 : Certificate 15 105 := .bad {6,7,14}
private def c826 : Certificate 15 105 := .split 14 c823 c824 c825
private def c827 : Certificate 15 105 := .bad {3,4,13}
private def c828 : Certificate 15 105 := .bad {3,4,13}
private def c829 : Certificate 15 105 := .split 13 c826 c827 c828
private def c830 : Certificate 15 105 := .bad {0,4,11}
private def c831 : Certificate 15 105 := .bad {0,4,11}
private def c832 : Certificate 15 105 := .split 11 c829 c830 c831
private def c833 : Certificate 15 105 := .split 7 c818 c819 c832
private def c834 : Certificate 15 105 := .split 4 c801 c817 c833
private def c835 : Certificate 15 105 := .bad {0,3,10}
private def c836 : Certificate 15 105 := .bad {0,3,10}
private def c837 : Certificate 15 105 := .split 10 c834 c835 c836
private def c838 : Certificate 15 105 := .split 6 c784 c785 c837
private def c839 : Certificate 15 105 := .split 3 c662 c783 c838
private def c840 : Certificate 15 105 := .split 0 c351 c595 c839

def SixAnchor3Certificate : Certificate 15 105 := c840

private def p840 : Fin 15 → Option (Fin 3) := fun _ => none
private def p351 : Fin 15 → Option (Fin 3) := Function.update p840 0 (some 0)
private def p216 : Fin 15 → Option (Fin 3) := Function.update p351 3 (some 0)
private def p147 : Fin 15 → Option (Fin 3) := Function.update p216 4 (some 0)
private def p54 : Fin 15 → Option (Fin 3) := Function.update p147 6 (some 0)
private def p51 : Fin 15 → Option (Fin 3) := Function.update p54 10 (some 0)
private def p24 : Fin 15 → Option (Fin 3) := Function.update p51 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked24 : checkCertificateUsing sixRows domain allow p24 c24 = true := by
  decide +kernel

private def p37 : Fin 15 → Option (Fin 3) := Function.update p51 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked37 : checkCertificateUsing sixRows domain allow p37 c37 = true := by
  decide +kernel

private def p50 : Fin 15 → Option (Fin 3) := Function.update p51 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked50 : checkCertificateUsing sixRows domain allow p50 c50 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked51 : checkCertificateUsing sixRows domain allow p51 c51 = true := by
  change (checkCertificateUsing sixRows domain allow p24 c24 && checkCertificateUsing sixRows domain allow p37 c37 && checkCertificateUsing sixRows domain allow p50 c50) = true
  simp only [checked24, checked37, checked50] <;> rfl

private def p52 : Fin 15 → Option (Fin 3) := Function.update p54 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked52 : checkCertificateUsing sixRows domain allow p52 c52 = true := by
  decide +kernel

private def p53 : Fin 15 → Option (Fin 3) := Function.update p54 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked53 : checkCertificateUsing sixRows domain allow p53 c53 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked54 : checkCertificateUsing sixRows domain allow p54 c54 = true := by
  change (checkCertificateUsing sixRows domain allow p51 c51 && checkCertificateUsing sixRows domain allow p52 c52 && checkCertificateUsing sixRows domain allow p53 c53) = true
  simp only [checked51, checked52, checked53] <;> rfl

private def p97 : Fin 15 → Option (Fin 3) := Function.update p147 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked97 : checkCertificateUsing sixRows domain allow p97 c97 = true := by
  decide +kernel

private def p146 : Fin 15 → Option (Fin 3) := Function.update p147 6 (some 2)
private def p98 : Fin 15 → Option (Fin 3) := Function.update p146 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked98 : checkCertificateUsing sixRows domain allow p98 c98 = true := by
  decide +kernel

private def p99 : Fin 15 → Option (Fin 3) := Function.update p146 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked99 : checkCertificateUsing sixRows domain allow p99 c99 = true := by
  decide +kernel

private def p145 : Fin 15 → Option (Fin 3) := Function.update p146 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked145 : checkCertificateUsing sixRows domain allow p145 c145 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked146 : checkCertificateUsing sixRows domain allow p146 c146 = true := by
  change (checkCertificateUsing sixRows domain allow p98 c98 && checkCertificateUsing sixRows domain allow p99 c99 && checkCertificateUsing sixRows domain allow p145 c145) = true
  simp only [checked98, checked99, checked145] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked147 : checkCertificateUsing sixRows domain allow p147 c147 = true := by
  change (checkCertificateUsing sixRows domain allow p54 c54 && checkCertificateUsing sixRows domain allow p97 c97 && checkCertificateUsing sixRows domain allow p146 c146) = true
  simp only [checked54, checked97, checked146] <;> rfl

private def p181 : Fin 15 → Option (Fin 3) := Function.update p216 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked181 : checkCertificateUsing sixRows domain allow p181 c181 = true := by
  decide +kernel

private def p215 : Fin 15 → Option (Fin 3) := Function.update p216 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked215 : checkCertificateUsing sixRows domain allow p215 c215 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked216 : checkCertificateUsing sixRows domain allow p216 c216 = true := by
  change (checkCertificateUsing sixRows domain allow p147 c147 && checkCertificateUsing sixRows domain allow p181 c181 && checkCertificateUsing sixRows domain allow p215 c215) = true
  simp only [checked147, checked181, checked215] <;> rfl

private def p283 : Fin 15 → Option (Fin 3) := Function.update p351 3 (some 1)
private def p217 : Fin 15 → Option (Fin 3) := Function.update p283 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked217 : checkCertificateUsing sixRows domain allow p217 c217 = true := by
  decide +kernel

private def p218 : Fin 15 → Option (Fin 3) := Function.update p283 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked218 : checkCertificateUsing sixRows domain allow p218 c218 = true := by
  decide +kernel

private def p282 : Fin 15 → Option (Fin 3) := Function.update p283 6 (some 2)
private def p219 : Fin 15 → Option (Fin 3) := Function.update p282 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked219 : checkCertificateUsing sixRows domain allow p219 c219 = true := by
  decide +kernel

private def p220 : Fin 15 → Option (Fin 3) := Function.update p282 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked220 : checkCertificateUsing sixRows domain allow p220 c220 = true := by
  decide +kernel

private def p281 : Fin 15 → Option (Fin 3) := Function.update p282 10 (some 2)
private def p248 : Fin 15 → Option (Fin 3) := Function.update p281 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked248 : checkCertificateUsing sixRows domain allow p248 c248 = true := by
  decide +kernel

private def p264 : Fin 15 → Option (Fin 3) := Function.update p281 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked264 : checkCertificateUsing sixRows domain allow p264 c264 = true := by
  decide +kernel

private def p280 : Fin 15 → Option (Fin 3) := Function.update p281 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked280 : checkCertificateUsing sixRows domain allow p280 c280 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked281 : checkCertificateUsing sixRows domain allow p281 c281 = true := by
  change (checkCertificateUsing sixRows domain allow p248 c248 && checkCertificateUsing sixRows domain allow p264 c264 && checkCertificateUsing sixRows domain allow p280 c280) = true
  simp only [checked248, checked264, checked280] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked282 : checkCertificateUsing sixRows domain allow p282 c282 = true := by
  change (checkCertificateUsing sixRows domain allow p219 c219 && checkCertificateUsing sixRows domain allow p220 c220 && checkCertificateUsing sixRows domain allow p281 c281) = true
  simp only [checked219, checked220, checked281] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked283 : checkCertificateUsing sixRows domain allow p283 c283 = true := by
  change (checkCertificateUsing sixRows domain allow p217 c217 && checkCertificateUsing sixRows domain allow p218 c218 && checkCertificateUsing sixRows domain allow p282 c282) = true
  simp only [checked217, checked218, checked282] <;> rfl

private def p350 : Fin 15 → Option (Fin 3) := Function.update p351 3 (some 2)
private def p284 : Fin 15 → Option (Fin 3) := Function.update p350 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked284 : checkCertificateUsing sixRows domain allow p284 c284 = true := by
  decide +kernel

private def p285 : Fin 15 → Option (Fin 3) := Function.update p350 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked285 : checkCertificateUsing sixRows domain allow p285 c285 = true := by
  decide +kernel

private def p349 : Fin 15 → Option (Fin 3) := Function.update p350 6 (some 2)
private def p286 : Fin 15 → Option (Fin 3) := Function.update p349 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked286 : checkCertificateUsing sixRows domain allow p286 c286 = true := by
  decide +kernel

private def p287 : Fin 15 → Option (Fin 3) := Function.update p349 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked287 : checkCertificateUsing sixRows domain allow p287 c287 = true := by
  decide +kernel

private def p348 : Fin 15 → Option (Fin 3) := Function.update p349 10 (some 2)
private def p315 : Fin 15 → Option (Fin 3) := Function.update p348 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked315 : checkCertificateUsing sixRows domain allow p315 c315 = true := by
  decide +kernel

private def p331 : Fin 15 → Option (Fin 3) := Function.update p348 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked331 : checkCertificateUsing sixRows domain allow p331 c331 = true := by
  decide +kernel

private def p347 : Fin 15 → Option (Fin 3) := Function.update p348 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked347 : checkCertificateUsing sixRows domain allow p347 c347 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked348 : checkCertificateUsing sixRows domain allow p348 c348 = true := by
  change (checkCertificateUsing sixRows domain allow p315 c315 && checkCertificateUsing sixRows domain allow p331 c331 && checkCertificateUsing sixRows domain allow p347 c347) = true
  simp only [checked315, checked331, checked347] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked349 : checkCertificateUsing sixRows domain allow p349 c349 = true := by
  change (checkCertificateUsing sixRows domain allow p286 c286 && checkCertificateUsing sixRows domain allow p287 c287 && checkCertificateUsing sixRows domain allow p348 c348) = true
  simp only [checked286, checked287, checked348] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked350 : checkCertificateUsing sixRows domain allow p350 c350 = true := by
  change (checkCertificateUsing sixRows domain allow p284 c284 && checkCertificateUsing sixRows domain allow p285 c285 && checkCertificateUsing sixRows domain allow p349 c349) = true
  simp only [checked284, checked285, checked349] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked351 : checkCertificateUsing sixRows domain allow p351 c351 = true := by
  change (checkCertificateUsing sixRows domain allow p216 c216 && checkCertificateUsing sixRows domain allow p283 c283 && checkCertificateUsing sixRows domain allow p350 c350) = true
  simp only [checked216, checked283, checked350] <;> rfl

private def p595 : Fin 15 → Option (Fin 3) := Function.update p840 0 (some 1)
private def p418 : Fin 15 → Option (Fin 3) := Function.update p595 3 (some 0)
private def p415 : Fin 15 → Option (Fin 3) := Function.update p418 6 (some 0)
private def p412 : Fin 15 → Option (Fin 3) := Function.update p415 10 (some 0)
private def p379 : Fin 15 → Option (Fin 3) := Function.update p412 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked379 : checkCertificateUsing sixRows domain allow p379 c379 = true := by
  decide +kernel

private def p395 : Fin 15 → Option (Fin 3) := Function.update p412 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked395 : checkCertificateUsing sixRows domain allow p395 c395 = true := by
  decide +kernel

private def p411 : Fin 15 → Option (Fin 3) := Function.update p412 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked411 : checkCertificateUsing sixRows domain allow p411 c411 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked412 : checkCertificateUsing sixRows domain allow p412 c412 = true := by
  change (checkCertificateUsing sixRows domain allow p379 c379 && checkCertificateUsing sixRows domain allow p395 c395 && checkCertificateUsing sixRows domain allow p411 c411) = true
  simp only [checked379, checked395, checked411] <;> rfl

private def p413 : Fin 15 → Option (Fin 3) := Function.update p415 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked413 : checkCertificateUsing sixRows domain allow p413 c413 = true := by
  decide +kernel

private def p414 : Fin 15 → Option (Fin 3) := Function.update p415 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked414 : checkCertificateUsing sixRows domain allow p414 c414 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked415 : checkCertificateUsing sixRows domain allow p415 c415 = true := by
  change (checkCertificateUsing sixRows domain allow p412 c412 && checkCertificateUsing sixRows domain allow p413 c413 && checkCertificateUsing sixRows domain allow p414 c414) = true
  simp only [checked412, checked413, checked414] <;> rfl

private def p416 : Fin 15 → Option (Fin 3) := Function.update p418 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked416 : checkCertificateUsing sixRows domain allow p416 c416 = true := by
  decide +kernel

private def p417 : Fin 15 → Option (Fin 3) := Function.update p418 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked417 : checkCertificateUsing sixRows domain allow p417 c417 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked418 : checkCertificateUsing sixRows domain allow p418 c418 = true := by
  change (checkCertificateUsing sixRows domain allow p415 c415 && checkCertificateUsing sixRows domain allow p416 c416 && checkCertificateUsing sixRows domain allow p417 c417) = true
  simp only [checked415, checked416, checked417] <;> rfl

private def p473 : Fin 15 → Option (Fin 3) := Function.update p595 3 (some 1)
private def p470 : Fin 15 → Option (Fin 3) := Function.update p473 6 (some 0)
private def p419 : Fin 15 → Option (Fin 3) := Function.update p470 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked419 : checkCertificateUsing sixRows domain allow p419 c419 = true := by
  decide +kernel

private def p420 : Fin 15 → Option (Fin 3) := Function.update p470 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked420 : checkCertificateUsing sixRows domain allow p420 c420 = true := by
  decide +kernel

private def p469 : Fin 15 → Option (Fin 3) := Function.update p470 10 (some 2)
private def p436 : Fin 15 → Option (Fin 3) := Function.update p469 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked436 : checkCertificateUsing sixRows domain allow p436 c436 = true := by
  decide +kernel

private def p452 : Fin 15 → Option (Fin 3) := Function.update p469 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked452 : checkCertificateUsing sixRows domain allow p452 c452 = true := by
  decide +kernel

private def p468 : Fin 15 → Option (Fin 3) := Function.update p469 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked468 : checkCertificateUsing sixRows domain allow p468 c468 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked469 : checkCertificateUsing sixRows domain allow p469 c469 = true := by
  change (checkCertificateUsing sixRows domain allow p436 c436 && checkCertificateUsing sixRows domain allow p452 c452 && checkCertificateUsing sixRows domain allow p468 c468) = true
  simp only [checked436, checked452, checked468] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked470 : checkCertificateUsing sixRows domain allow p470 c470 = true := by
  change (checkCertificateUsing sixRows domain allow p419 c419 && checkCertificateUsing sixRows domain allow p420 c420 && checkCertificateUsing sixRows domain allow p469 c469) = true
  simp only [checked419, checked420, checked469] <;> rfl

private def p471 : Fin 15 → Option (Fin 3) := Function.update p473 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked471 : checkCertificateUsing sixRows domain allow p471 c471 = true := by
  decide +kernel

private def p472 : Fin 15 → Option (Fin 3) := Function.update p473 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked472 : checkCertificateUsing sixRows domain allow p472 c472 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked473 : checkCertificateUsing sixRows domain allow p473 c473 = true := by
  change (checkCertificateUsing sixRows domain allow p470 c470 && checkCertificateUsing sixRows domain allow p471 c471 && checkCertificateUsing sixRows domain allow p472 c472) = true
  simp only [checked470, checked471, checked472] <;> rfl

private def p594 : Fin 15 → Option (Fin 3) := Function.update p595 3 (some 2)
private def p474 : Fin 15 → Option (Fin 3) := Function.update p594 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked474 : checkCertificateUsing sixRows domain allow p474 c474 = true := by
  decide +kernel

private def p592 : Fin 15 → Option (Fin 3) := Function.update p594 10 (some 1)
private def p493 : Fin 15 → Option (Fin 3) := Function.update p592 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked493 : checkCertificateUsing sixRows domain allow p493 c493 = true := by
  decide +kernel

private def p512 : Fin 15 → Option (Fin 3) := Function.update p592 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked512 : checkCertificateUsing sixRows domain allow p512 c512 = true := by
  decide +kernel

private def p591 : Fin 15 → Option (Fin 3) := Function.update p592 4 (some 2)
private def p513 : Fin 15 → Option (Fin 3) := Function.update p591 11 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked513 : checkCertificateUsing sixRows domain allow p513 c513 = true := by
  decide +kernel

private def p589 : Fin 15 → Option (Fin 3) := Function.update p591 11 (some 1)
private def p586 : Fin 15 → Option (Fin 3) := Function.update p589 13 (some 0)
private def p541 : Fin 15 → Option (Fin 3) := Function.update p586 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked541 : checkCertificateUsing sixRows domain allow p541 c541 = true := by
  decide +kernel

private def p563 : Fin 15 → Option (Fin 3) := Function.update p586 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked563 : checkCertificateUsing sixRows domain allow p563 c563 = true := by
  decide +kernel

private def p585 : Fin 15 → Option (Fin 3) := Function.update p586 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked585 : checkCertificateUsing sixRows domain allow p585 c585 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked586 : checkCertificateUsing sixRows domain allow p586 c586 = true := by
  change (checkCertificateUsing sixRows domain allow p541 c541 && checkCertificateUsing sixRows domain allow p563 c563 && checkCertificateUsing sixRows domain allow p585 c585) = true
  simp only [checked541, checked563, checked585] <;> rfl

private def p587 : Fin 15 → Option (Fin 3) := Function.update p589 13 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked587 : checkCertificateUsing sixRows domain allow p587 c587 = true := by
  decide +kernel

private def p588 : Fin 15 → Option (Fin 3) := Function.update p589 13 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked588 : checkCertificateUsing sixRows domain allow p588 c588 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked589 : checkCertificateUsing sixRows domain allow p589 c589 = true := by
  change (checkCertificateUsing sixRows domain allow p586 c586 && checkCertificateUsing sixRows domain allow p587 c587 && checkCertificateUsing sixRows domain allow p588 c588) = true
  simp only [checked586, checked587, checked588] <;> rfl

private def p590 : Fin 15 → Option (Fin 3) := Function.update p591 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked590 : checkCertificateUsing sixRows domain allow p590 c590 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked591 : checkCertificateUsing sixRows domain allow p591 c591 = true := by
  change (checkCertificateUsing sixRows domain allow p513 c513 && checkCertificateUsing sixRows domain allow p589 c589 && checkCertificateUsing sixRows domain allow p590 c590) = true
  simp only [checked513, checked589, checked590] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked592 : checkCertificateUsing sixRows domain allow p592 c592 = true := by
  change (checkCertificateUsing sixRows domain allow p493 c493 && checkCertificateUsing sixRows domain allow p512 c512 && checkCertificateUsing sixRows domain allow p591 c591) = true
  simp only [checked493, checked512, checked591] <;> rfl

private def p593 : Fin 15 → Option (Fin 3) := Function.update p594 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked593 : checkCertificateUsing sixRows domain allow p593 c593 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked594 : checkCertificateUsing sixRows domain allow p594 c594 = true := by
  change (checkCertificateUsing sixRows domain allow p474 c474 && checkCertificateUsing sixRows domain allow p592 c592 && checkCertificateUsing sixRows domain allow p593 c593) = true
  simp only [checked474, checked592, checked593] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked595 : checkCertificateUsing sixRows domain allow p595 c595 = true := by
  change (checkCertificateUsing sixRows domain allow p418 c418 && checkCertificateUsing sixRows domain allow p473 c473 && checkCertificateUsing sixRows domain allow p594 c594) = true
  simp only [checked418, checked473, checked594] <;> rfl

private def p839 : Fin 15 → Option (Fin 3) := Function.update p840 0 (some 2)
private def p662 : Fin 15 → Option (Fin 3) := Function.update p839 3 (some 0)
private def p659 : Fin 15 → Option (Fin 3) := Function.update p662 6 (some 0)
private def p656 : Fin 15 → Option (Fin 3) := Function.update p659 10 (some 0)
private def p623 : Fin 15 → Option (Fin 3) := Function.update p656 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked623 : checkCertificateUsing sixRows domain allow p623 c623 = true := by
  decide +kernel

private def p639 : Fin 15 → Option (Fin 3) := Function.update p656 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked639 : checkCertificateUsing sixRows domain allow p639 c639 = true := by
  decide +kernel

private def p655 : Fin 15 → Option (Fin 3) := Function.update p656 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked655 : checkCertificateUsing sixRows domain allow p655 c655 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked656 : checkCertificateUsing sixRows domain allow p656 c656 = true := by
  change (checkCertificateUsing sixRows domain allow p623 c623 && checkCertificateUsing sixRows domain allow p639 c639 && checkCertificateUsing sixRows domain allow p655 c655) = true
  simp only [checked623, checked639, checked655] <;> rfl

private def p657 : Fin 15 → Option (Fin 3) := Function.update p659 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked657 : checkCertificateUsing sixRows domain allow p657 c657 = true := by
  decide +kernel

private def p658 : Fin 15 → Option (Fin 3) := Function.update p659 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked658 : checkCertificateUsing sixRows domain allow p658 c658 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked659 : checkCertificateUsing sixRows domain allow p659 c659 = true := by
  change (checkCertificateUsing sixRows domain allow p656 c656 && checkCertificateUsing sixRows domain allow p657 c657 && checkCertificateUsing sixRows domain allow p658 c658) = true
  simp only [checked656, checked657, checked658] <;> rfl

private def p660 : Fin 15 → Option (Fin 3) := Function.update p662 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked660 : checkCertificateUsing sixRows domain allow p660 c660 = true := by
  decide +kernel

private def p661 : Fin 15 → Option (Fin 3) := Function.update p662 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked661 : checkCertificateUsing sixRows domain allow p661 c661 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked662 : checkCertificateUsing sixRows domain allow p662 c662 = true := by
  change (checkCertificateUsing sixRows domain allow p659 c659 && checkCertificateUsing sixRows domain allow p660 c660 && checkCertificateUsing sixRows domain allow p661 c661) = true
  simp only [checked659, checked660, checked661] <;> rfl

private def p783 : Fin 15 → Option (Fin 3) := Function.update p839 3 (some 1)
private def p663 : Fin 15 → Option (Fin 3) := Function.update p783 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked663 : checkCertificateUsing sixRows domain allow p663 c663 = true := by
  decide +kernel

private def p781 : Fin 15 → Option (Fin 3) := Function.update p783 6 (some 1)
private def p682 : Fin 15 → Option (Fin 3) := Function.update p781 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked682 : checkCertificateUsing sixRows domain allow p682 c682 = true := by
  decide +kernel

private def p761 : Fin 15 → Option (Fin 3) := Function.update p781 4 (some 1)
private def p683 : Fin 15 → Option (Fin 3) := Function.update p761 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked683 : checkCertificateUsing sixRows domain allow p683 c683 = true := by
  decide +kernel

private def p759 : Fin 15 → Option (Fin 3) := Function.update p761 7 (some 1)
private def p756 : Fin 15 → Option (Fin 3) := Function.update p759 9 (some 0)
private def p711 : Fin 15 → Option (Fin 3) := Function.update p756 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked711 : checkCertificateUsing sixRows domain allow p711 c711 = true := by
  decide +kernel

private def p733 : Fin 15 → Option (Fin 3) := Function.update p756 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked733 : checkCertificateUsing sixRows domain allow p733 c733 = true := by
  decide +kernel

private def p755 : Fin 15 → Option (Fin 3) := Function.update p756 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked755 : checkCertificateUsing sixRows domain allow p755 c755 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked756 : checkCertificateUsing sixRows domain allow p756 c756 = true := by
  change (checkCertificateUsing sixRows domain allow p711 c711 && checkCertificateUsing sixRows domain allow p733 c733 && checkCertificateUsing sixRows domain allow p755 c755) = true
  simp only [checked711, checked733, checked755] <;> rfl

private def p757 : Fin 15 → Option (Fin 3) := Function.update p759 9 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked757 : checkCertificateUsing sixRows domain allow p757 c757 = true := by
  decide +kernel

private def p758 : Fin 15 → Option (Fin 3) := Function.update p759 9 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked758 : checkCertificateUsing sixRows domain allow p758 c758 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked759 : checkCertificateUsing sixRows domain allow p759 c759 = true := by
  change (checkCertificateUsing sixRows domain allow p756 c756 && checkCertificateUsing sixRows domain allow p757 c757 && checkCertificateUsing sixRows domain allow p758 c758) = true
  simp only [checked756, checked757, checked758] <;> rfl

private def p760 : Fin 15 → Option (Fin 3) := Function.update p761 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked760 : checkCertificateUsing sixRows domain allow p760 c760 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked761 : checkCertificateUsing sixRows domain allow p761 c761 = true := by
  change (checkCertificateUsing sixRows domain allow p683 c683 && checkCertificateUsing sixRows domain allow p759 c759 && checkCertificateUsing sixRows domain allow p760 c760) = true
  simp only [checked683, checked759, checked760] <;> rfl

private def p780 : Fin 15 → Option (Fin 3) := Function.update p781 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked780 : checkCertificateUsing sixRows domain allow p780 c780 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked781 : checkCertificateUsing sixRows domain allow p781 c781 = true := by
  change (checkCertificateUsing sixRows domain allow p682 c682 && checkCertificateUsing sixRows domain allow p761 c761 && checkCertificateUsing sixRows domain allow p780 c780) = true
  simp only [checked682, checked761, checked780] <;> rfl

private def p782 : Fin 15 → Option (Fin 3) := Function.update p783 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked782 : checkCertificateUsing sixRows domain allow p782 c782 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked783 : checkCertificateUsing sixRows domain allow p783 c783 = true := by
  change (checkCertificateUsing sixRows domain allow p663 c663 && checkCertificateUsing sixRows domain allow p781 c781 && checkCertificateUsing sixRows domain allow p782 c782) = true
  simp only [checked663, checked781, checked782] <;> rfl

private def p838 : Fin 15 → Option (Fin 3) := Function.update p839 3 (some 2)
private def p784 : Fin 15 → Option (Fin 3) := Function.update p838 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked784 : checkCertificateUsing sixRows domain allow p784 c784 = true := by
  decide +kernel

private def p785 : Fin 15 → Option (Fin 3) := Function.update p838 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked785 : checkCertificateUsing sixRows domain allow p785 c785 = true := by
  decide +kernel

private def p837 : Fin 15 → Option (Fin 3) := Function.update p838 6 (some 2)
private def p834 : Fin 15 → Option (Fin 3) := Function.update p837 10 (some 0)
private def p801 : Fin 15 → Option (Fin 3) := Function.update p834 4 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked801 : checkCertificateUsing sixRows domain allow p801 c801 = true := by
  decide +kernel

private def p817 : Fin 15 → Option (Fin 3) := Function.update p834 4 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked817 : checkCertificateUsing sixRows domain allow p817 c817 = true := by
  decide +kernel

private def p833 : Fin 15 → Option (Fin 3) := Function.update p834 4 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked833 : checkCertificateUsing sixRows domain allow p833 c833 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked834 : checkCertificateUsing sixRows domain allow p834 c834 = true := by
  change (checkCertificateUsing sixRows domain allow p801 c801 && checkCertificateUsing sixRows domain allow p817 c817 && checkCertificateUsing sixRows domain allow p833 c833) = true
  simp only [checked801, checked817, checked833] <;> rfl

private def p835 : Fin 15 → Option (Fin 3) := Function.update p837 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked835 : checkCertificateUsing sixRows domain allow p835 c835 = true := by
  decide +kernel

private def p836 : Fin 15 → Option (Fin 3) := Function.update p837 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked836 : checkCertificateUsing sixRows domain allow p836 c836 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked837 : checkCertificateUsing sixRows domain allow p837 c837 = true := by
  change (checkCertificateUsing sixRows domain allow p834 c834 && checkCertificateUsing sixRows domain allow p835 c835 && checkCertificateUsing sixRows domain allow p836 c836) = true
  simp only [checked834, checked835, checked836] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked838 : checkCertificateUsing sixRows domain allow p838 c838 = true := by
  change (checkCertificateUsing sixRows domain allow p784 c784 && checkCertificateUsing sixRows domain allow p785 c785 && checkCertificateUsing sixRows domain allow p837 c837) = true
  simp only [checked784, checked785, checked837] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked839 : checkCertificateUsing sixRows domain allow p839 c839 = true := by
  change (checkCertificateUsing sixRows domain allow p662 c662 && checkCertificateUsing sixRows domain allow p783 c783 && checkCertificateUsing sixRows domain allow p838 c838) = true
  simp only [checked662, checked783, checked838] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked840 : checkCertificateUsing sixRows domain allow p840 c840 = true := by
  change (checkCertificateUsing sixRows domain allow p351 c351 && checkCertificateUsing sixRows domain allow p595 c595 && checkCertificateUsing sixRows domain allow p839 c839) = true
  simp only [checked351, checked595, checked839] <;> rfl

theorem SixAnchor3_checked :
    checkCertificate sixRows {0,3,4,6,7,9,10,11,13,14} SixAnchor3Constraints
      (fun _ => none) SixAnchor3Certificate = true := by
  rw [SixAnchor3Constraints, checkCertificate_triples]
  exact checked840

end LinearQuartets
