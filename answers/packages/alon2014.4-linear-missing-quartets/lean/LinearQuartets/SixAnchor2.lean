module
public import LinearQuartets.Certificate

public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

private def domain : Finset (Fin 15) := {0,1,2,6,7,8,10,11,12,14}
@[expose] def SixAnchor2Constraints : Finset (Finset (Fin 15)) := triples ({0,1,2,6,7,8,10,11,12,14} : Finset (Fin 15))
private def allow (S : Finset (Fin 15)) : Bool := decide (S ⊆ domain ∧ S.card = 3)

private def c0 : Certificate 15 105 := .leaf 52
private def c1 : Certificate 15 105 := .leaf 67
private def c2 : Certificate 15 105 := .leaf 28
private def c3 : Certificate 15 105 := .split 14 c0 c1 c2
private def c4 : Certificate 15 105 := .bad {1,8,12}
private def c5 : Certificate 15 105 := .bad {1,8,12}
private def c6 : Certificate 15 105 := .split 12 c3 c4 c5
private def c7 : Certificate 15 105 := .bad {0,7,11}
private def c8 : Certificate 15 105 := .bad {0,7,11}
private def c9 : Certificate 15 105 := .split 11 c6 c7 c8
private def c10 : Certificate 15 105 := .bad {6,7,8}
private def c11 : Certificate 15 105 := .bad {6,7,8}
private def c12 : Certificate 15 105 := .split 8 c9 c10 c11
private def c13 : Certificate 15 105 := .bad {6,7,8}
private def c14 : Certificate 15 105 := .bad {0,7,11}
private def c15 : Certificate 15 105 := .bad {1,8,12}
private def c16 : Certificate 15 105 := .bad {6,7,14}
private def c17 : Certificate 15 105 := .bad {6,7,14}
private def c18 : Certificate 15 105 := .leaf 78
private def c19 : Certificate 15 105 := .split 14 c16 c17 c18
private def c20 : Certificate 15 105 := .bad {1,8,12}
private def c21 : Certificate 15 105 := .split 12 c15 c19 c20
private def c22 : Certificate 15 105 := .bad {0,7,11}
private def c23 : Certificate 15 105 := .split 11 c14 c21 c22
private def c24 : Certificate 15 105 := .bad {6,7,8}
private def c25 : Certificate 15 105 := .split 8 c13 c23 c24
private def c26 : Certificate 15 105 := .bad {6,7,8}
private def c27 : Certificate 15 105 := .bad {6,7,8}
private def c28 : Certificate 15 105 := .bad {0,7,11}
private def c29 : Certificate 15 105 := .bad {0,7,11}
private def c30 : Certificate 15 105 := .bad {1,8,12}
private def c31 : Certificate 15 105 := .bad {1,8,12}
private def c32 : Certificate 15 105 := .bad {6,7,14}
private def c33 : Certificate 15 105 := .bad {6,7,14}
private def c34 : Certificate 15 105 := .leaf 15
private def c35 : Certificate 15 105 := .split 14 c32 c33 c34
private def c36 : Certificate 15 105 := .split 12 c30 c31 c35
private def c37 : Certificate 15 105 := .split 11 c28 c29 c36
private def c38 : Certificate 15 105 := .split 8 c26 c27 c37
private def c39 : Certificate 15 105 := .split 7 c12 c25 c38
private def c40 : Certificate 15 105 := .bad {0,6,10}
private def c41 : Certificate 15 105 := .bad {0,6,10}
private def c42 : Certificate 15 105 := .split 10 c39 c40 c41
private def c43 : Certificate 15 105 := .bad {0,6,10}
private def c44 : Certificate 15 105 := .bad {6,7,8}
private def c45 : Certificate 15 105 := .bad {6,7,8}
private def c46 : Certificate 15 105 := .bad {1,8,12}
private def c47 : Certificate 15 105 := .bad {1,8,12}
private def c48 : Certificate 15 105 := .bad {6,7,14}
private def c49 : Certificate 15 105 := .leaf 63
private def c50 : Certificate 15 105 := .bad {6,7,14}
private def c51 : Certificate 15 105 := .split 14 c48 c49 c50
private def c52 : Certificate 15 105 := .split 12 c46 c47 c51
private def c53 : Certificate 15 105 := .bad {0,7,11}
private def c54 : Certificate 15 105 := .bad {0,7,11}
private def c55 : Certificate 15 105 := .split 11 c52 c53 c54
private def c56 : Certificate 15 105 := .split 8 c44 c45 c55
private def c57 : Certificate 15 105 := .bad {0,7,11}
private def c58 : Certificate 15 105 := .leaf 55
private def c59 : Certificate 15 105 := .bad {6,8,14}
private def c60 : Certificate 15 105 := .bad {6,8,14}
private def c61 : Certificate 15 105 := .split 14 c58 c59 c60
private def c62 : Certificate 15 105 := .bad {1,8,12}
private def c63 : Certificate 15 105 := .bad {1,8,12}
private def c64 : Certificate 15 105 := .split 12 c61 c62 c63
private def c65 : Certificate 15 105 := .bad {1,8,12}
private def c66 : Certificate 15 105 := .bad {6,8,14}
private def c67 : Certificate 15 105 := .bad {6,8,14}
private def c68 : Certificate 15 105 := .leaf 82
private def c69 : Certificate 15 105 := .split 14 c66 c67 c68
private def c70 : Certificate 15 105 := .bad {1,8,12}
private def c71 : Certificate 15 105 := .split 12 c65 c69 c70
private def c72 : Certificate 15 105 := .bad {1,8,12}
private def c73 : Certificate 15 105 := .bad {1,8,12}
private def c74 : Certificate 15 105 := .bad {6,8,14}
private def c75 : Certificate 15 105 := .leaf 31
private def c76 : Certificate 15 105 := .bad {6,8,14}
private def c77 : Certificate 15 105 := .split 14 c74 c75 c76
private def c78 : Certificate 15 105 := .split 12 c72 c73 c77
private def c79 : Certificate 15 105 := .split 8 c64 c71 c78
private def c80 : Certificate 15 105 := .bad {0,7,11}
private def c81 : Certificate 15 105 := .split 11 c57 c79 c80
private def c82 : Certificate 15 105 := .bad {6,7,8}
private def c83 : Certificate 15 105 := .bad {6,7,8}
private def c84 : Certificate 15 105 := .bad {0,7,11}
private def c85 : Certificate 15 105 := .bad {0,7,11}
private def c86 : Certificate 15 105 := .bad {1,8,12}
private def c87 : Certificate 15 105 := .bad {1,8,12}
private def c88 : Certificate 15 105 := .bad {6,7,14}
private def c89 : Certificate 15 105 := .leaf 17
private def c90 : Certificate 15 105 := .bad {6,7,14}
private def c91 : Certificate 15 105 := .split 14 c88 c89 c90
private def c92 : Certificate 15 105 := .split 12 c86 c87 c91
private def c93 : Certificate 15 105 := .split 11 c84 c85 c92
private def c94 : Certificate 15 105 := .split 8 c82 c83 c93
private def c95 : Certificate 15 105 := .split 7 c56 c81 c94
private def c96 : Certificate 15 105 := .bad {0,6,10}
private def c97 : Certificate 15 105 := .split 10 c43 c95 c96
private def c98 : Certificate 15 105 := .bad {0,6,10}
private def c99 : Certificate 15 105 := .bad {0,6,10}
private def c100 : Certificate 15 105 := .bad {6,7,8}
private def c101 : Certificate 15 105 := .bad {1,8,12}
private def c102 : Certificate 15 105 := .bad {6,7,14}
private def c103 : Certificate 15 105 := .leaf 70
private def c104 : Certificate 15 105 := .bad {6,7,14}
private def c105 : Certificate 15 105 := .split 14 c102 c103 c104
private def c106 : Certificate 15 105 := .bad {1,8,12}
private def c107 : Certificate 15 105 := .split 12 c101 c105 c106
private def c108 : Certificate 15 105 := .bad {0,7,11}
private def c109 : Certificate 15 105 := .bad {0,7,11}
private def c110 : Certificate 15 105 := .split 11 c107 c108 c109
private def c111 : Certificate 15 105 := .bad {6,7,8}
private def c112 : Certificate 15 105 := .split 8 c100 c110 c111
private def c113 : Certificate 15 105 := .bad {6,7,8}
private def c114 : Certificate 15 105 := .bad {0,7,11}
private def c115 : Certificate 15 105 := .bad {1,8,12}
private def c116 : Certificate 15 105 := .bad {6,7,14}
private def c117 : Certificate 15 105 := .bad {6,7,14}
private def c118 : Certificate 15 105 := .leaf 85
private def c119 : Certificate 15 105 := .split 14 c116 c117 c118
private def c120 : Certificate 15 105 := .bad {1,8,12}
private def c121 : Certificate 15 105 := .split 12 c115 c119 c120
private def c122 : Certificate 15 105 := .bad {0,7,11}
private def c123 : Certificate 15 105 := .split 11 c114 c121 c122
private def c124 : Certificate 15 105 := .bad {6,7,8}
private def c125 : Certificate 15 105 := .split 8 c113 c123 c124
private def c126 : Certificate 15 105 := .bad {0,7,11}
private def c127 : Certificate 15 105 := .bad {0,7,11}
private def c128 : Certificate 15 105 := .leaf 48
private def c129 : Certificate 15 105 := .bad {1,8,12}
private def c130 : Certificate 15 105 := .bad {1,8,12}
private def c131 : Certificate 15 105 := .split 12 c128 c129 c130
private def c132 : Certificate 15 105 := .bad {1,8,12}
private def c133 : Certificate 15 105 := .leaf 34
private def c134 : Certificate 15 105 := .bad {1,8,12}
private def c135 : Certificate 15 105 := .split 12 c132 c133 c134
private def c136 : Certificate 15 105 := .bad {1,8,12}
private def c137 : Certificate 15 105 := .bad {1,8,12}
private def c138 : Certificate 15 105 := .leaf 16
private def c139 : Certificate 15 105 := .split 12 c136 c137 c138
private def c140 : Certificate 15 105 := .split 8 c131 c135 c139
private def c141 : Certificate 15 105 := .bad {6,7,14}
private def c142 : Certificate 15 105 := .bad {6,7,14}
private def c143 : Certificate 15 105 := .split 14 c140 c141 c142
private def c144 : Certificate 15 105 := .split 11 c126 c127 c143
private def c145 : Certificate 15 105 := .split 7 c112 c125 c144
private def c146 : Certificate 15 105 := .split 10 c98 c99 c145
private def c147 : Certificate 15 105 := .split 6 c42 c97 c146
private def c148 : Certificate 15 105 := .bad {0,2,7}
private def c149 : Certificate 15 105 := .bad {0,2,7}
private def c150 : Certificate 15 105 := .bad {1,2,8}
private def c151 : Certificate 15 105 := .bad {1,2,8}
private def c152 : Certificate 15 105 := .bad {0,2,11}
private def c153 : Certificate 15 105 := .bad {0,2,11}
private def c154 : Certificate 15 105 := .bad {1,2,12}
private def c155 : Certificate 15 105 := .bad {1,2,12}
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
private def c178 : Certificate 15 105 := .split 12 c154 c155 c177
private def c179 : Certificate 15 105 := .split 11 c152 c153 c178
private def c180 : Certificate 15 105 := .split 8 c150 c151 c179
private def c181 : Certificate 15 105 := .split 7 c148 c149 c180
private def c182 : Certificate 15 105 := .bad {0,2,7}
private def c183 : Certificate 15 105 := .bad {0,2,7}
private def c184 : Certificate 15 105 := .bad {1,2,8}
private def c185 : Certificate 15 105 := .bad {1,2,8}
private def c186 : Certificate 15 105 := .bad {0,2,11}
private def c187 : Certificate 15 105 := .bad {0,2,11}
private def c188 : Certificate 15 105 := .bad {1,2,12}
private def c189 : Certificate 15 105 := .bad {1,2,12}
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
private def c212 : Certificate 15 105 := .split 12 c188 c189 c211
private def c213 : Certificate 15 105 := .split 11 c186 c187 c212
private def c214 : Certificate 15 105 := .split 8 c184 c185 c213
private def c215 : Certificate 15 105 := .split 7 c182 c183 c214
private def c216 : Certificate 15 105 := .split 2 c147 c181 c215
private def c217 : Certificate 15 105 := .bad {0,1,6}
private def c218 : Certificate 15 105 := .bad {0,1,6}
private def c219 : Certificate 15 105 := .bad {0,1,10}
private def c220 : Certificate 15 105 := .bad {0,1,10}
private def c221 : Certificate 15 105 := .bad {1,2,8}
private def c222 : Certificate 15 105 := .bad {1,2,12}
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
private def c245 : Certificate 15 105 := .bad {1,2,12}
private def c246 : Certificate 15 105 := .split 12 c222 c244 c245
private def c247 : Certificate 15 105 := .bad {1,2,8}
private def c248 : Certificate 15 105 := .split 8 c221 c246 c247
private def c249 : Certificate 15 105 := .bad {0,2,7}
private def c250 : Certificate 15 105 := .bad {0,2,7}
private def c251 : Certificate 15 105 := .bad {0,2,11}
private def c252 : Certificate 15 105 := .bad {0,2,11}
private def c253 : Certificate 15 105 := .leaf 57
private def c254 : Certificate 15 105 := .leaf 36
private def c255 : Certificate 15 105 := .leaf 96
private def c256 : Certificate 15 105 := .split 12 c253 c254 c255
private def c257 : Certificate 15 105 := .bad {6,7,14}
private def c258 : Certificate 15 105 := .bad {6,7,14}
private def c259 : Certificate 15 105 := .split 14 c256 c257 c258
private def c260 : Certificate 15 105 := .split 11 c251 c252 c259
private def c261 : Certificate 15 105 := .bad {1,2,8}
private def c262 : Certificate 15 105 := .bad {1,2,8}
private def c263 : Certificate 15 105 := .split 8 c260 c261 c262
private def c264 : Certificate 15 105 := .split 7 c249 c250 c263
private def c265 : Certificate 15 105 := .bad {0,2,7}
private def c266 : Certificate 15 105 := .bad {0,2,7}
private def c267 : Certificate 15 105 := .bad {1,2,8}
private def c268 : Certificate 15 105 := .bad {1,2,8}
private def c269 : Certificate 15 105 := .bad {0,2,11}
private def c270 : Certificate 15 105 := .bad {0,2,11}
private def c271 : Certificate 15 105 := .bad {1,2,12}
private def c272 : Certificate 15 105 := .leaf 5
private def c273 : Certificate 15 105 := .bad {6,7,14}
private def c274 : Certificate 15 105 := .bad {6,7,14}
private def c275 : Certificate 15 105 := .split 14 c272 c273 c274
private def c276 : Certificate 15 105 := .bad {1,2,12}
private def c277 : Certificate 15 105 := .split 12 c271 c275 c276
private def c278 : Certificate 15 105 := .split 11 c269 c270 c277
private def c279 : Certificate 15 105 := .split 8 c267 c268 c278
private def c280 : Certificate 15 105 := .split 7 c265 c266 c279
private def c281 : Certificate 15 105 := .split 2 c248 c264 c280
private def c282 : Certificate 15 105 := .split 10 c219 c220 c281
private def c283 : Certificate 15 105 := .split 6 c217 c218 c282
private def c284 : Certificate 15 105 := .bad {0,1,6}
private def c285 : Certificate 15 105 := .bad {0,1,6}
private def c286 : Certificate 15 105 := .bad {0,1,10}
private def c287 : Certificate 15 105 := .bad {0,1,10}
private def c288 : Certificate 15 105 := .bad {1,2,8}
private def c289 : Certificate 15 105 := .bad {1,2,12}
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
private def c312 : Certificate 15 105 := .bad {1,2,12}
private def c313 : Certificate 15 105 := .split 12 c289 c311 c312
private def c314 : Certificate 15 105 := .bad {1,2,8}
private def c315 : Certificate 15 105 := .split 8 c288 c313 c314
private def c316 : Certificate 15 105 := .bad {0,2,7}
private def c317 : Certificate 15 105 := .bad {0,2,7}
private def c318 : Certificate 15 105 := .bad {1,2,8}
private def c319 : Certificate 15 105 := .bad {0,2,11}
private def c320 : Certificate 15 105 := .bad {0,2,11}
private def c321 : Certificate 15 105 := .bad {1,2,12}
private def c322 : Certificate 15 105 := .bad {1,2,12}
private def c323 : Certificate 15 105 := .leaf 95
private def c324 : Certificate 15 105 := .bad {6,7,14}
private def c325 : Certificate 15 105 := .bad {6,7,14}
private def c326 : Certificate 15 105 := .split 14 c323 c324 c325
private def c327 : Certificate 15 105 := .split 12 c321 c322 c326
private def c328 : Certificate 15 105 := .split 11 c319 c320 c327
private def c329 : Certificate 15 105 := .bad {1,2,8}
private def c330 : Certificate 15 105 := .split 8 c318 c328 c329
private def c331 : Certificate 15 105 := .split 7 c316 c317 c330
private def c332 : Certificate 15 105 := .bad {0,2,7}
private def c333 : Certificate 15 105 := .bad {0,2,7}
private def c334 : Certificate 15 105 := .bad {0,2,11}
private def c335 : Certificate 15 105 := .bad {0,2,11}
private def c336 : Certificate 15 105 := .leaf 45
private def c337 : Certificate 15 105 := .leaf 24
private def c338 : Certificate 15 105 := .leaf 6
private def c339 : Certificate 15 105 := .split 8 c336 c337 c338
private def c340 : Certificate 15 105 := .bad {6,7,14}
private def c341 : Certificate 15 105 := .bad {6,7,14}
private def c342 : Certificate 15 105 := .split 14 c339 c340 c341
private def c343 : Certificate 15 105 := .bad {1,2,12}
private def c344 : Certificate 15 105 := .bad {1,2,12}
private def c345 : Certificate 15 105 := .split 12 c342 c343 c344
private def c346 : Certificate 15 105 := .split 11 c334 c335 c345
private def c347 : Certificate 15 105 := .split 7 c332 c333 c346
private def c348 : Certificate 15 105 := .split 2 c315 c331 c347
private def c349 : Certificate 15 105 := .split 10 c286 c287 c348
private def c350 : Certificate 15 105 := .split 6 c284 c285 c349
private def c351 : Certificate 15 105 := .split 1 c216 c283 c350
private def c352 : Certificate 15 105 := .bad {0,1,6}
private def c353 : Certificate 15 105 := .bad {0,1,10}
private def c354 : Certificate 15 105 := .bad {0,2,7}
private def c355 : Certificate 15 105 := .bad {0,2,11}
private def c356 : Certificate 15 105 := .leaf 54
private def c357 : Certificate 15 105 := .bad {6,8,14}
private def c358 : Certificate 15 105 := .bad {6,8,14}
private def c359 : Certificate 15 105 := .split 14 c356 c357 c358
private def c360 : Certificate 15 105 := .bad {1,8,12}
private def c361 : Certificate 15 105 := .bad {1,8,12}
private def c362 : Certificate 15 105 := .split 12 c359 c360 c361
private def c363 : Certificate 15 105 := .bad {1,8,12}
private def c364 : Certificate 15 105 := .bad {6,8,14}
private def c365 : Certificate 15 105 := .bad {6,8,14}
private def c366 : Certificate 15 105 := .leaf 81
private def c367 : Certificate 15 105 := .split 14 c364 c365 c366
private def c368 : Certificate 15 105 := .bad {1,8,12}
private def c369 : Certificate 15 105 := .split 12 c363 c367 c368
private def c370 : Certificate 15 105 := .bad {1,8,12}
private def c371 : Certificate 15 105 := .bad {1,8,12}
private def c372 : Certificate 15 105 := .bad {6,8,14}
private def c373 : Certificate 15 105 := .leaf 30
private def c374 : Certificate 15 105 := .bad {6,8,14}
private def c375 : Certificate 15 105 := .split 14 c372 c373 c374
private def c376 : Certificate 15 105 := .split 12 c370 c371 c375
private def c377 : Certificate 15 105 := .split 8 c362 c369 c376
private def c378 : Certificate 15 105 := .bad {0,2,11}
private def c379 : Certificate 15 105 := .split 11 c355 c377 c378
private def c380 : Certificate 15 105 := .bad {0,2,7}
private def c381 : Certificate 15 105 := .split 7 c354 c379 c380
private def c382 : Certificate 15 105 := .bad {1,2,8}
private def c383 : Certificate 15 105 := .bad {1,2,8}
private def c384 : Certificate 15 105 := .bad {1,2,12}
private def c385 : Certificate 15 105 := .bad {1,2,12}
private def c386 : Certificate 15 105 := .bad {6,7,14}
private def c387 : Certificate 15 105 := .leaf 72
private def c388 : Certificate 15 105 := .leaf 39
private def c389 : Certificate 15 105 := .leaf 99
private def c390 : Certificate 15 105 := .split 11 c387 c388 c389
private def c391 : Certificate 15 105 := .bad {6,7,14}
private def c392 : Certificate 15 105 := .split 14 c386 c390 c391
private def c393 : Certificate 15 105 := .split 12 c384 c385 c392
private def c394 : Certificate 15 105 := .split 8 c382 c383 c393
private def c395 : Certificate 15 105 := .bad {0,2,7}
private def c396 : Certificate 15 105 := .bad {0,2,7}
private def c397 : Certificate 15 105 := .split 7 c394 c395 c396
private def c398 : Certificate 15 105 := .bad {0,2,7}
private def c399 : Certificate 15 105 := .bad {0,2,7}
private def c400 : Certificate 15 105 := .bad {1,2,8}
private def c401 : Certificate 15 105 := .bad {1,2,8}
private def c402 : Certificate 15 105 := .bad {0,2,11}
private def c403 : Certificate 15 105 := .bad {1,2,12}
private def c404 : Certificate 15 105 := .bad {1,2,12}
private def c405 : Certificate 15 105 := .bad {6,7,14}
private def c406 : Certificate 15 105 := .leaf 4
private def c407 : Certificate 15 105 := .bad {6,7,14}
private def c408 : Certificate 15 105 := .split 14 c405 c406 c407
private def c409 : Certificate 15 105 := .split 12 c403 c404 c408
private def c410 : Certificate 15 105 := .bad {0,2,11}
private def c411 : Certificate 15 105 := .split 11 c402 c409 c410
private def c412 : Certificate 15 105 := .split 8 c400 c401 c411
private def c413 : Certificate 15 105 := .split 7 c398 c399 c412
private def c414 : Certificate 15 105 := .split 2 c381 c397 c413
private def c415 : Certificate 15 105 := .bad {0,1,10}
private def c416 : Certificate 15 105 := .split 10 c353 c414 c415
private def c417 : Certificate 15 105 := .bad {0,1,6}
private def c418 : Certificate 15 105 := .split 6 c352 c416 c417
private def c419 : Certificate 15 105 := .bad {0,2,7}
private def c420 : Certificate 15 105 := .bad {1,2,8}
private def c421 : Certificate 15 105 := .bad {0,2,11}
private def c422 : Certificate 15 105 := .bad {1,2,12}
private def c423 : Certificate 15 105 := .bad {6,7,14}
private def c424 : Certificate 15 105 := .bad {6,7,14}
private def c425 : Certificate 15 105 := .leaf 75
private def c426 : Certificate 15 105 := .leaf 76
private def c427 : Certificate 15 105 := .leaf 77
private def c428 : Certificate 15 105 := .split 10 c425 c426 c427
private def c429 : Certificate 15 105 := .split 14 c423 c424 c428
private def c430 : Certificate 15 105 := .bad {1,2,12}
private def c431 : Certificate 15 105 := .split 12 c422 c429 c430
private def c432 : Certificate 15 105 := .bad {0,2,11}
private def c433 : Certificate 15 105 := .split 11 c421 c431 c432
private def c434 : Certificate 15 105 := .bad {1,2,8}
private def c435 : Certificate 15 105 := .split 8 c420 c433 c434
private def c436 : Certificate 15 105 := .bad {0,2,7}
private def c437 : Certificate 15 105 := .split 7 c419 c435 c436
private def c438 : Certificate 15 105 := .leaf 53
private def c439 : Certificate 15 105 := .leaf 68
private def c440 : Certificate 15 105 := .leaf 29
private def c441 : Certificate 15 105 := .split 14 c438 c439 c440
private def c442 : Certificate 15 105 := .bad {10,11,12}
private def c443 : Certificate 15 105 := .bad {10,11,12}
private def c444 : Certificate 15 105 := .split 12 c441 c442 c443
private def c445 : Certificate 15 105 := .bad {10,11,12}
private def c446 : Certificate 15 105 := .bad {10,11,14}
private def c447 : Certificate 15 105 := .bad {10,11,14}
private def c448 : Certificate 15 105 := .leaf 18
private def c449 : Certificate 15 105 := .split 14 c446 c447 c448
private def c450 : Certificate 15 105 := .bad {10,11,12}
private def c451 : Certificate 15 105 := .split 12 c445 c449 c450
private def c452 : Certificate 15 105 := .bad {10,11,12}
private def c453 : Certificate 15 105 := .bad {10,11,12}
private def c454 : Certificate 15 105 := .bad {10,11,14}
private def c455 : Certificate 15 105 := .bad {10,11,14}
private def c456 : Certificate 15 105 := .leaf 93
private def c457 : Certificate 15 105 := .split 14 c454 c455 c456
private def c458 : Certificate 15 105 := .split 12 c452 c453 c457
private def c459 : Certificate 15 105 := .split 11 c444 c451 c458
private def c460 : Certificate 15 105 := .bad {10,11,12}
private def c461 : Certificate 15 105 := .bad {10,11,12}
private def c462 : Certificate 15 105 := .bad {10,11,14}
private def c463 : Certificate 15 105 := .leaf 73
private def c464 : Certificate 15 105 := .bad {10,11,14}
private def c465 : Certificate 15 105 := .split 14 c462 c463 c464
private def c466 : Certificate 15 105 := .split 12 c460 c461 c465
private def c467 : Certificate 15 105 := .leaf 49
private def c468 : Certificate 15 105 := .bad {10,12,14}
private def c469 : Certificate 15 105 := .bad {10,12,14}
private def c470 : Certificate 15 105 := .split 14 c467 c468 c469
private def c471 : Certificate 15 105 := .bad {10,12,14}
private def c472 : Certificate 15 105 := .bad {10,12,14}
private def c473 : Certificate 15 105 := .leaf 19
private def c474 : Certificate 15 105 := .split 14 c471 c472 c473
private def c475 : Certificate 15 105 := .bad {10,12,14}
private def c476 : Certificate 15 105 := .leaf 40
private def c477 : Certificate 15 105 := .bad {10,12,14}
private def c478 : Certificate 15 105 := .split 14 c475 c476 c477
private def c479 : Certificate 15 105 := .split 12 c470 c474 c478
private def c480 : Certificate 15 105 := .bad {10,11,12}
private def c481 : Certificate 15 105 := .bad {10,11,12}
private def c482 : Certificate 15 105 := .bad {10,11,14}
private def c483 : Certificate 15 105 := .leaf 100
private def c484 : Certificate 15 105 := .bad {10,11,14}
private def c485 : Certificate 15 105 := .split 14 c482 c483 c484
private def c486 : Certificate 15 105 := .split 12 c480 c481 c485
private def c487 : Certificate 15 105 := .split 11 c466 c479 c486
private def c488 : Certificate 15 105 := .bad {10,11,12}
private def c489 : Certificate 15 105 := .bad {10,11,14}
private def c490 : Certificate 15 105 := .leaf 64
private def c491 : Certificate 15 105 := .bad {10,11,14}
private def c492 : Certificate 15 105 := .split 14 c489 c490 c491
private def c493 : Certificate 15 105 := .bad {10,11,12}
private def c494 : Certificate 15 105 := .split 12 c488 c492 c493
private def c495 : Certificate 15 105 := .bad {10,11,12}
private def c496 : Certificate 15 105 := .bad {10,11,14}
private def c497 : Certificate 15 105 := .bad {10,11,14}
private def c498 : Certificate 15 105 := .leaf 20
private def c499 : Certificate 15 105 := .split 14 c496 c497 c498
private def c500 : Certificate 15 105 := .bad {10,11,12}
private def c501 : Certificate 15 105 := .split 12 c495 c499 c500
private def c502 : Certificate 15 105 := .leaf 58
private def c503 : Certificate 15 105 := .leaf 37
private def c504 : Certificate 15 105 := .leaf 97
private def c505 : Certificate 15 105 := .split 12 c502 c503 c504
private def c506 : Certificate 15 105 := .bad {10,11,14}
private def c507 : Certificate 15 105 := .bad {10,11,14}
private def c508 : Certificate 15 105 := .split 14 c505 c506 c507
private def c509 : Certificate 15 105 := .split 11 c494 c501 c508
private def c510 : Certificate 15 105 := .split 10 c459 c487 c509
private def c511 : Certificate 15 105 := .bad {1,2,8}
private def c512 : Certificate 15 105 := .bad {1,2,8}
private def c513 : Certificate 15 105 := .split 8 c510 c511 c512
private def c514 : Certificate 15 105 := .bad {0,2,7}
private def c515 : Certificate 15 105 := .bad {0,2,7}
private def c516 : Certificate 15 105 := .split 7 c513 c514 c515
private def c517 : Certificate 15 105 := .bad {0,2,7}
private def c518 : Certificate 15 105 := .bad {0,2,7}
private def c519 : Certificate 15 105 := .bad {1,2,8}
private def c520 : Certificate 15 105 := .bad {1,2,8}
private def c521 : Certificate 15 105 := .bad {0,2,11}
private def c522 : Certificate 15 105 := .bad {1,2,12}
private def c523 : Certificate 15 105 := .bad {6,7,14}
private def c524 : Certificate 15 105 := .bad {6,7,14}
private def c525 : Certificate 15 105 := .leaf 12
private def c526 : Certificate 15 105 := .leaf 13
private def c527 : Certificate 15 105 := .leaf 14
private def c528 : Certificate 15 105 := .split 10 c525 c526 c527
private def c529 : Certificate 15 105 := .split 14 c523 c524 c528
private def c530 : Certificate 15 105 := .bad {1,2,12}
private def c531 : Certificate 15 105 := .split 12 c522 c529 c530
private def c532 : Certificate 15 105 := .bad {0,2,11}
private def c533 : Certificate 15 105 := .split 11 c521 c531 c532
private def c534 : Certificate 15 105 := .split 8 c519 c520 c533
private def c535 : Certificate 15 105 := .split 7 c517 c518 c534
private def c536 : Certificate 15 105 := .split 2 c437 c516 c535
private def c537 : Certificate 15 105 := .bad {0,1,6}
private def c538 : Certificate 15 105 := .bad {0,1,6}
private def c539 : Certificate 15 105 := .split 6 c536 c537 c538
private def c540 : Certificate 15 105 := .bad {0,1,6}
private def c541 : Certificate 15 105 := .bad {0,1,6}
private def c542 : Certificate 15 105 := .bad {0,1,10}
private def c543 : Certificate 15 105 := .bad {0,2,7}
private def c544 : Certificate 15 105 := .bad {1,2,8}
private def c545 : Certificate 15 105 := .bad {0,2,11}
private def c546 : Certificate 15 105 := .bad {1,2,12}
private def c547 : Certificate 15 105 := .bad {6,7,14}
private def c548 : Certificate 15 105 := .bad {6,7,14}
private def c549 : Certificate 15 105 := .leaf 80
private def c550 : Certificate 15 105 := .split 14 c547 c548 c549
private def c551 : Certificate 15 105 := .bad {1,2,12}
private def c552 : Certificate 15 105 := .split 12 c546 c550 c551
private def c553 : Certificate 15 105 := .bad {0,2,11}
private def c554 : Certificate 15 105 := .split 11 c545 c552 c553
private def c555 : Certificate 15 105 := .bad {1,2,8}
private def c556 : Certificate 15 105 := .split 8 c544 c554 c555
private def c557 : Certificate 15 105 := .bad {0,2,7}
private def c558 : Certificate 15 105 := .split 7 c543 c556 c557
private def c559 : Certificate 15 105 := .bad {1,2,8}
private def c560 : Certificate 15 105 := .bad {1,2,12}
private def c561 : Certificate 15 105 := .bad {1,2,12}
private def c562 : Certificate 15 105 := .bad {6,7,14}
private def c563 : Certificate 15 105 := .leaf 74
private def c564 : Certificate 15 105 := .leaf 41
private def c565 : Certificate 15 105 := .leaf 101
private def c566 : Certificate 15 105 := .split 11 c563 c564 c565
private def c567 : Certificate 15 105 := .bad {6,7,14}
private def c568 : Certificate 15 105 := .split 14 c562 c566 c567
private def c569 : Certificate 15 105 := .split 12 c560 c561 c568
private def c570 : Certificate 15 105 := .bad {1,2,8}
private def c571 : Certificate 15 105 := .split 8 c559 c569 c570
private def c572 : Certificate 15 105 := .bad {0,2,7}
private def c573 : Certificate 15 105 := .bad {0,2,7}
private def c574 : Certificate 15 105 := .split 7 c571 c572 c573
private def c575 : Certificate 15 105 := .bad {0,2,7}
private def c576 : Certificate 15 105 := .bad {0,2,7}
private def c577 : Certificate 15 105 := .bad {0,2,11}
private def c578 : Certificate 15 105 := .leaf 47
private def c579 : Certificate 15 105 := .leaf 26
private def c580 : Certificate 15 105 := .leaf 8
private def c581 : Certificate 15 105 := .split 8 c578 c579 c580
private def c582 : Certificate 15 105 := .bad {6,7,14}
private def c583 : Certificate 15 105 := .bad {6,7,14}
private def c584 : Certificate 15 105 := .split 14 c581 c582 c583
private def c585 : Certificate 15 105 := .bad {1,2,12}
private def c586 : Certificate 15 105 := .bad {1,2,12}
private def c587 : Certificate 15 105 := .split 12 c584 c585 c586
private def c588 : Certificate 15 105 := .bad {0,2,11}
private def c589 : Certificate 15 105 := .split 11 c577 c587 c588
private def c590 : Certificate 15 105 := .split 7 c575 c576 c589
private def c591 : Certificate 15 105 := .split 2 c558 c574 c590
private def c592 : Certificate 15 105 := .bad {0,1,10}
private def c593 : Certificate 15 105 := .split 10 c542 c591 c592
private def c594 : Certificate 15 105 := .split 6 c540 c541 c593
private def c595 : Certificate 15 105 := .split 1 c418 c539 c594
private def c596 : Certificate 15 105 := .bad {0,1,6}
private def c597 : Certificate 15 105 := .bad {0,1,10}
private def c598 : Certificate 15 105 := .bad {0,2,7}
private def c599 : Certificate 15 105 := .bad {0,2,11}
private def c600 : Certificate 15 105 := .leaf 56
private def c601 : Certificate 15 105 := .bad {6,8,14}
private def c602 : Certificate 15 105 := .bad {6,8,14}
private def c603 : Certificate 15 105 := .split 14 c600 c601 c602
private def c604 : Certificate 15 105 := .bad {1,8,12}
private def c605 : Certificate 15 105 := .bad {1,8,12}
private def c606 : Certificate 15 105 := .split 12 c603 c604 c605
private def c607 : Certificate 15 105 := .bad {1,8,12}
private def c608 : Certificate 15 105 := .bad {6,8,14}
private def c609 : Certificate 15 105 := .bad {6,8,14}
private def c610 : Certificate 15 105 := .leaf 83
private def c611 : Certificate 15 105 := .split 14 c608 c609 c610
private def c612 : Certificate 15 105 := .bad {1,8,12}
private def c613 : Certificate 15 105 := .split 12 c607 c611 c612
private def c614 : Certificate 15 105 := .bad {1,8,12}
private def c615 : Certificate 15 105 := .bad {1,8,12}
private def c616 : Certificate 15 105 := .bad {6,8,14}
private def c617 : Certificate 15 105 := .leaf 32
private def c618 : Certificate 15 105 := .bad {6,8,14}
private def c619 : Certificate 15 105 := .split 14 c616 c617 c618
private def c620 : Certificate 15 105 := .split 12 c614 c615 c619
private def c621 : Certificate 15 105 := .split 8 c606 c613 c620
private def c622 : Certificate 15 105 := .bad {0,2,11}
private def c623 : Certificate 15 105 := .split 11 c599 c621 c622
private def c624 : Certificate 15 105 := .bad {0,2,7}
private def c625 : Certificate 15 105 := .split 7 c598 c623 c624
private def c626 : Certificate 15 105 := .bad {0,2,7}
private def c627 : Certificate 15 105 := .bad {1,2,8}
private def c628 : Certificate 15 105 := .bad {1,2,8}
private def c629 : Certificate 15 105 := .bad {0,2,11}
private def c630 : Certificate 15 105 := .bad {0,2,11}
private def c631 : Certificate 15 105 := .bad {1,2,12}
private def c632 : Certificate 15 105 := .bad {1,2,12}
private def c633 : Certificate 15 105 := .bad {6,8,14}
private def c634 : Certificate 15 105 := .leaf 94
private def c635 : Certificate 15 105 := .bad {6,8,14}
private def c636 : Certificate 15 105 := .split 14 c633 c634 c635
private def c637 : Certificate 15 105 := .split 12 c631 c632 c636
private def c638 : Certificate 15 105 := .split 11 c629 c630 c637
private def c639 : Certificate 15 105 := .split 8 c627 c628 c638
private def c640 : Certificate 15 105 := .bad {0,2,7}
private def c641 : Certificate 15 105 := .split 7 c626 c639 c640
private def c642 : Certificate 15 105 := .bad {1,2,8}
private def c643 : Certificate 15 105 := .bad {1,2,8}
private def c644 : Certificate 15 105 := .bad {1,2,12}
private def c645 : Certificate 15 105 := .bad {1,2,12}
private def c646 : Certificate 15 105 := .bad {6,8,14}
private def c647 : Certificate 15 105 := .leaf 60
private def c648 : Certificate 15 105 := .leaf 21
private def c649 : Certificate 15 105 := .leaf 9
private def c650 : Certificate 15 105 := .split 7 c647 c648 c649
private def c651 : Certificate 15 105 := .bad {6,8,14}
private def c652 : Certificate 15 105 := .split 14 c646 c650 c651
private def c653 : Certificate 15 105 := .split 12 c644 c645 c652
private def c654 : Certificate 15 105 := .bad {0,2,11}
private def c655 : Certificate 15 105 := .bad {0,2,11}
private def c656 : Certificate 15 105 := .split 11 c653 c654 c655
private def c657 : Certificate 15 105 := .split 8 c642 c643 c656
private def c658 : Certificate 15 105 := .split 2 c625 c641 c657
private def c659 : Certificate 15 105 := .bad {0,1,10}
private def c660 : Certificate 15 105 := .split 10 c597 c658 c659
private def c661 : Certificate 15 105 := .bad {0,1,6}
private def c662 : Certificate 15 105 := .split 6 c596 c660 c661
private def c663 : Certificate 15 105 := .bad {0,1,6}
private def c664 : Certificate 15 105 := .bad {0,1,10}
private def c665 : Certificate 15 105 := .bad {0,1,10}
private def c666 : Certificate 15 105 := .bad {0,2,7}
private def c667 : Certificate 15 105 := .bad {1,2,8}
private def c668 : Certificate 15 105 := .bad {0,2,11}
private def c669 : Certificate 15 105 := .bad {1,2,12}
private def c670 : Certificate 15 105 := .bad {6,8,14}
private def c671 : Certificate 15 105 := .bad {6,8,14}
private def c672 : Certificate 15 105 := .leaf 79
private def c673 : Certificate 15 105 := .split 14 c670 c671 c672
private def c674 : Certificate 15 105 := .bad {1,2,12}
private def c675 : Certificate 15 105 := .split 12 c669 c673 c674
private def c676 : Certificate 15 105 := .bad {0,2,11}
private def c677 : Certificate 15 105 := .split 11 c668 c675 c676
private def c678 : Certificate 15 105 := .bad {1,2,8}
private def c679 : Certificate 15 105 := .split 8 c667 c677 c678
private def c680 : Certificate 15 105 := .bad {0,2,7}
private def c681 : Certificate 15 105 := .split 7 c666 c679 c680
private def c682 : Certificate 15 105 := .bad {0,2,7}
private def c683 : Certificate 15 105 := .bad {0,2,11}
private def c684 : Certificate 15 105 := .bad {0,2,11}
private def c685 : Certificate 15 105 := .leaf 59
private def c686 : Certificate 15 105 := .leaf 38
private def c687 : Certificate 15 105 := .leaf 98
private def c688 : Certificate 15 105 := .split 12 c685 c686 c687
private def c689 : Certificate 15 105 := .bad {6,8,14}
private def c690 : Certificate 15 105 := .bad {6,8,14}
private def c691 : Certificate 15 105 := .split 14 c688 c689 c690
private def c692 : Certificate 15 105 := .split 11 c683 c684 c691
private def c693 : Certificate 15 105 := .bad {1,2,8}
private def c694 : Certificate 15 105 := .bad {1,2,8}
private def c695 : Certificate 15 105 := .split 8 c692 c693 c694
private def c696 : Certificate 15 105 := .bad {0,2,7}
private def c697 : Certificate 15 105 := .split 7 c682 c695 c696
private def c698 : Certificate 15 105 := .bad {1,2,8}
private def c699 : Certificate 15 105 := .bad {1,2,8}
private def c700 : Certificate 15 105 := .bad {1,2,12}
private def c701 : Certificate 15 105 := .bad {6,8,14}
private def c702 : Certificate 15 105 := .leaf 62
private def c703 : Certificate 15 105 := .leaf 23
private def c704 : Certificate 15 105 := .leaf 11
private def c705 : Certificate 15 105 := .split 7 c702 c703 c704
private def c706 : Certificate 15 105 := .bad {6,8,14}
private def c707 : Certificate 15 105 := .split 14 c701 c705 c706
private def c708 : Certificate 15 105 := .bad {1,2,12}
private def c709 : Certificate 15 105 := .split 12 c700 c707 c708
private def c710 : Certificate 15 105 := .bad {0,2,11}
private def c711 : Certificate 15 105 := .bad {0,2,11}
private def c712 : Certificate 15 105 := .split 11 c709 c710 c711
private def c713 : Certificate 15 105 := .split 8 c698 c699 c712
private def c714 : Certificate 15 105 := .split 2 c681 c697 c713
private def c715 : Certificate 15 105 := .split 10 c664 c665 c714
private def c716 : Certificate 15 105 := .bad {0,1,6}
private def c717 : Certificate 15 105 := .split 6 c663 c715 c716
private def c718 : Certificate 15 105 := .bad {0,2,7}
private def c719 : Certificate 15 105 := .bad {1,2,8}
private def c720 : Certificate 15 105 := .bad {0,2,11}
private def c721 : Certificate 15 105 := .bad {1,2,12}
private def c722 : Certificate 15 105 := .bad {7,8,14}
private def c723 : Certificate 15 105 := .bad {7,8,14}
private def c724 : Certificate 15 105 := .leaf 87
private def c725 : Certificate 15 105 := .leaf 88
private def c726 : Certificate 15 105 := .leaf 89
private def c727 : Certificate 15 105 := .split 6 c724 c725 c726
private def c728 : Certificate 15 105 := .split 14 c722 c723 c727
private def c729 : Certificate 15 105 := .bad {1,2,12}
private def c730 : Certificate 15 105 := .split 12 c721 c728 c729
private def c731 : Certificate 15 105 := .bad {0,2,11}
private def c732 : Certificate 15 105 := .split 11 c720 c730 c731
private def c733 : Certificate 15 105 := .bad {1,2,8}
private def c734 : Certificate 15 105 := .split 8 c719 c732 c733
private def c735 : Certificate 15 105 := .bad {0,2,7}
private def c736 : Certificate 15 105 := .split 7 c718 c734 c735
private def c737 : Certificate 15 105 := .bad {0,2,7}
private def c738 : Certificate 15 105 := .bad {1,2,8}
private def c739 : Certificate 15 105 := .bad {0,2,11}
private def c740 : Certificate 15 105 := .bad {0,2,11}
private def c741 : Certificate 15 105 := .bad {1,2,12}
private def c742 : Certificate 15 105 := .bad {1,2,12}
private def c743 : Certificate 15 105 := .bad {7,8,14}
private def c744 : Certificate 15 105 := .bad {7,8,14}
private def c745 : Certificate 15 105 := .leaf 102
private def c746 : Certificate 15 105 := .leaf 103
private def c747 : Certificate 15 105 := .leaf 104
private def c748 : Certificate 15 105 := .split 6 c745 c746 c747
private def c749 : Certificate 15 105 := .split 14 c743 c744 c748
private def c750 : Certificate 15 105 := .split 12 c741 c742 c749
private def c751 : Certificate 15 105 := .split 11 c739 c740 c750
private def c752 : Certificate 15 105 := .bad {1,2,8}
private def c753 : Certificate 15 105 := .split 8 c738 c751 c752
private def c754 : Certificate 15 105 := .bad {0,2,7}
private def c755 : Certificate 15 105 := .split 7 c737 c753 c754
private def c756 : Certificate 15 105 := .leaf 51
private def c757 : Certificate 15 105 := .leaf 66
private def c758 : Certificate 15 105 := .leaf 27
private def c759 : Certificate 15 105 := .split 14 c756 c757 c758
private def c760 : Certificate 15 105 := .bad {6,7,8}
private def c761 : Certificate 15 105 := .bad {6,7,8}
private def c762 : Certificate 15 105 := .split 8 c759 c760 c761
private def c763 : Certificate 15 105 := .bad {6,7,8}
private def c764 : Certificate 15 105 := .bad {6,7,14}
private def c765 : Certificate 15 105 := .bad {6,7,14}
private def c766 : Certificate 15 105 := .leaf 42
private def c767 : Certificate 15 105 := .split 14 c764 c765 c766
private def c768 : Certificate 15 105 := .bad {6,7,8}
private def c769 : Certificate 15 105 := .split 8 c763 c767 c768
private def c770 : Certificate 15 105 := .bad {6,7,8}
private def c771 : Certificate 15 105 := .bad {6,7,8}
private def c772 : Certificate 15 105 := .bad {6,7,14}
private def c773 : Certificate 15 105 := .bad {6,7,14}
private def c774 : Certificate 15 105 := .leaf 3
private def c775 : Certificate 15 105 := .split 14 c772 c773 c774
private def c776 : Certificate 15 105 := .split 8 c770 c771 c775
private def c777 : Certificate 15 105 := .split 7 c762 c769 c776
private def c778 : Certificate 15 105 := .bad {6,7,8}
private def c779 : Certificate 15 105 := .bad {6,7,8}
private def c780 : Certificate 15 105 := .bad {6,7,14}
private def c781 : Certificate 15 105 := .leaf 61
private def c782 : Certificate 15 105 := .bad {6,7,14}
private def c783 : Certificate 15 105 := .split 14 c780 c781 c782
private def c784 : Certificate 15 105 := .split 8 c778 c779 c783
private def c785 : Certificate 15 105 := .leaf 50
private def c786 : Certificate 15 105 := .bad {6,8,14}
private def c787 : Certificate 15 105 := .bad {6,8,14}
private def c788 : Certificate 15 105 := .split 14 c785 c786 c787
private def c789 : Certificate 15 105 := .bad {6,8,14}
private def c790 : Certificate 15 105 := .bad {6,8,14}
private def c791 : Certificate 15 105 := .leaf 43
private def c792 : Certificate 15 105 := .split 14 c789 c790 c791
private def c793 : Certificate 15 105 := .bad {6,8,14}
private def c794 : Certificate 15 105 := .leaf 22
private def c795 : Certificate 15 105 := .bad {6,8,14}
private def c796 : Certificate 15 105 := .split 14 c793 c794 c795
private def c797 : Certificate 15 105 := .split 8 c788 c792 c796
private def c798 : Certificate 15 105 := .bad {6,7,8}
private def c799 : Certificate 15 105 := .bad {6,7,8}
private def c800 : Certificate 15 105 := .bad {6,7,14}
private def c801 : Certificate 15 105 := .leaf 10
private def c802 : Certificate 15 105 := .bad {6,7,14}
private def c803 : Certificate 15 105 := .split 14 c800 c801 c802
private def c804 : Certificate 15 105 := .split 8 c798 c799 c803
private def c805 : Certificate 15 105 := .split 7 c784 c797 c804
private def c806 : Certificate 15 105 := .bad {6,7,8}
private def c807 : Certificate 15 105 := .bad {6,7,14}
private def c808 : Certificate 15 105 := .leaf 65
private def c809 : Certificate 15 105 := .bad {6,7,14}
private def c810 : Certificate 15 105 := .split 14 c807 c808 c809
private def c811 : Certificate 15 105 := .bad {6,7,8}
private def c812 : Certificate 15 105 := .split 8 c806 c810 c811
private def c813 : Certificate 15 105 := .bad {6,7,8}
private def c814 : Certificate 15 105 := .bad {6,7,14}
private def c815 : Certificate 15 105 := .bad {6,7,14}
private def c816 : Certificate 15 105 := .leaf 44
private def c817 : Certificate 15 105 := .split 14 c814 c815 c816
private def c818 : Certificate 15 105 := .bad {6,7,8}
private def c819 : Certificate 15 105 := .split 8 c813 c817 c818
private def c820 : Certificate 15 105 := .leaf 46
private def c821 : Certificate 15 105 := .leaf 25
private def c822 : Certificate 15 105 := .leaf 7
private def c823 : Certificate 15 105 := .split 8 c820 c821 c822
private def c824 : Certificate 15 105 := .bad {6,7,14}
private def c825 : Certificate 15 105 := .bad {6,7,14}
private def c826 : Certificate 15 105 := .split 14 c823 c824 c825
private def c827 : Certificate 15 105 := .split 7 c812 c819 c826
private def c828 : Certificate 15 105 := .split 6 c777 c805 c827
private def c829 : Certificate 15 105 := .bad {1,2,12}
private def c830 : Certificate 15 105 := .bad {1,2,12}
private def c831 : Certificate 15 105 := .split 12 c828 c829 c830
private def c832 : Certificate 15 105 := .bad {0,2,11}
private def c833 : Certificate 15 105 := .bad {0,2,11}
private def c834 : Certificate 15 105 := .split 11 c831 c832 c833
private def c835 : Certificate 15 105 := .split 2 c736 c755 c834
private def c836 : Certificate 15 105 := .bad {0,1,10}
private def c837 : Certificate 15 105 := .bad {0,1,10}
private def c838 : Certificate 15 105 := .split 10 c835 c836 c837
private def c839 : Certificate 15 105 := .split 1 c662 c717 c838
private def c840 : Certificate 15 105 := .split 0 c351 c595 c839

def SixAnchor2Certificate : Certificate 15 105 := c840

private def p840 : Fin 15 → Option (Fin 3) := fun _ => none
private def p351 : Fin 15 → Option (Fin 3) := Function.update p840 0 (some 0)
private def p216 : Fin 15 → Option (Fin 3) := Function.update p351 1 (some 0)
private def p147 : Fin 15 → Option (Fin 3) := Function.update p216 2 (some 0)
private def p42 : Fin 15 → Option (Fin 3) := Function.update p147 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked42 : checkCertificateUsing sixRows domain allow p42 c42 = true := by
  decide +kernel

private def p97 : Fin 15 → Option (Fin 3) := Function.update p147 6 (some 1)
private def p43 : Fin 15 → Option (Fin 3) := Function.update p97 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked43 : checkCertificateUsing sixRows domain allow p43 c43 = true := by
  decide +kernel

private def p95 : Fin 15 → Option (Fin 3) := Function.update p97 10 (some 1)
private def p56 : Fin 15 → Option (Fin 3) := Function.update p95 7 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked56 : checkCertificateUsing sixRows domain allow p56 c56 = true := by
  decide +kernel

private def p81 : Fin 15 → Option (Fin 3) := Function.update p95 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked81 : checkCertificateUsing sixRows domain allow p81 c81 = true := by
  decide +kernel

private def p94 : Fin 15 → Option (Fin 3) := Function.update p95 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked94 : checkCertificateUsing sixRows domain allow p94 c94 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked95 : checkCertificateUsing sixRows domain allow p95 c95 = true := by
  change (checkCertificateUsing sixRows domain allow p56 c56 && checkCertificateUsing sixRows domain allow p81 c81 && checkCertificateUsing sixRows domain allow p94 c94) = true
  simp only [checked56, checked81, checked94] <;> rfl

private def p96 : Fin 15 → Option (Fin 3) := Function.update p97 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked96 : checkCertificateUsing sixRows domain allow p96 c96 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked97 : checkCertificateUsing sixRows domain allow p97 c97 = true := by
  change (checkCertificateUsing sixRows domain allow p43 c43 && checkCertificateUsing sixRows domain allow p95 c95 && checkCertificateUsing sixRows domain allow p96 c96) = true
  simp only [checked43, checked95, checked96] <;> rfl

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
  change (checkCertificateUsing sixRows domain allow p42 c42 && checkCertificateUsing sixRows domain allow p97 c97 && checkCertificateUsing sixRows domain allow p146 c146) = true
  simp only [checked42, checked97, checked146] <;> rfl

private def p181 : Fin 15 → Option (Fin 3) := Function.update p216 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked181 : checkCertificateUsing sixRows domain allow p181 c181 = true := by
  decide +kernel

private def p215 : Fin 15 → Option (Fin 3) := Function.update p216 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked215 : checkCertificateUsing sixRows domain allow p215 c215 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked216 : checkCertificateUsing sixRows domain allow p216 c216 = true := by
  change (checkCertificateUsing sixRows domain allow p147 c147 && checkCertificateUsing sixRows domain allow p181 c181 && checkCertificateUsing sixRows domain allow p215 c215) = true
  simp only [checked147, checked181, checked215] <;> rfl

private def p283 : Fin 15 → Option (Fin 3) := Function.update p351 1 (some 1)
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
private def p248 : Fin 15 → Option (Fin 3) := Function.update p281 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked248 : checkCertificateUsing sixRows domain allow p248 c248 = true := by
  decide +kernel

private def p264 : Fin 15 → Option (Fin 3) := Function.update p281 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked264 : checkCertificateUsing sixRows domain allow p264 c264 = true := by
  decide +kernel

private def p280 : Fin 15 → Option (Fin 3) := Function.update p281 2 (some 2)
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

private def p350 : Fin 15 → Option (Fin 3) := Function.update p351 1 (some 2)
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
private def p315 : Fin 15 → Option (Fin 3) := Function.update p348 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked315 : checkCertificateUsing sixRows domain allow p315 c315 = true := by
  decide +kernel

private def p331 : Fin 15 → Option (Fin 3) := Function.update p348 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked331 : checkCertificateUsing sixRows domain allow p331 c331 = true := by
  decide +kernel

private def p347 : Fin 15 → Option (Fin 3) := Function.update p348 2 (some 2)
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
private def p418 : Fin 15 → Option (Fin 3) := Function.update p595 1 (some 0)
private def p352 : Fin 15 → Option (Fin 3) := Function.update p418 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked352 : checkCertificateUsing sixRows domain allow p352 c352 = true := by
  decide +kernel

private def p416 : Fin 15 → Option (Fin 3) := Function.update p418 6 (some 1)
private def p353 : Fin 15 → Option (Fin 3) := Function.update p416 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked353 : checkCertificateUsing sixRows domain allow p353 c353 = true := by
  decide +kernel

private def p414 : Fin 15 → Option (Fin 3) := Function.update p416 10 (some 1)
private def p381 : Fin 15 → Option (Fin 3) := Function.update p414 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked381 : checkCertificateUsing sixRows domain allow p381 c381 = true := by
  decide +kernel

private def p397 : Fin 15 → Option (Fin 3) := Function.update p414 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked397 : checkCertificateUsing sixRows domain allow p397 c397 = true := by
  decide +kernel

private def p413 : Fin 15 → Option (Fin 3) := Function.update p414 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked413 : checkCertificateUsing sixRows domain allow p413 c413 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked414 : checkCertificateUsing sixRows domain allow p414 c414 = true := by
  change (checkCertificateUsing sixRows domain allow p381 c381 && checkCertificateUsing sixRows domain allow p397 c397 && checkCertificateUsing sixRows domain allow p413 c413) = true
  simp only [checked381, checked397, checked413] <;> rfl

private def p415 : Fin 15 → Option (Fin 3) := Function.update p416 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked415 : checkCertificateUsing sixRows domain allow p415 c415 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked416 : checkCertificateUsing sixRows domain allow p416 c416 = true := by
  change (checkCertificateUsing sixRows domain allow p353 c353 && checkCertificateUsing sixRows domain allow p414 c414 && checkCertificateUsing sixRows domain allow p415 c415) = true
  simp only [checked353, checked414, checked415] <;> rfl

private def p417 : Fin 15 → Option (Fin 3) := Function.update p418 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked417 : checkCertificateUsing sixRows domain allow p417 c417 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked418 : checkCertificateUsing sixRows domain allow p418 c418 = true := by
  change (checkCertificateUsing sixRows domain allow p352 c352 && checkCertificateUsing sixRows domain allow p416 c416 && checkCertificateUsing sixRows domain allow p417 c417) = true
  simp only [checked352, checked416, checked417] <;> rfl

private def p539 : Fin 15 → Option (Fin 3) := Function.update p595 1 (some 1)
private def p536 : Fin 15 → Option (Fin 3) := Function.update p539 6 (some 0)
private def p437 : Fin 15 → Option (Fin 3) := Function.update p536 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked437 : checkCertificateUsing sixRows domain allow p437 c437 = true := by
  decide +kernel

private def p516 : Fin 15 → Option (Fin 3) := Function.update p536 2 (some 1)
private def p513 : Fin 15 → Option (Fin 3) := Function.update p516 7 (some 0)
private def p510 : Fin 15 → Option (Fin 3) := Function.update p513 8 (some 0)
private def p459 : Fin 15 → Option (Fin 3) := Function.update p510 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked459 : checkCertificateUsing sixRows domain allow p459 c459 = true := by
  decide +kernel

private def p487 : Fin 15 → Option (Fin 3) := Function.update p510 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked487 : checkCertificateUsing sixRows domain allow p487 c487 = true := by
  decide +kernel

private def p509 : Fin 15 → Option (Fin 3) := Function.update p510 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked509 : checkCertificateUsing sixRows domain allow p509 c509 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked510 : checkCertificateUsing sixRows domain allow p510 c510 = true := by
  change (checkCertificateUsing sixRows domain allow p459 c459 && checkCertificateUsing sixRows domain allow p487 c487 && checkCertificateUsing sixRows domain allow p509 c509) = true
  simp only [checked459, checked487, checked509] <;> rfl

private def p511 : Fin 15 → Option (Fin 3) := Function.update p513 8 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked511 : checkCertificateUsing sixRows domain allow p511 c511 = true := by
  decide +kernel

private def p512 : Fin 15 → Option (Fin 3) := Function.update p513 8 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked512 : checkCertificateUsing sixRows domain allow p512 c512 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked513 : checkCertificateUsing sixRows domain allow p513 c513 = true := by
  change (checkCertificateUsing sixRows domain allow p510 c510 && checkCertificateUsing sixRows domain allow p511 c511 && checkCertificateUsing sixRows domain allow p512 c512) = true
  simp only [checked510, checked511, checked512] <;> rfl

private def p514 : Fin 15 → Option (Fin 3) := Function.update p516 7 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked514 : checkCertificateUsing sixRows domain allow p514 c514 = true := by
  decide +kernel

private def p515 : Fin 15 → Option (Fin 3) := Function.update p516 7 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked515 : checkCertificateUsing sixRows domain allow p515 c515 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked516 : checkCertificateUsing sixRows domain allow p516 c516 = true := by
  change (checkCertificateUsing sixRows domain allow p513 c513 && checkCertificateUsing sixRows domain allow p514 c514 && checkCertificateUsing sixRows domain allow p515 c515) = true
  simp only [checked513, checked514, checked515] <;> rfl

private def p535 : Fin 15 → Option (Fin 3) := Function.update p536 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked535 : checkCertificateUsing sixRows domain allow p535 c535 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked536 : checkCertificateUsing sixRows domain allow p536 c536 = true := by
  change (checkCertificateUsing sixRows domain allow p437 c437 && checkCertificateUsing sixRows domain allow p516 c516 && checkCertificateUsing sixRows domain allow p535 c535) = true
  simp only [checked437, checked516, checked535] <;> rfl

private def p537 : Fin 15 → Option (Fin 3) := Function.update p539 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked537 : checkCertificateUsing sixRows domain allow p537 c537 = true := by
  decide +kernel

private def p538 : Fin 15 → Option (Fin 3) := Function.update p539 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked538 : checkCertificateUsing sixRows domain allow p538 c538 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked539 : checkCertificateUsing sixRows domain allow p539 c539 = true := by
  change (checkCertificateUsing sixRows domain allow p536 c536 && checkCertificateUsing sixRows domain allow p537 c537 && checkCertificateUsing sixRows domain allow p538 c538) = true
  simp only [checked536, checked537, checked538] <;> rfl

private def p594 : Fin 15 → Option (Fin 3) := Function.update p595 1 (some 2)
private def p540 : Fin 15 → Option (Fin 3) := Function.update p594 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked540 : checkCertificateUsing sixRows domain allow p540 c540 = true := by
  decide +kernel

private def p541 : Fin 15 → Option (Fin 3) := Function.update p594 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked541 : checkCertificateUsing sixRows domain allow p541 c541 = true := by
  decide +kernel

private def p593 : Fin 15 → Option (Fin 3) := Function.update p594 6 (some 2)
private def p542 : Fin 15 → Option (Fin 3) := Function.update p593 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked542 : checkCertificateUsing sixRows domain allow p542 c542 = true := by
  decide +kernel

private def p591 : Fin 15 → Option (Fin 3) := Function.update p593 10 (some 1)
private def p558 : Fin 15 → Option (Fin 3) := Function.update p591 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked558 : checkCertificateUsing sixRows domain allow p558 c558 = true := by
  decide +kernel

private def p574 : Fin 15 → Option (Fin 3) := Function.update p591 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked574 : checkCertificateUsing sixRows domain allow p574 c574 = true := by
  decide +kernel

private def p590 : Fin 15 → Option (Fin 3) := Function.update p591 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked590 : checkCertificateUsing sixRows domain allow p590 c590 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked591 : checkCertificateUsing sixRows domain allow p591 c591 = true := by
  change (checkCertificateUsing sixRows domain allow p558 c558 && checkCertificateUsing sixRows domain allow p574 c574 && checkCertificateUsing sixRows domain allow p590 c590) = true
  simp only [checked558, checked574, checked590] <;> rfl

private def p592 : Fin 15 → Option (Fin 3) := Function.update p593 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked592 : checkCertificateUsing sixRows domain allow p592 c592 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked593 : checkCertificateUsing sixRows domain allow p593 c593 = true := by
  change (checkCertificateUsing sixRows domain allow p542 c542 && checkCertificateUsing sixRows domain allow p591 c591 && checkCertificateUsing sixRows domain allow p592 c592) = true
  simp only [checked542, checked591, checked592] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked594 : checkCertificateUsing sixRows domain allow p594 c594 = true := by
  change (checkCertificateUsing sixRows domain allow p540 c540 && checkCertificateUsing sixRows domain allow p541 c541 && checkCertificateUsing sixRows domain allow p593 c593) = true
  simp only [checked540, checked541, checked593] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked595 : checkCertificateUsing sixRows domain allow p595 c595 = true := by
  change (checkCertificateUsing sixRows domain allow p418 c418 && checkCertificateUsing sixRows domain allow p539 c539 && checkCertificateUsing sixRows domain allow p594 c594) = true
  simp only [checked418, checked539, checked594] <;> rfl

private def p839 : Fin 15 → Option (Fin 3) := Function.update p840 0 (some 2)
private def p662 : Fin 15 → Option (Fin 3) := Function.update p839 1 (some 0)
private def p596 : Fin 15 → Option (Fin 3) := Function.update p662 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked596 : checkCertificateUsing sixRows domain allow p596 c596 = true := by
  decide +kernel

private def p660 : Fin 15 → Option (Fin 3) := Function.update p662 6 (some 1)
private def p597 : Fin 15 → Option (Fin 3) := Function.update p660 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked597 : checkCertificateUsing sixRows domain allow p597 c597 = true := by
  decide +kernel

private def p658 : Fin 15 → Option (Fin 3) := Function.update p660 10 (some 1)
private def p625 : Fin 15 → Option (Fin 3) := Function.update p658 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked625 : checkCertificateUsing sixRows domain allow p625 c625 = true := by
  decide +kernel

private def p641 : Fin 15 → Option (Fin 3) := Function.update p658 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked641 : checkCertificateUsing sixRows domain allow p641 c641 = true := by
  decide +kernel

private def p657 : Fin 15 → Option (Fin 3) := Function.update p658 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked657 : checkCertificateUsing sixRows domain allow p657 c657 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked658 : checkCertificateUsing sixRows domain allow p658 c658 = true := by
  change (checkCertificateUsing sixRows domain allow p625 c625 && checkCertificateUsing sixRows domain allow p641 c641 && checkCertificateUsing sixRows domain allow p657 c657) = true
  simp only [checked625, checked641, checked657] <;> rfl

private def p659 : Fin 15 → Option (Fin 3) := Function.update p660 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked659 : checkCertificateUsing sixRows domain allow p659 c659 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked660 : checkCertificateUsing sixRows domain allow p660 c660 = true := by
  change (checkCertificateUsing sixRows domain allow p597 c597 && checkCertificateUsing sixRows domain allow p658 c658 && checkCertificateUsing sixRows domain allow p659 c659) = true
  simp only [checked597, checked658, checked659] <;> rfl

private def p661 : Fin 15 → Option (Fin 3) := Function.update p662 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked661 : checkCertificateUsing sixRows domain allow p661 c661 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked662 : checkCertificateUsing sixRows domain allow p662 c662 = true := by
  change (checkCertificateUsing sixRows domain allow p596 c596 && checkCertificateUsing sixRows domain allow p660 c660 && checkCertificateUsing sixRows domain allow p661 c661) = true
  simp only [checked596, checked660, checked661] <;> rfl

private def p717 : Fin 15 → Option (Fin 3) := Function.update p839 1 (some 1)
private def p663 : Fin 15 → Option (Fin 3) := Function.update p717 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked663 : checkCertificateUsing sixRows domain allow p663 c663 = true := by
  decide +kernel

private def p715 : Fin 15 → Option (Fin 3) := Function.update p717 6 (some 1)
private def p664 : Fin 15 → Option (Fin 3) := Function.update p715 10 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked664 : checkCertificateUsing sixRows domain allow p664 c664 = true := by
  decide +kernel

private def p665 : Fin 15 → Option (Fin 3) := Function.update p715 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked665 : checkCertificateUsing sixRows domain allow p665 c665 = true := by
  decide +kernel

private def p714 : Fin 15 → Option (Fin 3) := Function.update p715 10 (some 2)
private def p681 : Fin 15 → Option (Fin 3) := Function.update p714 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked681 : checkCertificateUsing sixRows domain allow p681 c681 = true := by
  decide +kernel

private def p697 : Fin 15 → Option (Fin 3) := Function.update p714 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked697 : checkCertificateUsing sixRows domain allow p697 c697 = true := by
  decide +kernel

private def p713 : Fin 15 → Option (Fin 3) := Function.update p714 2 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked713 : checkCertificateUsing sixRows domain allow p713 c713 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked714 : checkCertificateUsing sixRows domain allow p714 c714 = true := by
  change (checkCertificateUsing sixRows domain allow p681 c681 && checkCertificateUsing sixRows domain allow p697 c697 && checkCertificateUsing sixRows domain allow p713 c713) = true
  simp only [checked681, checked697, checked713] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked715 : checkCertificateUsing sixRows domain allow p715 c715 = true := by
  change (checkCertificateUsing sixRows domain allow p664 c664 && checkCertificateUsing sixRows domain allow p665 c665 && checkCertificateUsing sixRows domain allow p714 c714) = true
  simp only [checked664, checked665, checked714] <;> rfl

private def p716 : Fin 15 → Option (Fin 3) := Function.update p717 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked716 : checkCertificateUsing sixRows domain allow p716 c716 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked717 : checkCertificateUsing sixRows domain allow p717 c717 = true := by
  change (checkCertificateUsing sixRows domain allow p663 c663 && checkCertificateUsing sixRows domain allow p715 c715 && checkCertificateUsing sixRows domain allow p716 c716) = true
  simp only [checked663, checked715, checked716] <;> rfl

private def p838 : Fin 15 → Option (Fin 3) := Function.update p839 1 (some 2)
private def p835 : Fin 15 → Option (Fin 3) := Function.update p838 10 (some 0)
private def p736 : Fin 15 → Option (Fin 3) := Function.update p835 2 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked736 : checkCertificateUsing sixRows domain allow p736 c736 = true := by
  decide +kernel

private def p755 : Fin 15 → Option (Fin 3) := Function.update p835 2 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked755 : checkCertificateUsing sixRows domain allow p755 c755 = true := by
  decide +kernel

private def p834 : Fin 15 → Option (Fin 3) := Function.update p835 2 (some 2)
private def p831 : Fin 15 → Option (Fin 3) := Function.update p834 11 (some 0)
private def p828 : Fin 15 → Option (Fin 3) := Function.update p831 12 (some 0)
private def p777 : Fin 15 → Option (Fin 3) := Function.update p828 6 (some 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked777 : checkCertificateUsing sixRows domain allow p777 c777 = true := by
  decide +kernel

private def p805 : Fin 15 → Option (Fin 3) := Function.update p828 6 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked805 : checkCertificateUsing sixRows domain allow p805 c805 = true := by
  decide +kernel

private def p827 : Fin 15 → Option (Fin 3) := Function.update p828 6 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked827 : checkCertificateUsing sixRows domain allow p827 c827 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked828 : checkCertificateUsing sixRows domain allow p828 c828 = true := by
  change (checkCertificateUsing sixRows domain allow p777 c777 && checkCertificateUsing sixRows domain allow p805 c805 && checkCertificateUsing sixRows domain allow p827 c827) = true
  simp only [checked777, checked805, checked827] <;> rfl

private def p829 : Fin 15 → Option (Fin 3) := Function.update p831 12 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked829 : checkCertificateUsing sixRows domain allow p829 c829 = true := by
  decide +kernel

private def p830 : Fin 15 → Option (Fin 3) := Function.update p831 12 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked830 : checkCertificateUsing sixRows domain allow p830 c830 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked831 : checkCertificateUsing sixRows domain allow p831 c831 = true := by
  change (checkCertificateUsing sixRows domain allow p828 c828 && checkCertificateUsing sixRows domain allow p829 c829 && checkCertificateUsing sixRows domain allow p830 c830) = true
  simp only [checked828, checked829, checked830] <;> rfl

private def p832 : Fin 15 → Option (Fin 3) := Function.update p834 11 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked832 : checkCertificateUsing sixRows domain allow p832 c832 = true := by
  decide +kernel

private def p833 : Fin 15 → Option (Fin 3) := Function.update p834 11 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked833 : checkCertificateUsing sixRows domain allow p833 c833 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked834 : checkCertificateUsing sixRows domain allow p834 c834 = true := by
  change (checkCertificateUsing sixRows domain allow p831 c831 && checkCertificateUsing sixRows domain allow p832 c832 && checkCertificateUsing sixRows domain allow p833 c833) = true
  simp only [checked831, checked832, checked833] <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked835 : checkCertificateUsing sixRows domain allow p835 c835 = true := by
  change (checkCertificateUsing sixRows domain allow p736 c736 && checkCertificateUsing sixRows domain allow p755 c755 && checkCertificateUsing sixRows domain allow p834 c834) = true
  simp only [checked736, checked755, checked834] <;> rfl

private def p836 : Fin 15 → Option (Fin 3) := Function.update p838 10 (some 1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked836 : checkCertificateUsing sixRows domain allow p836 c836 = true := by
  decide +kernel

private def p837 : Fin 15 → Option (Fin 3) := Function.update p838 10 (some 2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked837 : checkCertificateUsing sixRows domain allow p837 c837 = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked838 : checkCertificateUsing sixRows domain allow p838 c838 = true := by
  change (checkCertificateUsing sixRows domain allow p835 c835 && checkCertificateUsing sixRows domain allow p836 c836 && checkCertificateUsing sixRows domain allow p837 c837) = true
  simp only [checked835, checked836, checked837] <;> rfl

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

theorem SixAnchor2_checked :
    checkCertificate sixRows {0,1,2,6,7,8,10,11,12,14} SixAnchor2Constraints
      (fun _ => none) SixAnchor2Certificate = true := by
  rw [SixAnchor2Constraints, checkCertificate_triples]
  exact checked840

end LinearQuartets
