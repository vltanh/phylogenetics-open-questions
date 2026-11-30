# Partial: general all-edge-rootings count

This is a stronger mathematical theorem for the exact weak intersection of the rooted balanced-transversion spaces. It remains Partial for the catalogue entry until Fu–Li's page223 convention is verified. The accompanying source proves the exact stated intersection; no original-paper convention is assumed.

Write K={0,E,R,Y,F} with the already proved rooted support merge ⋆. A planted component has packet (k,A), where k is its outgoing rooted support and A⊆K is the set of possible outside support states for which every root edge in the component gives zero. Include the component's attaching edge among these root positions.

Leaf k: A={s:s⋆k=0}. Fork with packets (k1,A1),(k2,A2):

k=k1⋆k2,
A={s:s⋆k=0 and s⋆k2∈A1 and s⋆k1∈A2}.

This is an exact edge partition, not a heuristic local test. For an actual outside rooted component C, root on the attaching edge gives s⋆k. The other root edges lie in the left or right component; their outside components have supports s⋆k2 and s⋆k1. Induction therefore proves the packet property for every actual rooting. At a reference root splitting L and R, all edge rootings are accepted exactly when kR∈AL and kL∈AR; equivalently the joined packet accepts E. The attaching-edge condition is already implied by either child test. The one-leaf degenerate case accepts no word.

Only the following eleven packet states are generated from leaf letters E,R,Y,V. The table is closed under the displayed formula, giving a fixed eleven-state deterministic tree automaton.

|name|k|A|
|---|---|---|
|z|0|0|
|zy|0|0,Y|
|zr|0|0,R|
|ze|0|0,E|
|zey|0|0,E,Y|
|zer|0|0,E,R|
|za|0|0,E,R,Y,F|
|e|E|0|
|r|R|0,Y|
|y|Y|0,R|
|f|F|0|

Accepting states at the reference root: ze,zey,zer,za. Leaves E,V,R,Y use e,f,r,y respectively.

Transition table (row⋆column):

| |z|zy|zr|ze|zey|zer|za|e|r|y|f|
|---|---|---|---|---|---|---|---|---|---|---|---|
|z|za|za|za|za|za|za|za|z|zy|zr|z|
|zy|za|za|za|za|za|za|za|zy|zy|zer|z|
|zr|za|za|za|za|za|za|za|zr|zey|zr|z|
|ze|za|za|za|za|za|za|za|ze|zy|zr|z|
|zey|za|za|za|za|za|za|za|zey|zy|zer|z|
|zer|za|za|za|za|za|za|za|zer|zey|zr|z|
|za|za|za|za|za|za|za|za|za|za|za|za|
|e|z|zy|zr|ze|zey|zer|za|e|r|y|f|
|r|zy|zy|zey|zy|zy|zey|za|r|f|ze|f|
|y|zr|zer|zr|zr|zer|zr|za|y|ze|f|f|
|f|z|z|z|z|z|z|za|f|f|f|f|

For each state q, count C_T(q). Leaves have one count in e,f,r,y. At a fork,
C_T(q)=Σ_{a,b:join(a,b)=q} C_L(a) C_R(b).
The weak intersection dimension is C_T(ze)+C_T(zey)+C_T(zer)+C_T(za).
This counts all arbitrary tree shapes with eleven counters and 121 pairwise multiply-accumulate updates per internal vertex. The underlying common observable tensor basis makes intersection a coordinatewise intersection, so no rank or cancellation assumption is needed.

Checks: all reference rooted shapes through n8 give weak dimensions n1=0,n2=2,n3=6,n4=16,n5=52,n6∈{198,254},n7∈{794,1130},n8∈{3204,4716,5220,6312}. These are exact recurrence evaluations; the general theorem is proved in the paper and Lean source.

Formal implementation: `UnrootedDefs.lean` defines explicit rerooted views and the literal nucleotide-probability intersection. `Unrooted.lean` proves the boundary semantics, coordinate basis, and dimension recurrence. `UnrootedCaterpillar.lean` proves all eleven sequential packet-count formulas and their summed closed form. `checks/verify_unrooted.py` independently suppresses the reference degree-two root, enumerates physical graph edges, and checks the source LCA criterion at every root. No Lean compilation or kernel verification is claimed.
