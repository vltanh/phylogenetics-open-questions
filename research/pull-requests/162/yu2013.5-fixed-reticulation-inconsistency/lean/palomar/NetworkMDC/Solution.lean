import NetworkMDC.Main

open scoped BigOperators
noncomputable section
namespace NetworkMDCChallenge

abbrev Vertex := Fin 9

abbrev Edge := Vertex × Vertex

abbrev GeneVertex := Fin 7

abbrev GeneEdge := GeneVertex × GeneVertex

def trueNetwork : List Edge :=
  [(4,3),(4,8),(5,4),(5,7),(6,0),(6,5),(7,1),(7,8),(8,2)]

def rivalNetwork : List Edge :=
  [(4,2),(4,8),(5,1),(5,4),(6,5),(6,7),(7,0),(7,8),(8,3)]

def geneEdges : Fin 15 → List GeneEdge := ![
  [(4,2),(4,3),(5,1),(5,4),(6,0),(6,5)],
  [(4,1),(4,2),(5,3),(5,4),(6,0),(6,5)],
  [(4,1),(4,3),(5,2),(5,4),(6,0),(6,5)],
  [(4,0),(4,1),(5,2),(5,3),(6,4),(6,5)],
  [(4,0),(4,2),(5,1),(5,3),(6,4),(6,5)],
  [(4,0),(4,3),(5,1),(5,2),(6,4),(6,5)],
  [(4,1),(4,2),(5,0),(5,4),(6,3),(6,5)],
  [(4,0),(4,1),(5,2),(5,4),(6,3),(6,5)],
  [(4,0),(4,2),(5,1),(5,4),(6,3),(6,5)],
  [(4,1),(4,3),(5,0),(5,4),(6,2),(6,5)],
  [(4,0),(4,1),(5,3),(5,4),(6,2),(6,5)],
  [(4,0),(4,3),(5,1),(5,4),(6,2),(6,5)],
  [(4,2),(4,3),(5,0),(5,4),(6,1),(6,5)],
  [(4,0),(4,2),(5,3),(5,4),(6,1),(6,5)],
  [(4,0),(4,3),(5,2),(5,4),(6,1),(6,5)]]

def paths (E : List Edge) : ℕ → Vertex → Vertex → List (List Edge)
  | 0, u, v => if u = v then [[]] else []
  | fuel + 1, u, v =>
      (if u = v then [[]] else []) ++
      E.flatMap (fun e => if e.1 = u then
        (paths E fuel e.2 v).map (fun p => e :: p) else [])

def IsWalk (E : List Edge) : Vertex → Vertex → List Edge → Prop
  | u, v, [] => u = v
  | u, v, e :: p => e.1 = u ∧ e ∈ E ∧ IsWalk E e.2 v p

def trueRank : Vertex → ℕ := ![0,1,2,3,5,7,8,6,4]

def rivalRank : Vertex → ℕ := ![0,1,2,3,5,6,8,7,4]

def internalMaps : List (Fin 3 → Vertex) :=
  (List.finRange 9).flatMap fun a =>
    (List.finRange 9).flatMap fun b =>
      (List.finRange 9).map fun c => ![a,b,c]

def geneMap (f : Fin 3 → Vertex) (v : GeneVertex) : Vertex :=
  if h : v.val < 4 then ⟨v.val, by omega⟩
  else f ⟨v.val - 4, by omega⟩

def choices {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | a :: as => a.flatMap fun x => (choices as).map (fun xs => x :: xs)

def histories (E : List Edge) (i : Fin 15) : List (List (List Edge)) :=
  internalMaps.flatMap fun f =>
    choices ((geneEdges i).map fun e => paths E 9 (geneMap f e.1) (geneMap f e.2))

def historyCost (E : List Edge) (H : List (List Edge)) : ℕ :=
  (E.map fun e => H.flatten.count e - 1).sum

def mdc (E : List Edge) (i : Fin 15) : ℕ :=
  ((histories E i).map (historyCost E)).foldr min 54

def IsHistory (E : List Edge) (i : Fin 15) (H : List (List Edge)) : Prop :=
  ∃ f : Fin 3 → Vertex,
    List.Forall₂ (fun p e => IsWalk E (geneMap f e.1) (geneMap f e.2) p) H (geneEdges i)

def indegree (E : List Edge) (v : Vertex) : ℕ := (E.filter (fun e => e.2 = v)).length

def outdegree (E : List Edge) (v : Vertex) : ℕ := (E.filter (fun e => e.1 = v)).length

def BinaryNetwork (E : List Edge) : Prop :=
  E.Nodup ∧ indegree E 6 = 0 ∧ outdegree E 6 = 2 ∧
  (∀ v : Vertex, v.val < 4 → indegree E v = 1 ∧ outdegree E v = 0) ∧
  (∀ v : Vertex, 4 ≤ v.val → v ≠ 6 →
    (indegree E v = 1 ∧ outdegree E v = 2) ∨
    (indegree E v = 2 ∧ outdegree E v = 1)) ∧
  (∀ v : Vertex, (paths E 9 6 v).Nonempty)

def TreeChild (E : List Edge) : Prop :=
  ∀ v : Vertex, 0 < outdegree E v → ∃ w : Vertex, (v,w) ∈ E ∧ indegree E w = 1

def NoShortcut (E : List Edge) : Prop :=
  ∀ e ∈ E, ∀ p ∈ paths E 9 e.1 e.2, p.length ≤ 1

def ReticulationCount (E : List Edge) : ℕ :=
  ((List.finRange 9).filter fun v => indegree E v = 2).length

def geneCode : Fin 15 → ℕ := ![
  20480,16448,17408,4104,1056,576,192,136,160,3072,2056,2560,
  12288,8224,8704]

abbrev CoalescentState := List ℕ × ℕ

def mergeLineages (s : CoalescentState) (i j : ℕ) : CoalescentState :=
  let m := (s.1.getD i 0) ||| (s.1.getD j 0)
  (((s.1.eraseIdx j).eraseIdx i) ++ [m],
    s.2 + if m = 15 then 0 else 2 ^ m)

def pairs3 : Fin 3 → ℕ × ℕ := ![(0,1),(0,2),(1,2)]

def pairs4 : Fin 6 → ℕ × ℕ := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def residue3 (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

def residue6 (n : ℕ) : Fin 6 := ⟨n % 6, Nat.mod_lt _ (by decide)⟩

def mergeThree (s : CoalescentState) (k : Fin 3) : CoalescentState :=
  mergeLineages s (pairs3 k).1 (pairs3 k).2

def finishThree (s : CoalescentState) (k : Fin 3) : ℕ :=
  (mergeLineages (mergeThree s k) 0 1).2

def addOutgroup (s : CoalescentState) : CoalescentState := (s.1 ++ [1], s.2)

def initialLineages (parent : Bool) : CoalescentState :=
  (if parent then [4,8,2] else [2,4,8], 0)

def historyCode (parent : Bool) (h : Fin 34) : ℕ :=
  let s := initialLineages parent
  let early := mergeLineages s 0 1
  if h.val = 0 then (mergeLineages early 0 1).2
  else if h.val ≤ 3 then finishThree (addOutgroup early) (residue3 (h.val - 1))
  else if h.val ≤ 12 then
    finishThree (addOutgroup (mergeThree s (residue3 ((h.val - 4) / 3))))
      (residue3 (h.val - 4))
  else if h.val ≤ 15 then
    (mergeLineages (mergeThree s (residue3 (h.val - 13))) 0 1).2
  else
    let k := residue6 ((h.val - 16) / 3)
    finishThree (mergeLineages (addOutgroup s) (pairs4 k).1 (pairs4 k).2)
      (residue3 (h.val - 16))

def decodeGene (c : ℕ) : Fin 15 :=
  if c = geneCode 0 then 0 else if c = geneCode 1 then 1 else
  if c = geneCode 2 then 2 else if c = geneCode 3 then 3 else
  if c = geneCode 4 then 4 else if c = geneCode 5 then 5 else
  if c = geneCode 6 then 6 else if c = geneCode 7 then 7 else
  if c = geneCode 8 then 8 else if c = geneCode 9 then 9 else
  if c = geneCode 10 then 10 else if c = geneCode 11 then 11 else
  if c = geneCode 12 then 12 else if c = geneCode 13 then 13 else 14

def historyIndex (parent : Bool) (h : Fin 34) : Fin 15 :=
  decodeGene (historyCode parent h)

def historyIndexData (parent : Bool) : Fin 34 → Fin 15 :=
  if parent then ![
    0,0,3,12,0,3,12,1,5,6,2,4,9,0,1,2,3,0,12,5,1,6,4,13,8,
    4,2,9,5,14,11,3,7,10]
  else ![
    1,1,5,6,1,5,6,2,4,9,0,3,12,1,2,0,5,1,6,4,2,9,3,7,10,
    3,0,12,4,8,13,5,11,14]

def historyMass (x y : ℝ) (h : Fin 34) : ℝ :=
  if h.val = 0 then (1-x)*(1-y)
  else if h.val ≤ 3 then (1-x)*y/3
  else if h.val ≤ 12 then x*(y-y^3)/6
  else if h.val ≤ 15 then x*(1/3-y/2+y^3/6)
  else x*y^3/18

def treeProbability (x y : ℝ) (parent : Bool) (i : Fin 15) : ℝ :=
  ∑ h : Fin 34, if historyIndex parent h = i then historyMass x y h else 0

def geneProbability (x y gamma : ℝ) (i : Fin 15) : ℝ :=
  gamma * treeProbability x y true i + (1-gamma) * treeProbability x y false i

def trueCost : Fin 15 → ℕ := ![0,0,1,1,2,1,1,3,3,2,3,3,1,3,3]

def rivalCost : Fin 15 → ℕ := ![0,1,1,1,2,0,1,2,2,2,2,1,1,2,1]

def scoreDifference (i : Fin 15) : ℤ := (trueCost i : ℤ) - (rivalCost i : ℤ)

def expectedDifference (x y gamma : ℝ) : ℝ :=
  ∑ i : Fin 15, geneProbability x y gamma i *
    ((trueCost i : ℝ) - (rivalCost i : ℝ))

def firstRiskComponent (x y : ℝ) : ℝ := y-1 + x*(2/3-y/2+y^3/3)

def secondRiskComponent (x y : ℝ) : ℝ := x*(-1/3+y/2+y^3/3)

def witnessProbabilityData : Fin 15 → ℝ := ![
  1729/20000,1729/20000,1329/20000,2271/20000,1971/20000,2271/20000,
  1542/20000,729/20000,729/20000,1242/20000,729/20000,729/20000,
  1542/20000,729/20000,729/20000]

def differenceValues : Fin 4 → ℤ := ![-1,0,1,2]

def witnessDifferenceProbability : Fin 4 → ℝ := ![
  1729/20000,11626/20000,5187/20000,1458/20000]

def tilt (i : Fin 15) : ℝ :=
  if scoreDifference i = -1 then 2 else
  if scoreDifference i = 0 then 1 else
  if scoreDifference i = 1 then 1/2 else 1/4

def sampleMass {m : ℕ} (z : Fin m → Fin 15) : ℝ :=
  ∏ j, geneProbability (9/10) (9/10) (1/2) (z j)

def witnessRecoveryProbability (m : ℕ) : ℝ :=
  ∑ z : Fin m → Fin 15,
    if (∑ j, trueCost (z j)) ≤ ∑ j, rivalCost (z j) then sampleMass z else 0

def geneLeaves (i : Fin 15) : ℕ → GeneVertex → List ℕ
  | 0, _ => []
  | fuel+1, v => if v.val < 4 then [v.val] else
      (geneEdges i).flatMap fun e =>
        if e.1 = v then geneLeaves i fuel e.2 else []

def geneMask (i : Fin 15) (v : GeneVertex) : ℕ :=
  ((geneLeaves i 7 v).map (fun j => 2^j)).sum

def graphGeneCode (i : Fin 15) : ℕ := 2^(geneMask i 4) + 2^(geneMask i 5)

def graphRisk (E : List Edge) (x y gamma : ℝ) : ℝ :=
  ∑ i : Fin 15, geneProbability x y gamma i * (mdc E i : ℝ)

def graphRecoveryProbability (m : ℕ) : ℝ :=
  ∑ z : Fin m → Fin 15,
    if (∑ j, mdc trueNetwork (z j)) ≤ ∑ j, mdc rivalNetwork (z j)
      then sampleMass z else 0

theorem network_properties :
    BinaryNetwork trueNetwork ∧ BinaryNetwork rivalNetwork ∧
    TreeChild trueNetwork ∧ TreeChild rivalNetwork ∧
    NoShortcut trueNetwork ∧ NoShortcut rivalNetwork ∧
    ReticulationCount trueNetwork = 1 ∧ ReticulationCount rivalNetwork = 1 ∧
    (∃ v : Vertex, v.val < 4 ∧ (6,v) ∈ trueNetwork) ∧
    (¬ ∃ v : Vertex, v.val < 4 ∧ (6,v) ∈ rivalNetwork) := by
  exact NetworkMDC.network_properties

theorem true_paths_complete (u v : Vertex) (p : List Edge) :
    p ∈ paths trueNetwork 9 u v ↔ IsWalk trueNetwork u v p := by
  exact NetworkMDC.true_paths_complete u v p

theorem rival_paths_complete (u v : Vertex) (p : List Edge) :
    p ∈ paths rivalNetwork 9 u v ↔ IsWalk rivalNetwork u v p := by
  exact NetworkMDC.rival_paths_complete u v p

theorem histories_iff (E : List Edge)
    (hE : ∀ u v p, p ∈ paths E 9 u v ↔ IsWalk E u v p)
    (i : Fin 15) (H : List (List Edge)) :
    H ∈ histories E i ↔ IsHistory E i H := by
  exact NetworkMDC.histories_iff E hE i H

theorem graph_scores_are_minima (i : Fin 15) :
    ((∀ H, IsHistory trueNetwork i H → mdc trueNetwork i ≤ historyCost trueNetwork H) ∧
      ∃ H, IsHistory trueNetwork i H ∧ historyCost trueNetwork H = mdc trueNetwork i) ∧
    ((∀ H, IsHistory rivalNetwork i H → mdc rivalNetwork i ≤ historyCost rivalNetwork H) ∧
      ∃ H, IsHistory rivalNetwork i H ∧ historyCost rivalNetwork H = mdc rivalNetwork i) := by
  exact NetworkMDC.graph_scores_are_minima i

theorem graph_probability_alignment : ∀ i, graphGeneCode i = geneCode i := by
  exact NetworkMDC.graph_probability_alignment

theorem geneProbability_nonnegative (x y gamma : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) (i : Fin 15) :
    0 ≤ geneProbability x y gamma i := by
  exact NetworkMDC.geneProbability_nonnegative x y gamma hx0 hx1 hy0 hy1 hg0 hg1 i

theorem geneProbability_total (x y gamma : ℝ) :
    (∑ i : Fin 15, geneProbability x y gamma i) = 1 := by
  exact NetworkMDC.geneProbability_total x y gamma

theorem graph_expected_gap (x y gamma : ℝ) :
    graphRisk trueNetwork x y gamma - graphRisk rivalNetwork x y gamma =
      gamma*(1-x)*(1-y) + x*y^3/3-x*y/2+2*x/3+y-1 := by
  exact NetworkMDC.graph_expected_gap x y gamma

theorem graph_uniform_gap (x y gamma : ℝ)
    (hx : (3:ℝ)/4 ≤ x) (hy : (3:ℝ)/4 ≤ y)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) :
    (19+16*gamma)/256 ≤
      graphRisk trueNetwork x y gamma - graphRisk rivalNetwork x y gamma := by
  exact NetworkMDC.graph_uniform_gap x y gamma hx hy hg0 hg1

theorem graph_witness_gap :
    graphRisk trueNetwork (9/10) (9/10) (1/2) -
      graphRisk rivalNetwork (9/10) (9/10) (1/2) = (3187:ℝ)/10000 := by
  exact NetworkMDC.graph_witness_gap

theorem witness_all_inheritance (gamma : ℝ) :
    expectedDifference (9/10) (9/10) gamma = (3137+100*gamma)/10000 := by
  exact NetworkMDC.witness_all_inheritance gamma

theorem size_penalty_cancels (x y gamma : ℝ) (penalty : ℕ → ℕ → ℝ) :
    (graphRisk trueNetwork x y gamma + penalty 4 (ReticulationCount trueNetwork)) -
      (graphRisk rivalNetwork x y gamma + penalty 4 (ReticulationCount rivalNetwork)) =
        expectedDifference x y gamma := by
  exact NetworkMDC.size_penalty_cancels x y gamma penalty

theorem witness_difference_law (j : Fin 4) :
    (∑ i : Fin 15, if scoreDifference i = differenceValues j then
      geneProbability (9/10) (9/10) (1/2) i else 0) =
        witnessDifferenceProbability j := by
  exact NetworkMDC.witness_difference_law j

theorem graph_recovery_bound (m : ℕ) :
    graphRecoveryProbability m ≤ ((9021:ℝ)/10000)^m := by
  exact NetworkMDC.graph_recovery_bound m

theorem graph_recovery_tends_to_zero :
    Filter.Tendsto graphRecoveryProbability Filter.atTop (nhds 0) := by
  exact NetworkMDC.graph_recovery_tends_to_zero

theorem exact_selector_bound (m : ℕ) (selected : (Fin m → Fin 15) → Prop)
    [DecidablePred selected]
    (hselect : ∀ z, selected z →
      (∑ j, mdc trueNetwork (z j)) ≤ ∑ j, mdc rivalNetwork (z j)) :
    (∑ z : Fin m → Fin 15, if selected z then sampleMass z else 0) ≤
      ((9021:ℝ)/10000)^m := by
  exact NetworkMDC.exact_selector_bound m selected hselect

end NetworkMDCChallenge
