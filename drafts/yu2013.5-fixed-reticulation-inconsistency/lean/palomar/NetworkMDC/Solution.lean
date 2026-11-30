import Mathlib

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
  (∀ v : Vertex, paths E 9 6 v ≠ [])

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

theorem paths_iff (E : List Edge) (fuel : ℕ) (u v : Vertex) (p : List Edge) :
    p ∈ paths E fuel u v ↔ IsWalk E u v p ∧ p.length ≤ fuel := by
  induction fuel generalizing u v p with
  | zero => cases p <;> by_cases h : u = v <;> simp [paths, IsWalk, h]
  | succ fuel ih =>
    cases p with
    | nil => by_cases h : u = v <;> simp [paths, IsWalk, h]
    | cons e p =>
      simp only [paths, List.mem_append, List.mem_flatMap]
      simp [List.mem_map, IsWalk, ih, and_assoc, and_left_comm, and_comm]
      constructor
      · rintro ⟨w, hw, hlen, he, hmem⟩
        subst e
        exact ⟨hw, rfl, hlen, hmem⟩
      · rintro ⟨hp, hu, hlen, hmem⟩
        have he : (u, e.2) = e := Prod.ext hu.symm rfl
        exact ⟨e.2, hp, hlen, he, he.symm ▸ hmem⟩

theorem walk_rank_bound (E : List Edge) (rank : Vertex → ℕ)
    (h : ∀ e ∈ E, rank e.2 < rank e.1) (u v : Vertex) (p : List Edge)
    (hp : IsWalk E u v p) : p.length + rank v ≤ rank u := by
  induction p generalizing u with
  | nil =>
    have huv : u = v := hp
    subst v
    simp
  | cons e p ih =>
    obtain ⟨he, hmem, htail⟩ := hp
    have hstep := h e hmem
    have hind := ih e.2 htail
    simp only [List.length_cons]
    subst u
    omega

theorem network_ranks :
    (∀ e ∈ trueNetwork, trueRank e.2 < trueRank e.1) ∧
    (∀ e ∈ rivalNetwork, rivalRank e.2 < rivalRank e.1) ∧
    (∀ v, trueRank v ≤ 8) ∧ (∀ v, rivalRank v ≤ 8) := by decide

theorem true_paths_complete (u v : Vertex) (p : List Edge) :
    p ∈ paths trueNetwork 9 u v ↔ IsWalk trueNetwork u v p := by
  rw [paths_iff]
  constructor
  · exact And.left
  · intro hp
    have h := walk_rank_bound trueNetwork trueRank network_ranks.1 u v p hp
    have hmax := network_ranks.2.2.1 u
    exact ⟨hp, by omega⟩

theorem rival_paths_complete (u v : Vertex) (p : List Edge) :
    p ∈ paths rivalNetwork 9 u v ↔ IsWalk rivalNetwork u v p := by
  rw [paths_iff]
  constructor
  · exact And.left
  · intro hp
    have h := walk_rank_bound rivalNetwork rivalRank network_ranks.2.1 u v p hp
    have hmax := network_ranks.2.2.2 u
    exact ⟨hp, by omega⟩

theorem internalMaps_complete (f : Fin 3 → Vertex) : f ∈ internalMaps := by
  have hf : f = ![f 0, f 1, f 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hf]
  simp [internalMaps]

theorem choices_iff {α : Type*} (as : List (List α)) (xs : List α) :
    xs ∈ choices as ↔ List.Forall₂ (fun x a => x ∈ a) xs as := by
  induction as generalizing xs with
  | nil => cases xs <;> simp [choices]
  | cons a as ih =>
    cases xs with
    | nil => simp [choices]
    | cons x xs => simp [choices, ih, List.forall₂_cons]

theorem histories_iff (E : List Edge)
    (hE : ∀ u v p, p ∈ paths E 9 u v ↔ IsWalk E u v p)
    (i : Fin 15) (H : List (List Edge)) :
    H ∈ histories E i ↔ IsHistory E i H := by
  simp only [histories, List.mem_flatMap, choices_iff, IsHistory]
  constructor
  · rintro ⟨f, _, hf⟩
    refine ⟨f, ?_⟩
    rw [List.forall₂_map_right_iff] at hf
    exact hf.imp (fun p e hp => (hE _ _ _).mp hp)
  · rintro ⟨f, hf⟩
    refine ⟨f, internalMaps_complete f, ?_⟩
    rw [List.forall₂_map_right_iff]
    exact hf.imp (fun p e hp => (hE _ _ _).mpr hp)

theorem foldr_min_le_member (xs : List ℕ) (cap a : ℕ) (ha : a ∈ xs) :
    xs.foldr min cap ≤ a := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with hab | hab
    · subst a
      exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih hab)

theorem foldr_min_attained (xs : List ℕ) (cap : ℕ) :
    xs.foldr min cap = cap ∨ xs.foldr min cap ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a as ih =>
    by_cases h : a ≤ as.foldr min cap
    · right
      simp [List.foldr, min_eq_left h]
    · rw [List.foldr, min_eq_right (le_of_not_ge h)]
      rcases ih with hc | hm
      · exact Or.inl hc
      · exact Or.inr (List.mem_cons_of_mem _ hm)

theorem mdc_is_minimum (E : List Edge)
    (hE : ∀ u v p, p ∈ paths E 9 u v ↔ IsWalk E u v p)
    (i : Fin 15) (hsmall : mdc E i < 54) :
    (∀ H, IsHistory E i H → mdc E i ≤ historyCost E H) ∧
    (∃ H, IsHistory E i H ∧ historyCost E H = mdc E i) := by
  constructor
  · intro H hH
    apply foldr_min_le_member
    exact List.mem_map.mpr ⟨H, (histories_iff E hE i H).mpr hH, rfl⟩
  · have hm := foldr_min_attained ((histories E i).map (historyCost E)) 54
    rcases hm with hc | hm
    · change mdc E i = 54 at hc
      omega
    · obtain ⟨H, hH, hc⟩ := List.mem_map.mp hm
      exact ⟨H, (histories_iff E hE i H).mp hH, hc⟩

theorem literal_cost_table :
    List.ofFn (mdc trueNetwork) = [0,0,1,1,2,1,1,3,3,2,3,3,1,3,3] ∧
    List.ofFn (mdc rivalNetwork) = [0,1,1,1,2,0,1,2,2,2,2,1,1,2,1] := by
  have htrue : mdc trueNetwork = ![0,0,1,1,2,1,1,3,3,2,3,3,1,3,3] := by
    funext i
    fin_cases i <;> decide +kernel
  have hrival : mdc rivalNetwork = ![0,1,1,1,2,0,1,2,2,2,2,1,1,2,1] := by
    funext i
    fin_cases i <;> decide +kernel
  rw [htrue, hrival]
  decide

theorem network_properties :
    BinaryNetwork trueNetwork ∧ BinaryNetwork rivalNetwork ∧
    TreeChild trueNetwork ∧ TreeChild rivalNetwork ∧
    NoShortcut trueNetwork ∧ NoShortcut rivalNetwork ∧
    ReticulationCount trueNetwork = 1 ∧ ReticulationCount rivalNetwork = 1 ∧
    (∃ v : Vertex, v.val < 4 ∧ (6,v) ∈ trueNetwork) ∧
    (¬ ∃ v : Vertex, v.val < 4 ∧ (6,v) ∈ rivalNetwork) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold BinaryNetwork
    decide +kernel
  · unfold BinaryNetwork
    decide +kernel
  · unfold TreeChild
    decide +kernel
  · unfold TreeChild
    decide +kernel
  · unfold NoShortcut
    decide +kernel
  · unfold NoShortcut
    decide +kernel
  · decide
  · decide
  · decide
  · decide

theorem geneCode_injective : Function.Injective geneCode := by decide

theorem historyIndex_sound :
    ∀ (parent : Bool) (h : Fin 34), geneCode (historyIndex parent h) = historyCode parent h := by
  decide

theorem historyIndex_eq_data :
    ∀ (parent : Bool) (h : Fin 34), historyIndex parent h = historyIndexData parent h := by
  decide

theorem historyMass_nonnegative (x y : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h : Fin 34) : 0 ≤ historyMass x y h := by
  have hxx : 0 ≤ 1-x := by linarith
  have hyy : 0 ≤ 1-y := by linarith
  have hcube : 0 ≤ y-y^3 := by
    have hp := mul_nonneg hy0 (mul_nonneg hyy (by linarith : 0 ≤ 1+y))
    nlinarith [hp]
  have htwo : 0 ≤ (1:ℝ)/3-y/2+y^3/6 := by
    have hp := mul_nonneg (sq_nonneg (1-y)) (by linarith : 0 ≤ y+2)
    nlinarith [hp]
  unfold historyMass
  split_ifs <;> positivity

theorem historyMass_total (x y : ℝ) : (∑ h : Fin 34, historyMass x y h) = 1 := by
  norm_num [historyMass, Fin.sum_univ_succ] <;> ring

theorem treeProbability_nonnegative (x y : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (parent : Bool) (i : Fin 15) : 0 ≤ treeProbability x y parent i := by
  apply Finset.sum_nonneg
  intro h _
  split_ifs
  · exact historyMass_nonnegative x y hx0 hx1 hy0 hy1 h
  · exact le_refl 0

theorem treeProbability_total (x y : ℝ) (parent : Bool) :
    (∑ i : Fin 15, treeProbability x y parent i) = 1 := by
  calc
    _ = ∑ h : Fin 34, historyMass x y h := by
      unfold treeProbability
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      simp
    _ = 1 := historyMass_total x y

theorem geneProbability_nonnegative (x y gamma : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) (i : Fin 15) :
    0 ≤ geneProbability x y gamma i := by
  apply add_nonneg
  · exact mul_nonneg hg0 (treeProbability_nonnegative x y hx0 hx1 hy0 hy1 true i)
  · exact mul_nonneg (by linarith) (treeProbability_nonnegative x y hx0 hx1 hy0 hy1 false i)

theorem geneProbability_total (x y gamma : ℝ) :
    (∑ i : Fin 15, geneProbability x y gamma i) = 1 := by
  simp only [geneProbability, Finset.sum_add_distrib, ← Finset.mul_sum,
    treeProbability_total]
  ring

theorem tree_expectation (x y : ℝ) (parent : Bool) (f : Fin 15 → ℝ) :
    (∑ i : Fin 15, treeProbability x y parent i * f i) =
      ∑ h : Fin 34, historyMass x y h * f (historyIndex parent h) := by
  simp only [treeProbability, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp [ite_mul]

theorem gene_expectation (x y gamma : ℝ) (f : Fin 15 → ℝ) :
    (∑ i : Fin 15, geneProbability x y gamma i * f i) =
      gamma * (∑ h : Fin 34, historyMass x y h * f (historyIndex true h)) +
      (1-gamma) * (∑ h : Fin 34, historyMass x y h * f (historyIndex false h)) := by
  simp only [geneProbability, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [tree_expectation, tree_expectation]

theorem history_gap_true (x y : ℝ) :
    (∑ h : Fin 34, historyMass x y h *
      ((trueCost (historyIndex true h) : ℝ) - (rivalCost (historyIndex true h) : ℝ))) =
      secondRiskComponent x y := by
  simp only [historyIndex_eq_data]
  norm_num [Fin.sum_univ_succ, historyMass, historyIndexData, trueCost,
    rivalCost, secondRiskComponent] <;> ring

theorem history_gap_false (x y : ℝ) :
    (∑ h : Fin 34, historyMass x y h *
      ((trueCost (historyIndex false h) : ℝ) - (rivalCost (historyIndex false h) : ℝ))) =
      firstRiskComponent x y := by
  simp only [historyIndex_eq_data]
  norm_num [Fin.sum_univ_succ, historyMass, historyIndexData, trueCost,
    rivalCost, firstRiskComponent] <;> ring

theorem expected_gap_components (x y gamma : ℝ) :
    expectedDifference x y gamma =
      (1-gamma)*firstRiskComponent x y + gamma*secondRiskComponent x y := by
  unfold expectedDifference
  rw [gene_expectation, history_gap_true, history_gap_false]
  ring

theorem expected_gap_formula (x y gamma : ℝ) :
    expectedDifference x y gamma =
      gamma*(1-x)*(1-y) + x*y^3/3-x*y/2+2*x/3+y-1 := by
  rw [expected_gap_components]
  unfold firstRiskComponent secondRiskComponent
  ring

theorem expected_gap_half (x y : ℝ) :
    expectedDifference x y (1/2) = -1/2+y/2+x/6+x*y^3/3 := by
  rw [expected_gap_formula]
  ring

theorem first_component_lower (x y : ℝ) (hx : (3:ℝ)/4 ≤ x) (hy : (3:ℝ)/4 ≤ y) :
    (19:ℝ)/256 ≤ firstRiskComponent x y := by
  have hy2 : (9:ℝ)/16 ≤ y^2 := by nlinarith [sq_nonneg (y-3/4)]
  have hf : 0 ≤ y^2/3+y/4-5/16 := by nlinarith
  have hb : (83:ℝ)/192 ≤ 2/3-y/2+y^3/3 := by
    have hp := mul_nonneg (by linarith : 0 ≤ y-3/4) hf
    nlinarith [hp]
  have hb0 : 0 ≤ (2:ℝ)/3-y/2+y^3/3 := by linarith
  have hp := mul_nonneg (by linarith : 0 ≤ x-3/4) hb0
  unfold firstRiskComponent
  nlinarith [hp]

theorem second_component_lower (x y : ℝ) (hx : (3:ℝ)/4 ≤ x) (hy : (3:ℝ)/4 ≤ y) :
    (35:ℝ)/256 ≤ secondRiskComponent x y := by
  have hf : 0 ≤ y^2/3+y/4+11/16 := by nlinarith [sq_nonneg y]
  have hb : (35:ℝ)/192 ≤ -1/3+y/2+y^3/3 := by
    have hp := mul_nonneg (by linarith : 0 ≤ y-3/4) hf
    nlinarith [hp]
  have hb0 : 0 ≤ -(1:ℝ)/3+y/2+y^3/3 := by linarith
  have hp := mul_nonneg (by linarith : 0 ≤ x-3/4) hb0
  unfold secondRiskComponent
  nlinarith [hp]

theorem uniform_gap (x y gamma : ℝ)
    (hx : (3:ℝ)/4 ≤ x) (hy : (3:ℝ)/4 ≤ y)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) :
    (19+16*gamma)/256 ≤ expectedDifference x y gamma := by
  have h0 := first_component_lower x y hx hy
  have h1 := second_component_lower x y hx hy
  have hp0 := mul_nonneg (by linarith : 0 ≤ 1-gamma)
    (by linarith : 0 ≤ firstRiskComponent x y-19/256)
  have hp1 := mul_nonneg hg0
    (by linarith : 0 ≤ secondRiskComponent x y-35/256)
  rw [expected_gap_components]
  nlinarith [hp0, hp1]

theorem uniform_gap_positive (x y gamma : ℝ)
    (hx : (3:ℝ)/4 ≤ x) (hy : (3:ℝ)/4 ≤ y)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) :
    0 < expectedDifference x y gamma := by
  have h := uniform_gap x y gamma hx hy hg0 hg1
  linarith

theorem witness_gene_probability (i : Fin 15) :
    geneProbability (9/10) (9/10) (1/2) i = witnessProbabilityData i := by
  simp only [geneProbability, treeProbability, historyIndex_eq_data]
  fin_cases i <;>
    norm_num [historyMass, historyIndexData, Fin.sum_univ_succ, witnessProbabilityData]

theorem witness_gap : expectedDifference (9/10) (9/10) (1/2) = (3187:ℝ)/10000 := by
  rw [expected_gap_formula]
  norm_num

theorem witness_all_inheritance (gamma : ℝ) :
    expectedDifference (9/10) (9/10) gamma = (3137+100*gamma)/10000 := by
  rw [expected_gap_formula]
  ring

theorem witness_difference_law (j : Fin 4) :
    (∑ i : Fin 15, if scoreDifference i = differenceValues j then
      geneProbability (9/10) (9/10) (1/2) i else 0) =
        witnessDifferenceProbability j := by
  simp only [witness_gene_probability]
  fin_cases j <;> norm_num [Fin.sum_univ_succ, scoreDifference, trueCost,
    rivalCost, differenceValues, witnessProbabilityData, witnessDifferenceProbability]

theorem tilt_positive (i : Fin 15) : 0 < tilt i := by
  unfold tilt
  split_ifs <;> norm_num

theorem witness_tilted_moment :
    (∑ i : Fin 15, geneProbability (9/10) (9/10) (1/2) i * tilt i) =
      (9021:ℝ)/10000 := by
  simp only [witness_gene_probability]
  norm_num [Fin.sum_univ_succ, witnessProbabilityData, tilt,
    scoreDifference, trueCost, rivalCost]

theorem tilt_eq_power_ratio (i : Fin 15) :
    tilt i = (2:ℝ)^(rivalCost i) / (2:ℝ)^(trueCost i) := by
  fin_cases i <;> norm_num [tilt, scoreDifference, trueCost, rivalCost]

theorem two_power_product {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    (s.prod fun i => (2:ℝ)^(f i)) = (2:ℝ)^(s.sum f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, pow_add]

theorem sampleMass_nonnegative {m : ℕ} (z : Fin m → Fin 15) : 0 ≤ sampleMass z := by
  apply Finset.prod_nonneg
  intro j _
  exact geneProbability_nonnegative (9/10) (9/10) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (z j)

theorem sampleMass_total (m : ℕ) : (∑ z : Fin m → Fin 15, sampleMass z) = 1 := by
  unfold sampleMass
  rw [← Fintype.prod_sum]
  simp [geneProbability_total]

theorem sample_tilt_ratio {m : ℕ} (z : Fin m → Fin 15) :
    (∏ j, tilt (z j)) =
      (2:ℝ)^(∑ j, rivalCost (z j)) / (2:ℝ)^(∑ j, trueCost (z j)) := by
  simp only [tilt_eq_power_ratio]
  rw [Finset.prod_div_distrib, two_power_product, two_power_product]

theorem sample_tilt_at_least_one {m : ℕ} (z : Fin m → Fin 15)
    (h : (∑ j, trueCost (z j)) ≤ ∑ j, rivalCost (z j)) :
    (1:ℝ) ≤ ∏ j, tilt (z j) := by
  rw [sample_tilt_ratio]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^(∑ j, trueCost (z j)))).mpr
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

theorem sample_tilted_total (m : ℕ) :
    (∑ z : Fin m → Fin 15, sampleMass z * ∏ j, tilt (z j)) =
      ((9021:ℝ)/10000)^m := by
  calc
    _ = ∑ z : Fin m → Fin 15,
        ∏ j, (geneProbability (9/10) (9/10) (1/2) (z j) * tilt (z j)) := by
      apply Finset.sum_congr rfl
      intro z _
      exact (Finset.prod_mul_distrib).symm
    _ = (∑ i : Fin 15, geneProbability (9/10) (9/10) (1/2) i * tilt i)^m := by
      calc
        _ = ∏ _ : Fin m, ∑ i : Fin 15, geneProbability (9/10) (9/10) (1/2) i * tilt i :=
          (Fintype.prod_sum (fun (_ : Fin m) (i : Fin 15) =>
            geneProbability (9/10) (9/10) (1/2) i * tilt i)).symm
        _ = _ := by simp
    _ = _ := by rw [witness_tilted_moment]

theorem witnessRecoveryProbability_nonnegative (m : ℕ) :
    0 ≤ witnessRecoveryProbability m := by
  apply Finset.sum_nonneg
  intro z _
  split_ifs
  · exact sampleMass_nonnegative z
  · exact le_refl 0

theorem witness_recovery_bound (m : ℕ) :
    witnessRecoveryProbability m ≤ ((9021:ℝ)/10000)^m := by
  calc
    _ ≤ ∑ z : Fin m → Fin 15, sampleMass z * ∏ j, tilt (z j) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases h : (∑ j, trueCost (z j)) ≤ ∑ j, rivalCost (z j)
      · rw [if_pos h]
        calc
          sampleMass z = sampleMass z * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (sample_tilt_at_least_one z h)
            (sampleMass_nonnegative z)
      · rw [if_neg h]
        exact mul_nonneg (sampleMass_nonnegative z)
          (Finset.prod_nonneg (fun j _ => (tilt_positive (z j)).le))
    _ = _ := sample_tilted_total m

theorem witness_recovery_tends_to_zero :
    Filter.Tendsto witnessRecoveryProbability Filter.atTop (nhds 0) := by
  exact squeeze_zero witnessRecoveryProbability_nonnegative witness_recovery_bound
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 9021/10000) (by norm_num : (9021:ℝ)/10000 < 1))

theorem graph_probability_alignment : ∀ i, graphGeneCode i = geneCode i := by decide

theorem graph_cost_alignment :
    mdc trueNetwork = trueCost ∧ mdc rivalNetwork = rivalCost := by
  constructor
  · apply List.ofFn_injective
    change List.ofFn (mdc trueNetwork) = [0,0,1,1,2,1,1,3,3,2,3,3,1,3,3]
    exact literal_cost_table.1
  · apply List.ofFn_injective
    change List.ofFn (mdc rivalNetwork) = [0,1,1,1,2,0,1,2,2,2,2,1,1,2,1]
    exact literal_cost_table.2

theorem graph_scores_are_minima (i : Fin 15) :
    ((∀ H, IsHistory trueNetwork i H → mdc trueNetwork i ≤ historyCost trueNetwork H) ∧
      ∃ H, IsHistory trueNetwork i H ∧ historyCost trueNetwork H = mdc trueNetwork i) ∧
    ((∀ H, IsHistory rivalNetwork i H → mdc rivalNetwork i ≤ historyCost rivalNetwork H) ∧
      ∃ H, IsHistory rivalNetwork i H ∧ historyCost rivalNetwork H = mdc rivalNetwork i) := by
  constructor
  · apply mdc_is_minimum trueNetwork true_paths_complete i
    rw [graph_cost_alignment.1]
    fin_cases i <;> norm_num [trueCost]
  · apply mdc_is_minimum rivalNetwork rival_paths_complete i
    rw [graph_cost_alignment.2]
    fin_cases i <;> norm_num [rivalCost]

theorem graph_risk_alignment (x y gamma : ℝ) :
    graphRisk trueNetwork x y gamma - graphRisk rivalNetwork x y gamma =
      expectedDifference x y gamma := by
  simp only [graphRisk, expectedDifference, graph_cost_alignment.1,
    graph_cost_alignment.2, mul_sub, Finset.sum_sub_distrib]

theorem graph_expected_gap (x y gamma : ℝ) :
    graphRisk trueNetwork x y gamma - graphRisk rivalNetwork x y gamma =
      gamma*(1-x)*(1-y) + x*y^3/3-x*y/2+2*x/3+y-1 := by
  rw [graph_risk_alignment, expected_gap_formula]

theorem graph_uniform_gap (x y gamma : ℝ)
    (hx : (3:ℝ)/4 ≤ x) (hy : (3:ℝ)/4 ≤ y)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) :
    (19+16*gamma)/256 ≤
      graphRisk trueNetwork x y gamma - graphRisk rivalNetwork x y gamma := by
  rw [graph_risk_alignment]
  exact uniform_gap x y gamma hx hy hg0 hg1

theorem graph_witness_gap :
    graphRisk trueNetwork (9/10) (9/10) (1/2) -
      graphRisk rivalNetwork (9/10) (9/10) (1/2) = (3187:ℝ)/10000 := by
  rw [graph_risk_alignment, witness_gap]

theorem size_penalty_cancels (x y gamma : ℝ) (penalty : ℕ → ℕ → ℝ) :
    (graphRisk trueNetwork x y gamma + penalty 4 (ReticulationCount trueNetwork)) -
      (graphRisk rivalNetwork x y gamma + penalty 4 (ReticulationCount rivalNetwork)) =
        expectedDifference x y gamma := by
  have hn : ReticulationCount trueNetwork = 1 := by decide
  have hm : ReticulationCount rivalNetwork = 1 := by decide
  rw [hn, hm]
  linarith [graph_risk_alignment x y gamma]

theorem recovery_probability_alignment (m : ℕ) :
    graphRecoveryProbability m = witnessRecoveryProbability m := by
  simp only [graphRecoveryProbability, witnessRecoveryProbability,
    graph_cost_alignment.1, graph_cost_alignment.2]

theorem graph_recovery_bound (m : ℕ) :
    graphRecoveryProbability m ≤ ((9021:ℝ)/10000)^m := by
  rw [recovery_probability_alignment]
  exact witness_recovery_bound m

theorem graph_recovery_tends_to_zero :
    Filter.Tendsto graphRecoveryProbability Filter.atTop (nhds 0) := by
  have h : graphRecoveryProbability = witnessRecoveryProbability :=
    funext recovery_probability_alignment
  rw [h]
  exact witness_recovery_tends_to_zero

theorem exact_selector_bound (m : ℕ) (selected : (Fin m → Fin 15) → Prop)
    [DecidablePred selected]
    (hselect : ∀ z, selected z →
      (∑ j, mdc trueNetwork (z j)) ≤ ∑ j, mdc rivalNetwork (z j)) :
    (∑ z : Fin m → Fin 15, if selected z then sampleMass z else 0) ≤
      ((9021:ℝ)/10000)^m := by
  apply le_trans _ (graph_recovery_bound m)
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : selected z
  · simp [hz, hselect z hz]
  · simp only [hz, if_false]
    split_ifs
    · exact sampleMass_nonnegative z
    · exact le_refl 0

end NetworkMDCChallenge
