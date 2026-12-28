import Mathlib

/-!
Finite, explicit Kingman histories for a four-taxon hybrid-leaf network.
The coefficients are the usual transition probabilities for two and three
lineages. Outcomes are computed by merging literal leaf masks; the displayed
table below is proved equal to that computation, rather than postulated.
-/
open scoped BigOperators
noncomputable section
namespace NetworkMDC

/-- The two nontrivial gene clusters, encoded as a sum of powers of two.
A taxon `j` has mask `2^j`; a cluster has the bitwise union of its masks.
The ordering agrees with the fifteen concrete gene graphs. -/
def geneCode : Fin 15 → ℕ := ![
  20480,16448,17408,4104,1056,576,192,136,160,3072,2056,2560,
  12288,8224,8704]

/-- Current lineages and the accumulated nontrivial cluster code. -/
abbrev CoalescentState := List ℕ × ℕ

/-- Merge two indexed lineages. In the histories below `i < j`, and both
indices are in range. The final four-taxon cluster is deliberately omitted. -/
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

/-- Once three lineages enter the ancestral population, there are three
equiprobable choices for the first pair; the second merger is forced. -/
def finishThree (s : CoalescentState) (k : Fin 3) : ℕ :=
  (mergeLineages (mergeThree s k) 0 1).2

def addOutgroup (s : CoalescentState) : CoalescentState := (s.1 ++ [1], s.2)

/-- `true` chooses the parental caterpillar `(((2,3),1),0)`;
`false` chooses `(((1,2),3),0)`. The outgroup enters only at the root. -/
def initialLineages (parent : Bool) : CoalescentState :=
  (if parent then [4,8,2] else [2,4,8], 0)

/-- The 34 mutually exclusive ordered-history cases:
0: cherry and middle mergers;
1..3: cherry merger, then one of three root histories;
4..12: one of three middle pairs, then one of three root histories;
13..15: two middle mergers, with one of three first pairs;
16..33: all four lineages reach the root, with 6 times 3 histories. -/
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

/-- Decode a computed cluster code into the common fifteen-tree indexing.
The final branch is harmless: `historyIndex_sound` checks every history. -/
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

theorem geneCode_injective : Function.Injective geneCode := by decide

set_option maxRecDepth 100000 in
theorem historyIndex_sound :
    ∀ (parent : Bool) (h : Fin 34), geneCode (historyIndex parent h) = historyCode parent h := by
  decide

/-- Evaluation cache, checked against the preceding literal merger computation. -/
def historyIndexData (parent : Bool) : Fin 34 → Fin 15 :=
  if parent then ![
    0,0,3,12,0,3,12,1,5,6,2,4,9,0,1,2,3,0,12,5,1,6,4,13,8,
    4,2,9,5,14,11,3,7,10]
  else ![
    1,1,5,6,1,5,6,2,4,9,0,3,12,1,2,0,5,1,6,4,2,9,3,7,10,
    3,0,12,4,8,13,5,11,14]

set_option maxRecDepth 100000 in
theorem historyIndex_eq_data :
    ∀ (parent : Bool) (h : Fin 34), historyIndex parent h = historyIndexData parent h := by
  decide

/-- `x = exp(-t)` is survival on the cherry population and `y = exp(-u)`
is two-lineage survival on the next population. For three entering lineages,
the zero-, one-, and two-merger probabilities are respectively
`y^3`, `3*(y-y^3)/2`, and `1-3*y/2+y^3/2`.
Division by 3 or 18 assigns their exchangeable ordered histories. -/
def historyMass (x y : ℝ) (h : Fin 34) : ℝ :=
  if h.val = 0 then (1-x)*(1-y)
  else if h.val ≤ 3 then (1-x)*y/3
  else if h.val ≤ 12 then x*(y-y^3)/6
  else if h.val ≤ 15 then x*(1/3-y/2+y^3/6)
  else x*y^3/18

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

def treeProbability (x y : ℝ) (parent : Bool) (i : Fin 15) : ℝ :=
  ∑ h : Fin 34, if historyIndex parent h = i then historyMass x y h else 0

/-- With a single sampled allele below the hybrid vertex, exactly one
parental population is chosen. There is no independent-lineage approximation. -/
def geneProbability (x y gamma : ℝ) (i : Fin 15) : ℝ :=
  gamma * treeProbability x y true i + (1-gamma) * treeProbability x y false i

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

/-- Expectations may be evaluated on the 34 literal histories, avoiding a
large expanded fifteen-by-thirty-four sum. -/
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

end NetworkMDC
