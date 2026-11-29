module
public import LocalVisits
@[expose] public section
namespace MultisetReconstruction
variable {I S : Type*} [Fintype I] [Nonempty I] [DecidableEq I] [DecidableEq S]

def Visit.same : Visit → ℕ | .sameSide => 1 | _ => 0

theorem same_path (vs : List Visit) : ((vs.map Visit.count).prod).factorization 3 = (vs.map Visit.same).sum := by
  have nonzero (L : List Visit) : (L.map Visit.count).prod ≠ 0 := by
    induction L with
    | nil => decide
    | cons v l ih =>
      change v.count * _ ≠ 0
      exact Nat.mul_ne_zero (by cases v <;> decide) ih
  induction vs with
  | nil => simp
  | cons v l ih =>
    have h : v.count ≠ 0 := by cases v <;> decide
    simp only [List.map_cons,List.prod_cons,List.sum_cons,Nat.factorization_mul h (nonzero l),
      Finsupp.add_apply,ih]
    have eq : v.count.factorization 3 = v.same := by
      cases v <;> norm_num [Visit.count,Visit.same,Nat.factorization]
    rw [eq]

theorem literal_same_visits {V : Type} {G : SimpleGraph V} {s t L} (h : Traversal G s t L) :
    (Nat.card (Paths G s t)).factorization 3 = (L.map Visit.same).sum := by
  rw [traversal_count h,same_path]

def toll (s : Option I → S) (a b : Option I) : ℕ := if s a = s b then 1 else 0

def baseline (h up : I → ℕ) : ℕ :=
  (Finset.univ.image (fun i=>up i-h i)).min' (Finset.univ_nonempty.image _)

def readSide (h up : I → ℕ) (across : I → I → ℕ) : Option I → Option I → Prop
  | none,none => True
  | some i,none | none,some i => baseline h up < up i-h i
  | some i,some j => i=j ∨ across i j = h i+h j+1

omit [DecidableEq I] in
theorem side_baseline (s : Option I → S) (h up : I → ℕ) (exterior : ℕ)
    (formula : ∀ i, up i = h i+exterior+toll s (some i) none)
    (other : ∃ i, s (some i) ≠ s none) : baseline h up = exterior := by
  let A := Finset.univ.image (fun i=>up i-h i)
  have hA : A.Nonempty := Finset.univ_nonempty.image _
  change A.min' hA = exterior
  apply Nat.le_antisymm
  · obtain ⟨i,hi⟩ := other
    have hmin := Finset.min'_le A _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    simpa [formula,toll,hi] using hmin
  · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (Finset.min'_mem A hA)
    rw [← eq,formula]
    omega

omit [DecidableEq I] in
/-- Recover all three kinds of side comparison on the actual set of
incident ports, from count exponents and already known child contributions. -/
theorem readSide_iff (s : Option I → S) (h up : I → ℕ) (across : I → I → ℕ) (exterior : ℕ)
    (upward : ∀ i, up i = h i+exterior+toll s (some i) none)
    (internal : ∀ i j, i≠j → across i j = h i+h j+toll s (some i) (some j))
    (other : ∃ i, s (some i) ≠ s none) (i j : Option I) :
    readSide h up across i j ↔ s i = s j := by
  have base := side_baseline s h up exterior upward other
  have hit (a : I) : baseline h up < up a - h a ↔ s (some a) = s none := by
    by_cases eq : s (some a)=s none <;> simp [base,upward,toll,eq]; omega
  cases i with
  | none =>
    cases j with
    | none => simp [readSide]
    | some b =>
      exact (hit b).trans eq_comm
  | some a =>
    cases j with
    | none =>
      exact hit a
    | some b =>
      by_cases same : a=b
      · subst b; simp [readSide]
      · by_cases eq : s (some a)=s (some b) <;> simp [readSide,same,internal a b same,toll,eq]

def thetaVisit (s : Option I → S) (a b : Option I) : Visit :=
  if s a=s b then .sameSide else .differentSides

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem thetaVisit_same (s : Option I → S) (a b : Option I) :
    (thetaVisit s a b).same = toll s a b := by
  by_cases eq : s a=s b <;> simp [thetaVisit,toll,eq,Visit.same]

omit [DecidableEq I] in
/-- The side decoder reads exponents of path counts on a single graph.
The geometric input splits each witnessed traversal into the two branch
routes and the current theta visit, without assuming any numerical data. -/
theorem read_literal_theta {V : Type} (G : SimpleGraph V) (portTip : I → V) (rootTip : V)
    (s : Option I → S) (inside : I → List Visit) (outside : List Visit)
    (upTrace : ∀ i, Traversal G (portTip i) rootTip
      (inside i ++ thetaVisit s (some i) none :: outside))
    (crossTrace : ∀ i j, i≠j → Traversal G (portTip i) (portTip j)
      (inside i ++ thetaVisit s (some i) (some j) :: (inside j).reverse))
    (other : ∃ i, s (some i) ≠ s none) (a b : Option I) :
    readSide (fun i=>((inside i).map Visit.same).sum)
      (fun i=>(Nat.card (Paths G (portTip i) rootTip)).factorization 3)
      (fun i j=>(Nat.card (Paths G (portTip i) (portTip j))).factorization 3) a b ↔ s a=s b := by
  apply readSide_iff s _ _ _ ((outside.map Visit.same).sum) _ _ other a b
  · intro i
    rw [literal_same_visits (upTrace i)]
    simp [thetaVisit_same]
    omega
  · intro i j h
    rw [literal_same_visits (crossTrace i j h)]
    simp [thetaVisit_same]
    omega

end MultisetReconstruction
