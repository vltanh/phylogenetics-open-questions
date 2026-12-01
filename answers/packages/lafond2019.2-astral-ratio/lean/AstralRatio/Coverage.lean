module

public import AstralRatio.SupportCharts

@[expose] public section

namespace AstralRatio

variable {k H m : ℕ}

/-- The ordinary set of unordered quartet supports on the actual taxon type. -/
abbrev QuartetSet (k H m : ℕ) :=
  ↥((Finset.univ : Finset (Taxon k H m)).powersetCard 4)

def assemble (P : Finset (Fin k)) (B : Finset (Fin H))
    (C D : Finset (Fin (m+1))) : Finset (Taxon k H m) :=
  P.image pTag ∪ (B.image bTag ∪ (C.image cTag ∪ D.image dTag))

def extractP (S : Finset (Taxon k H m)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => pTag i ∈ S)
def extractB (S : Finset (Taxon k H m)) : Finset (Fin H) :=
  Finset.univ.filter (fun i => bTag i ∈ S)
def extractC (S : Finset (Taxon k H m)) : Finset (Fin (m+1)) :=
  Finset.univ.filter (fun i => cTag i ∈ S)
def extractD (S : Finset (Taxon k H m)) : Finset (Fin (m+1)) :=
  Finset.univ.filter (fun i => dTag i ∈ S)

theorem assemble_card (P : Finset (Fin k)) (B : Finset (Fin H))
    (C D : Finset (Fin (m+1))) :
    (assemble P B C D).card = P.card + B.card + C.card + D.card := by
  have hP : Disjoint (P.image (@pTag k H m))
      (B.image bTag ∪ (C.image cTag ∪ D.image dTag)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simpa [pTag, bTag, cTag, dTag] using hy
  have hB : Disjoint (B.image (@bTag k H m))
      (C.image cTag ∪ D.image dTag) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simpa [bTag, cTag, dTag] using hy
  have hC : Disjoint (C.image (@cTag k H m)) (D.image dTag) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simpa [cTag, dTag] using hy
  rw [assemble, Finset.card_union_of_disjoint hP, Finset.card_union_of_disjoint hB,
    Finset.card_union_of_disjoint hC,
    Finset.card_image_of_injective P pTag_injective,
    Finset.card_image_of_injective B bTag_injective,
    Finset.card_image_of_injective C cTag_injective,
    Finset.card_image_of_injective D dTag_injective]
  omega

@[simp] theorem extractP_assemble (P : Finset (Fin k)) (B : Finset (Fin H))
    (C D : Finset (Fin (m+1))) : extractP (assemble P B C D) = P := by
  ext i
  simp [extractP, assemble, pTag, bTag, cTag, dTag]
@[simp] theorem extractB_assemble (P : Finset (Fin k)) (B : Finset (Fin H))
    (C D : Finset (Fin (m+1))) : extractB (assemble P B C D) = B := by
  ext i
  simp [extractB, assemble, pTag, bTag, cTag, dTag]
@[simp] theorem extractC_assemble (P : Finset (Fin k)) (B : Finset (Fin H))
    (C D : Finset (Fin (m+1))) : extractC (assemble P B C D) = C := by
  ext i
  simp [extractC, assemble, pTag, bTag, cTag, dTag]
@[simp] theorem extractD_assemble (P : Finset (Fin k)) (B : Finset (Fin H))
    (C D : Finset (Fin (m+1))) : extractD (assemble P B C D) = D := by
  ext i
  simp [extractD, assemble, pTag, bTag, cTag, dTag]

theorem assemble_extracts (S : Finset (Taxon k H m)) :
    assemble (extractP S) (extractB S) (extractC S) (extractD S) = S := by
  ext x
  rcases x with (i | j) | (u | v) <;>
    simp [assemble, extractP, extractB, extractC, extractD, pTag, bTag, cTag, dTag] <;>
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem extracts_card_sum (S : Finset (Taxon k H m)) :
    (extractP S).card + (extractB S).card + (extractC S).card + (extractD S).card =
      S.card := by
  simpa only [assemble_card] using congrArg Finset.card (assemble_extracts S)

def supportTaxa (q : Support k H (m+1)) : Finset (Taxon k H m) :=
  assemble (pSet q) (bSet q) (cSet q) (dSet q)

theorem fourSet_supportTaxa (q : Support k H (m+1)) :
    fourSet (quartetEmbedding q) = supportTaxa q := by
  simp [fourSet_embedding, quartetList, selectedA, selectedC, selectedD,
    selectedList, supportTaxa, assemble, List.toFinset_append, List.toFinset_map,
    Finset.union_assoc]

theorem supportTaxa_card (q : Support k H (m+1)) : (supportTaxa q).card = 4 := by
  rw [supportTaxa, assemble_card, pSet_card, bSet_card, cSet_card, dSet_card]
  exact q.1.2

/-- Block selections uniquely determine a dependent support, including its count
    vector. The dependent cardinality proofs carry no additional information. -/
theorem support_ext_from_sets (q r : Support k H (m+1))
    (hp : pSet q = pSet r) (hb : bSet q = bSet r)
    (hc : cSet q = cSet r) (hd : dSet q = dSet r) : q = r := by
  have hpv : q.1.1.1.val = r.1.1.1.val := by
    rw [← pSet_card q, ← pSet_card r, hp]
  have hbv : q.1.1.2.1.val = r.1.1.2.1.val := by
    rw [← bSet_card q, ← bSet_card r, hb]
  have hcv : q.1.1.2.2.1.val = r.1.1.2.2.1.val := by
    rw [← cSet_card q, ← cSet_card r, hc]
  have hdv : q.1.1.2.2.2.val = r.1.1.2.2.2.val := by
    rw [← dSet_card q, ← dSet_card r, hd]
  have hv : q.1 = r.1 := by
    apply Subtype.ext
    exact Prod.ext (Fin.ext hpv)
      (Prod.ext (Fin.ext hbv) (Prod.ext (Fin.ext hcv) (Fin.ext hdv)))
  cases q with
  | mk vq tq =>
    cases r with
    | mk vr tr =>
      dsimp only at hv
      cases hv
      apply congrArg (fun x : SupportFiber k H (m+1) vq => Sigma.mk vq x)
      rcases tq with ⟨pq, bq, cq, dq⟩
      rcases tr with ⟨pr, br, cr, dr⟩
      exact Prod.ext (Subtype.ext hp)
        (Prod.ext (Subtype.ext hb) (Prod.ext (Subtype.ext hc) (Subtype.ext hd)))

def supportQuartet (q : Support k H (m+1)) : QuartetSet k H m :=
  ⟨supportTaxa q, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, supportTaxa_card q⟩⟩

def extractedDistribution (S : QuartetSet k H m) : Distribution :=
  have hs := extracts_card_sum S.1
  have hfour : S.1.card = 4 := (Finset.mem_powersetCard.mp S.2).2
  ⟨(⟨(extractP S.1).card, by omega⟩,
     ⟨(extractB S.1).card, by omega⟩,
     ⟨(extractC S.1).card, by omega⟩,
     ⟨(extractD S.1).card, by omega⟩), by
       dsimp [countTotal]
       omega⟩

def supportOfQuartet (S : QuartetSet k H m) : Support k H (m+1) :=
  ⟨extractedDistribution S,
    ⟨extractP S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩,
    ⟨extractB S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩,
    ⟨extractC S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩,
    ⟨extractD S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩⟩

@[simp] theorem pSet_supportOfQuartet (S : QuartetSet k H m) :
    pSet (supportOfQuartet S) = extractP S.1 := rfl
@[simp] theorem bSet_supportOfQuartet (S : QuartetSet k H m) :
    bSet (supportOfQuartet S) = extractB S.1 := rfl
@[simp] theorem cSet_supportOfQuartet (S : QuartetSet k H m) :
    cSet (supportOfQuartet S) = extractC S.1 := rfl
@[simp] theorem dSet_supportOfQuartet (S : QuartetSet k H m) :
    dSet (supportOfQuartet S) = extractD S.1 := rfl

theorem supportQuartet_supportOfQuartet (S : QuartetSet k H m) :
    supportQuartet (supportOfQuartet S) = S := by
  apply Subtype.ext
  exact assemble_extracts S.1

theorem supportOfQuartet_supportQuartet (q : Support k H (m+1)) :
    supportOfQuartet (supportQuartet q) = q := by
  apply support_ext_from_sets <;> simp [supportQuartet, supportTaxa]

/-- Exact bijection between block coordinates and all unordered four-taxon
    subsets. Consequently sums over Support are the ordinary quartet sums. -/
def supportEquivQuartets (k H m : ℕ) : Support k H (m+1) ≃ QuartetSet k H m where
  toFun := supportQuartet
  invFun := supportOfQuartet
  left_inv := supportOfQuartet_supportQuartet
  right_inv := supportQuartet_supportOfQuartet

theorem supportEquivQuartets_val (q : Support k H (m+1)) :
    (supportEquivQuartets k H m q).1 = fourSet (quartetEmbedding q) :=
  (fourSet_supportTaxa q).symm

theorem fourSet_embedding_injective :
    Function.Injective (fun q : Support k H (m+1) => fourSet (quartetEmbedding q)) := by
  intro q r h
  apply (supportEquivQuartets k H m).injective
  apply Subtype.ext
  simpa only [supportEquivQuartets_val] using h

theorem quartet_support_coverage (S : Finset (Taxon k H m)) (hS : S.card = 4) :
    ∃ q : Support k H (m+1), fourSet (quartetEmbedding q) = S := by
  let qS : QuartetSet k H m :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
  obtain ⟨q, hq⟩ := (supportEquivQuartets k H m).surjective qS
  refine ⟨q, ?_⟩
  simpa only [supportEquivQuartets_val] using congrArg Subtype.val hq

theorem support_quartet_sum {R : Type*} [AddCommMonoid R]
    (f : QuartetSet k H m → R) :
    (∑ q : Support k H (m+1), f (supportEquivQuartets k H m q)) = ∑ S, f S :=
  Fintype.sum_equiv (supportEquivQuartets k H m) _ _ (fun _ => rfl)

end AstralRatio
