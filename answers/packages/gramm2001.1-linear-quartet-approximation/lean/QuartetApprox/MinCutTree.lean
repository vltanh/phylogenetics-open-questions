module
public import QuartetApprox.MinCutFinite
@[expose] public section
namespace QuartetApprox.MinCut

def firstTaxon (V : Finset Nat) : Nat := (V.sort (·≤·)).headD 0

def cutSide (V : Finset Nat) (requests : List (Request Nat)) : Finset Nat :=
  (finiteCut V requests).getD ∅

def buildTree : Nat → Finset Nat → List (Request Nat) → Tree Nat
  | 0,V,_ => .tip (firstTaxon V)
  | fuel+1,V,requests =>
    if V.card≤1 then .tip (firstTaxon V) else
      let A := cutSide V requests
      .fork (buildTree fuel A (restrictRequests A requests))
        (buildTree fuel (V\A) (restrictRequests (V\A) requests))

def minCutTree (V : Finset Nat) (requests : List (Request Nat)) : Tree Nat :=
  buildTree V.card V requests

theorem restricted_cover_set (A : Finset Nat) (requests : List (Request Nat)) :
    ∀ q∈restrictRequests A requests, ∀ x∈[q.close₁,q.close₂,q.far], x∈A := by
  intro q hq x hx
  have h : within A q := of_decide_eq_true (List.mem_filter.mp hq).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem cutSide_shape (V : Finset Nat) (requests : List (Request Nat)) (large : 2≤V.card) :
    cutSide V requests⊆V ∧ (cutSide V requests).Nonempty ∧ (V\cutSide V requests).Nonempty := by
  obtain ⟨A,hA,hsub,hne,hcomp⟩ := finiteCut_shape V requests large
  simpa [cutSide,hA] using And.intro hsub (And.intro hne hcomp)

theorem cutSide_minimum (V : Finset Nat) (requests : List (Request Nat)) (large : 2≤V.card)
    (cover : ∀ q∈requests, ∀ x∈[q.close₁,q.close₂,q.far], x∈V) :
    ∀ B⊆V, B.Nonempty → (V\B).Nonempty → cutCost requests (cutSide V requests)≤cutCost requests B := by
  obtain ⟨A,hA,hsub,hne,hcomp,hmin⟩ := finiteCut_spec V requests large cover
  simpa [cutSide,hA] using hmin

/-- The concrete recursive program terminates on the supplied fuel and returns
exactly the input taxa, with every split certified by the actual min-cut routine. -/
theorem buildTree_spec (fuel : Nat) (V : Finset Nat) (requests : List (Request Nat))
    (nonempty : V.Nonempty) (enough : V.card≤fuel)
    (cover : ∀ q∈requests, ∀ x∈[q.close₁,q.close₂,q.far], x∈V) :
    (labels (buildTree fuel V requests)).Nodup ∧
      (labels (buildTree fuel V requests)).toFinset=V ∧ RecursiveMinCut requests (buildTree fuel V requests) := by
  induction fuel generalizing V requests with
  | zero =>
    have hn := Finset.card_pos.mpr nonempty
    omega
  | succ fuel ih =>
    by_cases small : V.card≤1
    · have card : V.card=1 := by have hn := Finset.card_pos.mpr nonempty; omega
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp card
      simp [buildTree,firstTaxon,RecursiveMinCut,labels]
    have large : 2≤V.card := by omega
    let A := cutSide V requests
    obtain ⟨hsub,hA,hcomp⟩ := cutSide_shape V requests large
    have hcards := Finset.card_sdiff_add_card_eq_card hsub
    have hposA := Finset.card_pos.mpr hA
    have hposC := Finset.card_pos.mpr hcomp
    obtain ⟨hnL,hsL,hrL⟩ := ih A (restrictRequests A requests) hA (by dsimp [A]; omega)
      (restricted_cover_set A requests)
    obtain ⟨hnR,hsR,hrR⟩ := ih (V\A) (restrictRequests (V\A) requests) hcomp (by dsimp [A]; omega)
      (restricted_cover_set (V\A) requests)
    let l := buildTree fuel A (restrictRequests A requests)
    let r := buildTree fuel (V\A) (restrictRequests (V\A) requests)
    change (labels l).Nodup at hnL
    change (labels r).Nodup at hnR
    change (labels l).toFinset=A at hsL
    change (labels r).toFinset=V\A at hsR
    change RecursiveMinCut (restrictRequests A requests) l at hrL
    change RecursiveMinCut (restrictRequests (V\A) requests) r at hrR
    have htotal : (labels (.fork l r)).toFinset=V := by
      simp only [labels,List.toFinset_append,hsL,hsR]
      exact Finset.union_sdiff_of_subset hsub
    have hnd : (labels (.fork l r)).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hnL,hnR,?_⟩
      intro x hx y hy hxy
      have hxA : x∈A := by rw [← hsL]; exact List.mem_toFinset.mpr hx
      have hyC : y∈V\A := by rw [← hsR]; exact List.mem_toFinset.mpr hy
      exact (Finset.mem_sdiff.mp hyC).2 (hxy ▸ hxA)
    have hroot : minimumAtRoot requests l r := by
      intro B hB hneB hcompB
      rw [htotal] at hB hcompB
      change cutCost requests (labels l).toFinset≤cutCost requests B
      rw [hsL]
      exact cutSide_minimum V requests large cover B hB hneB hcompB
    have hrec : RecursiveMinCut requests (.fork l r) := by
      exact ⟨hroot,by simpa only [hsL] using hrL,by simpa only [hsR] using hrR⟩
    have heq : buildTree (fuel+1) V requests=.fork l r := by
      simp only [buildTree,if_neg small]
      rfl
    rw [heq]
    exact ⟨hnd,htotal,hrec⟩

/-- The executable integral Min-Cut-Split tree satisfies the original weighted
n−2 approximation guarantee against every actual comparator tree. -/
theorem minCutTree_approximation (V : Finset Nat) (requests : List (Request Nat))
    (nonempty : V.Nonempty)
    (proper : ∀ q∈requests, [q.close₁,q.close₂,q.far].Nodup)
    (cover : ∀ q∈requests, ∀ x∈[q.close₁,q.close₂,q.far], x∈V)
    (comparator : Tree Nat) (unique : (labels comparator).Nodup) (same : (labels comparator).toFinset=V) :
    (labels (minCutTree V requests)).Nodup ∧ (labels (minCutTree V requests)).toFinset=V ∧
      tripleLoss (minCutTree V requests) requests≤(V.card-2)*tripleLoss comparator requests := by
  obtain ⟨hnd,hlabels,hrec⟩ := buildTree_spec V.card V requests nonempty (le_refl _) cover
  change (labels (minCutTree V requests)).Nodup at hnd
  change (labels (minCutTree V requests)).toFinset=V at hlabels
  change RecursiveMinCut requests (minCutTree V requests) at hrec
  have hp : (labels comparator).Perm (labels (minCutTree V requests)) := by
    apply (List.perm_ext_iff_of_nodup unique hnd).mpr
    intro x
    rw [← List.mem_toFinset,← List.mem_toFinset,hlabels,same]
  refine ⟨hnd,hlabels,?_⟩
  have hc : ∀ q∈requests, ∀ x∈[q.close₁,q.close₂,q.far], x∈labels (minCutTree V requests) := by
    intro q hq x hx
    apply List.mem_toFinset.mp
    rw [hlabels]
    exact cover q hq x hx
  have ha := recursive_approximation (minCutTree V requests) requests hrec hnd proper hc comparator hp
  have hcard : (labels (minCutTree V requests)).length=V.card := by
    calc
      _ = ((labels (minCutTree V requests)).toFinset).card := (List.toFinset_card_of_nodup hnd).symm
      _ = V.card := congrArg Finset.card hlabels
  simpa only [hcard] using ha

end QuartetApprox.MinCut
