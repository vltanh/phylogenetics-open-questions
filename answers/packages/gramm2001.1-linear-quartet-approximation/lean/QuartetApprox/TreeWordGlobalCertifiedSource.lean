module
public import QuartetApprox.TreeWordGlobalCode
public import QuartetApprox.TreeWordCandidateSoundnessCorrections
public import QuartetApprox.RootedBounds
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open TreeWordTemplate TreeWordClassData TreeWordClasses TreeWordLocalCollection

theorem indexFunction_edits_congr {b : Nat} (anchor : Fin b → Nat) (T : Tree Nat) (data : Profile)
    (first second : List (Nat×Nat)) (same : first=second)
    {hfirst : ∀ edit∈first,edit.2<(edgeNames T).length}
    {hsecond : ∀ edit∈second,edit.2<(edgeNames T).length} :
    indexFunction anchor T data first hfirst=indexFunction anchor T data second hsecond := by
  subst second
  rfl

/-- The original low-error backbone supplies a token visited by the actual
mixed-bound controller. Every actual local-solver family on this branch
has the required score; no particular local-solver tie choice is assumed. -/
theorem source_certified (ε : ℚ) (pos : 0<ε) (b R n : Nat) (hb : 2≤b) (hn : 2*b≤n)
    (coefficient : 8≤ε*b) (C : ℚ) (rounding : 12*(b:ℚ)^2*C≤R)
    (target : Tree Nat) (valid : onLabels n target) (data : Profile)
    (density : (score 3 n data target:ℚ)≤C*(n:ℚ)^2) :
    ∃ T∈backboneTrees (List.range b) b,onLabels b T ∧
      ∃ count≤R,∃ tuple∈TreeWordEnumerate.tuples (Loops.bounds b count n (edgeCount b)),
        Certifies b n data ⟨T,count,tuple⟩ (ε*n*score 3 n data target) := by
  obtain ⟨anchor,ordered,anchorBound,_anchorTuple,T,member,templateValid,pruned,groups,
      numeric,length,bounded,labelBound,_editTuple,locations⟩ :=
    TreeWordCandidateSoundness.Corrections.enumerated_numeric_witness n b R hb hn target valid data C density rounding
  have editBound : ∀ edit∈numeric,edit.1<n ∧ edit.2<edgeCount b := by
    intro edit he
    exact ⟨labelBound edit he,by simpa only [template_edges b T templateValid] using bounded edit he⟩
  obtain ⟨tupleMember,anchorEq,editsEq⟩ := Loops.sourceTuple_complete anchor numeric n (edgeCount b) anchorBound editBound
  have factor : 1≤ε*(n:ℚ) := by
    have bn : (b:ℚ)≤n := by exact_mod_cast (show b≤n by omega)
    have scaled := mul_le_mul_of_nonneg_left bn pos.le
    linarith
  have groupsQ : ∀ e∈edgeNames (rename (anchorLabel anchor) T),
      ((attachmentGroup (List.ofFn anchor).toFinset target e).card:ℚ)≤ε*n := by
    intro e he
    exact backbone_group_coefficient n b _ (by omega) hn ε coefficient (groups e he)
  refine ⟨T,member,templateValid,numeric.length,length,Loops.sourceTuple anchor numeric,tupleMember,?_⟩
  simp only [Certifies,Loops.tupleAnchors_sourceTuple,Loops.tupleEdits_sourceTuple]
  refine ⟨ordered,bounded,?_⟩
  intro N good
  simp only [indexFunction_edits_congr anchor T data _ numeric editsEq (hsecond := bounded)] at good
  have quality := TreeWordCandidateSoundness.indexed_bound n anchor ordered.injective anchorBound T templateValid
    (indexFunction anchor T data numeric bounded) target valid data (ε*n) factor pruned groupsQ locations N good
  exact quality.2

end QuartetApprox.TreeWordGlobal
