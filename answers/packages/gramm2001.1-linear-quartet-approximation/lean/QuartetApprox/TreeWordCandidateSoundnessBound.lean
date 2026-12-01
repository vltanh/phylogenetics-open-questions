module
public import QuartetApprox.TreeWordCandidateSoundnessCongr
@[expose] public section
namespace QuartetApprox.TreeWordCandidateSoundness
open TreeWordTemplate TreeWordClassData TreeWordLocalCollection

theorem group_attachment (n : Nat) (A : Finset Nat) (target : Tree Nat) (valid : onLabels n target)
    (loc : Nat → Finset Nat) (agrees : ∀ x∈Finset.range n\A,loc x=truePlace A x target) (e : Finset Nat) :
    placementGroup (Finset.range n\A) loc e=attachmentGroup A target e := by
  rw [placementGroup_congr (Finset.range n\A) loc (fun x => truePlace A x target) agrees]
  simp only [placementGroup,attachmentGroup,clade_onLabels n target valid]

/-- The actual computed placement agrees with the comparator only on the
extra taxa. This is enough to transfer every concrete projected request. -/
theorem family_bound {b : Nat} (n : Nat) (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (hn : ∀ i,anchor i<n) (T : Tree Nat) (valid : onLabels b T)
    (index : Nat → Fin (edgeNames T).length) (target : Tree Nat) (targetValid : onLabels n target)
    (data : Profile) (f : ℚ) (hf : 1≤f)
    (pruned : prune (fun x => decide (x∈(List.ofFn anchor).toFinset)) target=some (rename (anchorLabel anchor) T))
    (groups : ∀ e∈edgeNames (rename (anchorLabel anchor) T),
      ((attachmentGroup (List.ofFn anchor).toFinset target e).card:ℚ)≤f)
    (agrees : ∀ x∈extra n anchor T,placement anchor T index x=truePlace (List.ofFn anchor).toFinset x target)
    (N : Finset Nat → Tree Nat)
    (good : ∀ e∈edgeNames (rename (anchorLabel anchor) T),
      GoodLocal (rename (anchorLabel anchor) T) (extra n anchor T) (placement anchor T index)
        (completeRequests n data) e (N e)) :
    let out := install (fun e => substitute (fun x => .tip (optionDecode x)) (N e)) (rename (anchorLabel anchor) T)
    onLabels n out ∧ (score 3 n data out:ℚ)≤f*score 3 n data target := by
  let A := (List.ofFn anchor).toFinset
  let B := rename (anchorLabel anchor) T
  let loc := placement anchor T index
  let trueLoc := fun x => truePlace A x target
  have extraEq : extra n anchor T=Finset.range n\A := by
    simp only [extra,actual_clade anchor T valid,A]
  have agreeTrue : ∀ x∈Finset.range n\A,loc x=trueLoc x := by
    intro x hx
    exact agrees x (extraEq.symm ▸ hx)
  have sub : A⊆Finset.range n := by
    dsimp only [A]
    rw [← actual_clade anchor T valid]
    exact actual_sub n anchor hn T valid
  have hgroup (e : Finset Nat) : placementGroup (extra n anchor T) loc e=attachmentGroup A target e := by
    rw [extraEq]
    exact group_attachment n A target targetValid loc agreeTrue e
  have hlabels : ∀ e∈edgeNames B,(labels (N e)).Perm
      ((none::(attachmentGroup A target e).toList.map some).map optionCode) := by
    intro e he
    have h := (good e he).1.trans (TreeWordLocalInput.vertices_perm (extra n anchor T) loc e)
    simpa only [hgroup e] using h
  have hrequests (e : Finset Nat) :
      TreeWordLocalInput.requests B (extra n anchor T) loc (completeRequests n data) e=
      (sanitizedRequests (localDomain (Finset.range n\A) trueLoc e)
        (projectedRequests B (Finset.range n\A) trueLoc (completeRequests n data) e)).map (mapRequest optionCode) := by
    rw [extraEq,localRequests_congr B (Finset.range n\A) loc trueLoc (completeRequests n data) agreeTrue e]
    rfl
  have hrecursive : ∀ e∈edgeNames B,MinCut.RecursiveMinCut
      ((sanitizedRequests (localDomain (Finset.range n\A) trueLoc e)
        (projectedRequests B (Finset.range n\A) trueLoc (completeRequests n data) e)).map (mapRequest optionCode)) (N e) := by
    intro e he
    rw [← hrequests e]
    exact (good e he).2
  exact rooted_projected_solver n A B target targetValid sub pruned data f hf groups N hlabels hrecursive

theorem indexed_bound {b : Nat} (n : Nat) (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (hn : ∀ i,anchor i<n) (T : Tree Nat) (valid : onLabels b T)
    (index : Nat → Fin (edgeNames T).length) (target : Tree Nat) (targetValid : onLabels n target)
    (data : Profile) (f : ℚ) (hf : 1≤f)
    (pruned : prune (fun x => decide (x∈(List.ofFn anchor).toFinset)) target=some (rename (anchorLabel anchor) T))
    (groups : ∀ e∈edgeNames (rename (anchorLabel anchor) T),
      ((attachmentGroup (List.ofFn anchor).toFinset target e).card:ℚ)≤f)
    (agrees : ∀ x∈extra n anchor T,placement anchor T index x=truePlace (List.ofFn anchor).toFinset x target)
    (N : Fin (edgeNames T).length → Tree Nat)
    (good : ∀ i,GoodLocal (rename (anchorLabel anchor) T) (extra n anchor T) (placement anchor T index)
      (completeRequests n data) (actualEdge anchor T i) (N i)) :
    let out := install (fun e => substitute (fun x => .tip (optionDecode x)) (localFamily anchor T N e))
      (rename (anchorLabel anchor) T)
    onLabels n out ∧ (score 3 n data out:ℚ)≤f*score 3 n data target := by
  exact family_bound n anchor hi hn T valid index target targetValid data f hf pruned groups agrees
    (localFamily anchor T N) (localFamily_spec anchor hi T valid N _ good)

end QuartetApprox.TreeWordCandidateSoundness
