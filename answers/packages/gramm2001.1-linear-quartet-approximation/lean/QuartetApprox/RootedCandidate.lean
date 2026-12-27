module
public import QuartetApprox.Decorations
public import QuartetApprox.LocalSolver
public import QuartetApprox.SanitizedDecomposition
public import QuartetApprox.ProfileRequests
public import QuartetApprox.ProjectedRouting
@[expose] public section
namespace QuartetApprox

theorem rational_sum_comparison (xs : List α) (alg opt : α → Nat) (f : ℚ)
    (bound : ∀ x∈xs, (alg x:ℚ)≤ f*opt x) :
    ((xs.map alg).sum:ℚ)≤ f*(xs.map opt).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hhead := bound x (by simp)
    have htail := ih (fun y hy => bound y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    nlinarith

theorem rational_fixed_sum (xs : List α) (alg opt : α → Nat) (C : Nat) (f : ℚ) (hf : 1≤ f)
    (bound : ∀ x∈xs, (alg x:ℚ)≤ f*opt x) :
    ((C+(xs.map alg).sum:Nat):ℚ)≤ f*((C+(xs.map opt).sum:Nat):ℚ) := by
  have hsum := rational_sum_comparison xs alg opt f bound
  have hC : (C:ℚ)≤ f*C := by nlinarith [show (0:ℚ)≤ C by positivity]
  simp only [Nat.cast_add]
  nlinarith

/-- Valid marked local outputs install to a tree on the intended complete leaf set. -/
theorem installed_onLabels (m : Nat) (B : Tree Nat) (A : Finset Nat)
    (hB : clade B=A) (unique : (labels B).Nodup) (sub : A⊆Finset.range m)
    (loc : Nat → Finset Nat) (inEdges : ∀ x∈Finset.range m\A, loc x∈edgeNames B)
    (U : Finset Nat → Tree (Option Nat))
    (hU : ∀ e∈edgeNames B, (labels (U e)).Perm
      (none::((Finset.range m\A).filter (fun x => loc x=e)).toList.map some)) : onLabels m (install U B) := by
  have apart : Disjoint (Finset.range m\A) (clade B) := by rw [hB]; exact Finset.sdiff_disjoint
  have hnd := install_nodup B unique _ loc apart inEdges U hU
  have hclade := clade_install B (fun e => (Finset.range m\A).filter (fun x => loc x=e)) U hU
  rw [groups_union B _ loc inEdges,hB,Finset.union_sdiff_of_subset sub] at hclade
  apply (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr
  intro x
  simp only [← mem_clade,hclade,Finset.mem_range,List.mem_range]

/-- Exact semantic guarantee for the true-placement branch of the source
backbone algorithm, using actual Nat min-cut outputs and original marker trees. -/
theorem rooted_projected_solver (m : Nat) (A : Finset Nat) (B t : Tree Nat)
    (valid : onLabels m t) (sub : A⊆Finset.range m)
    (hp : prune (fun x => decide (x∈A)) t=some B) (data : Profile) (f : ℚ) (hf : 1≤ f)
    (groups : ∀ e∈edgeNames B, ((attachmentGroup A t e).card:ℚ)≤ f) :
    let objective := projectedRequests B (Finset.range m\A)
      (fun x => truePlace A x t) (completeRequests m data)
      ∀ N : Finset Nat → Tree Nat,
      (∀ e∈edgeNames B, (labels (N e)).Perm
        ((none::(attachmentGroup A t e).toList.map some).map optionCode)) →
      (∀ e∈edgeNames B, MinCut.RecursiveMinCut
        ((sanitizedRequests (localDomain (Finset.range m\A) (fun x => truePlace A x t) e)
          (objective e)).map (mapRequest optionCode)) (N e)) →
      let U := fun e => substitute (fun x => .tip (optionDecode x)) (N e)
      onLabels m (install U B) ∧ (score 3 m data (install U B):ℚ)≤ f*score 3 m data t := by
  dsimp only
  have htnd := nodup_onLabels m t valid
  have hBnd := prune_nodup _ t B htnd hp
  have hB : clade B=A := by
    rw [clade_of_prune A t B hp,clade_onLabels m t valid]
    exact Finset.inter_eq_left.mpr sub
  let extra := Finset.range m\A
  let loc := fun x => truePlace A x t
  have inEdges : ∀ x∈extra, loc x∈edgeNames B := fun x _ => truePlace_mem_edges A x t B hp
  have apart : Disjoint extra (clade B) := by rw [hB]; exact Finset.sdiff_disjoint
  have hgroup (e : Finset Nat) : extra.filter (fun x => loc x=e)=attachmentGroup A t e := by
    simp only [extra,loc,attachmentGroup,clade_onLabels m t valid]
  let C := projectedFixed B extra loc (completeRequests m data)
  let objective := projectedRequests B extra loc (completeRequests m data)
  have decomp := projected_correct B extra loc hBnd apart inEdges (completeRequests m data)
  obtain ⟨V,hV,hInstallV⟩ := backbone_decorations A t B htnd hp
  have hV' : ∀ e∈edgeNames B, (labels (V e)).Perm (none::(extra.filter (fun x => loc x=e)).toList.map some) := by
    intro e he
    rw [hgroup]
    exact hV e he
  intro N hN hRecursive
  let U := fun e => substitute (fun x => .tip (optionDecode x)) (N e)
  have hU : ∀ e∈edgeNames B, (labels (U e)).Perm (none::(extra.filter (fun x => loc x=e)).toList.map some) := by
    intro e he
    rw [hgroup]
    exact decoded_tree_labels (N e) _ (hN e he)
  have hValid := installed_onLabels m B A hB hBnd sub loc inEdges U hU
  refine ⟨hValid,?_⟩
  have hper : ∀ e∈edgeNames B, (tripleLoss (U e) (objective e):ℚ)≤ f*tripleLoss (V e) (objective e) := by
    intro e he
    let xs := none::(attachmentGroup A t e).toList.map some
    have hxs : xs.Nodup := by
      exact List.nodup_cons.mpr ⟨by simp,(attachmentGroup A t e).nodup_toList.map (Option.some_injective Nat)⟩
    have hdomain : xs.toFinset=localDomain extra loc e := by
      ext x
      simp [xs,localDomain,hgroup]
    have hcoefficient : ((xs.length-2:Nat):ℚ)≤ f := by
      have hsmall : xs.length-2≤(attachmentGroup A t e).card := by simp [xs]
      exact (by exact_mod_cast hsmall : ((xs.length-2:Nat):ℚ)≤(attachmentGroup A t e).card).trans (groups e he)
    exact local_solver_bound _ xs hxs hdomain (objective e) (N e) (hN e he) (hRecursive e he) (V e) (hV e he) f hf hcoefficient
  have hs := rational_fixed_sum (edgeNames B) (fun e => tripleLoss (U e) (objective e))
    (fun e => tripleLoss (V e) (objective e)) C f hf hper
  rw [← decomp U hU,← decomp V hV',hInstallV,
    completeRequests_loss m data (install U B) hValid,completeRequests_loss m data t valid] at hs
  exact hs

/-- The public existential interface is preserved, with the computed
projection as its explicit witness. -/
theorem rooted_backbone_solver (m : Nat) (A : Finset Nat) (B t : Tree Nat)
    (valid : onLabels m t) (sub : A⊆Finset.range m)
    (hp : prune (fun x => decide (x∈A)) t=some B) (data : Profile) (f : ℚ) (hf : 1≤ f)
    (groups : ∀ e∈edgeNames B, ((attachmentGroup A t e).card:ℚ)≤ f) :
    ∃ objective : Finset Nat → List (Request (Option Nat)),
      ∀ N : Finset Nat → Tree Nat,
      (∀ e∈edgeNames B, (labels (N e)).Perm
        ((none::(attachmentGroup A t e).toList.map some).map optionCode)) →
      (∀ e∈edgeNames B, MinCut.RecursiveMinCut
        ((sanitizedRequests (localDomain (Finset.range m\A) (fun x => truePlace A x t) e)
          (objective e)).map (mapRequest optionCode)) (N e)) →
      let U := fun e => substitute (fun x => .tip (optionDecode x)) (N e)
      onLabels m (install U B) ∧ (score 3 m data (install U B):ℚ)≤ f*score 3 m data t := by
  exact ⟨projectedRequests B (Finset.range m\A) (fun x => truePlace A x t)
    (completeRequests m data), rooted_projected_solver m A B t valid sub hp data f hf groups⟩

/-- The actual source branch computes every local request list and every
integral min-cut output from the supplied backbone and placement. -/
def rootedCandidate (m : Nat) (A : Finset Nat) (B : Tree Nat)
    (loc : Nat → Finset Nat) (data : Profile) : Tree Nat :=
  let extra := Finset.range m\A
  let objective := projectedRequests B extra loc (completeRequests m data)
  install (fun e => substitute (fun x => .tip (optionDecode x))
    (actualLocalTree (localDomain extra loc e) (objective e))) B

/-- The semantic true-placement branch uses the concrete integral min-cut
implementation; no solver specification or optimal-tree oracle is assumed. -/
theorem rooted_candidate_bound (m : Nat) (A : Finset Nat) (B t : Tree Nat)
    (valid : onLabels m t) (sub : A⊆Finset.range m)
    (hp : prune (fun x => decide (x∈A)) t=some B) (data : Profile) (f : ℚ) (hf : 1≤ f)
    (groups : ∀ e∈edgeNames B, ((attachmentGroup A t e).card:ℚ)≤ f) :
    onLabels m (rootedCandidate m A B (fun x => truePlace A x t) data) ∧
      (score 3 m data (rootedCandidate m A B (fun x => truePlace A x t) data):ℚ)≤
        f*score 3 m data t := by
  let objective := projectedRequests B (Finset.range m\A) (fun x => truePlace A x t)
    (completeRequests m data)
  have hbranch := rooted_projected_solver m A B t valid sub hp data f hf groups
  let S := fun e => localDomain (Finset.range m\A) (fun x => truePlace A x t) e
  let N := fun e => actualLocalTree (S e) (objective e)
  have hgroup (e : Finset Nat) :
      (Finset.range m\A).filter (fun x => truePlace A x t=e)=attachmentGroup A t e := by
    simp only [attachmentGroup,clade_onLabels m t valid]
  have hspec (e : Finset Nat) :
      (labels (N e)).Perm ((none::(attachmentGroup A t e).toList.map some).map optionCode) ∧
      MinCut.RecursiveMinCut ((sanitizedRequests (S e) (objective e)).map (mapRequest optionCode)) (N e) := by
    let xs := none::(attachmentGroup A t e).toList.map some
    have hxs : xs.Nodup := List.nodup_cons.mpr
      ⟨by simp,(attachmentGroup A t e).nodup_toList.map (Option.some_injective Nat)⟩
    have hdomain : xs.toFinset=S e := by ext x; simp [xs,S,localDomain,hgroup]
    have hnonempty : (S e).Nonempty := ⟨none,by simp [S,localDomain]⟩
    exact actualLocalTree_spec (S e) hnonempty xs hxs hdomain (objective e)
  exact hbranch N (fun e _ => (hspec e).1) (fun e _ => (hspec e).2)

/-- The previous existential branch interface is retained with the computed
objective as witness. -/
theorem rooted_actual_branch (m : Nat) (A : Finset Nat) (B t : Tree Nat)
    (valid : onLabels m t) (sub : A⊆Finset.range m)
    (hp : prune (fun x => decide (x∈A)) t=some B) (data : Profile) (f : ℚ) (hf : 1≤ f)
    (groups : ∀ e∈edgeNames B, ((attachmentGroup A t e).card:ℚ)≤ f) :
    ∃ objective : Finset Nat → List (Request (Option Nat)),
      let U := fun e => substitute (fun x => .tip (optionDecode x))
        (actualLocalTree (localDomain (Finset.range m\A) (fun x => truePlace A x t) e) (objective e))
      onLabels m (install U B) ∧ (score 3 m data (install U B):ℚ)≤ f*score 3 m data t := by
  exact ⟨projectedRequests B (Finset.range m\A) (fun x => truePlace A x t)
    (completeRequests m data),rooted_candidate_bound m A B t valid sub hp data f hf groups⟩

end QuartetApprox
