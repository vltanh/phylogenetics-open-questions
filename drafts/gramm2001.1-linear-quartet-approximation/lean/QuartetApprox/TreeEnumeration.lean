module
public import QuartetApprox.Corrections
@[expose] public section
namespace QuartetApprox

def treeTokens : Tree Nat → List (Option Nat)
  | .tip x => [some x]
  | .fork l r => none::(treeTokens l++treeTokens r)

def parseTokens : Nat → List (Option Nat) → Option (Tree Nat × List (Option Nat))
  | 0, _ => none
  | _+1, [] => none
  | _+1, some x::rest => some (.tip x,rest)
  | fuel+1, none::rest =>
    match parseTokens fuel rest with
    | none => none
    | some (l,rest') =>
      match parseTokens fuel rest' with
      | none => none
      | some (r,rest'') => some (.fork l r,rest'')

def parseWholeTree (fuel : Nat) (tokens : List (Option Nat)) : Option (Tree Nat) :=
  match parseTokens fuel tokens with
  | none => none
  | some (t,rest) => if rest=[] then some t else none

theorem treeTokens_length_add_one (t : Tree Nat) : (treeTokens t).length+1=2*(labels t).length := by
  induction t with
  | tip x => rfl
  | fork l r hl hr => simp only [treeTokens,labels,List.length_cons,List.length_append]; omega

theorem treeTokens_length (t : Tree Nat) : (treeTokens t).length=2*(labels t).length-1 := by
  have h := treeTokens_length_add_one t
  omega

theorem parseTokens_code (t : Tree Nat) (rest : List (Option Nat)) (fuel : Nat)
    (enough : (treeTokens t).length≤ fuel) : parseTokens fuel (treeTokens t++rest)=some (t,rest) := by
  induction t generalizing fuel rest with
  | tip x =>
    cases fuel with
    | zero => simp [treeTokens] at enough
    | succ fuel => rfl
  | fork l r hl hr =>
    cases fuel with
    | zero => simp [treeTokens] at enough
    | succ fuel =>
      have hlen : (treeTokens l).length+(treeTokens r).length+1≤ fuel+1 := by simpa [treeTokens] using enough
      have hlens : (treeTokens l).length≤ fuel ∧ (treeTokens r).length≤ fuel := by omega
      simp only [treeTokens,List.cons_append,List.append_assoc,parseTokens]
      simp only [hl (treeTokens r++rest) fuel hlens.1,hr rest fuel hlens.2]

theorem parseWholeTree_code (t : Tree Nat) (fuel : Nat) (enough : (treeTokens t).length≤ fuel) :
    parseWholeTree fuel (treeTokens t)=some t := by
  unfold parseWholeTree
  have h : parseTokens fuel (treeTokens t)=some (t,[]) := by simpa using parseTokens_code t [] fuel enough
  rw [h]
  rfl

theorem treeTokens_allowed (t : Tree Nat) (alphabet : List Nat)
    (cover : ∀ x∈labels t, x∈alphabet) : ∀ token∈treeTokens t, token∈none::alphabet.map some := by
  induction t with
  | tip x =>
    intro token htoken
    have ht : token=some x := by simpa [treeTokens] using htoken
    subst token
    simp [cover x (by simp [labels])]
  | fork l r hl hr =>
    intro token htoken
    rcases List.mem_cons.mp htoken with rfl | htoken
    · simp
    rcases List.mem_append.mp htoken with hleft | hright
    · exact hl (fun x hx => cover x (List.mem_append_left _ hx)) token hleft
    · exact hr (fun x hx => cover x (List.mem_append_right _ hx)) token hright

/-- A concrete finite enumeration of all b-leaf backbone trees on the given
alphabet; the parameter b is fixed by the requested approximation coefficient. -/
def backboneTrees (alphabet : List Nat) (b : Nat) : List (Tree Nat) :=
  (finiteWords (none::alphabet.map some) (2*b-1)).filterMap (parseWholeTree (2*b-1))

theorem mem_backboneTrees (alphabet : List Nat) (b : Nat) (t : Tree Nat)
    (length : (labels t).length=b) (cover : ∀ x∈labels t, x∈alphabet) : t∈backboneTrees alphabet b := by
  apply List.mem_filterMap.mpr
  have htlen : (treeTokens t).length=2*b-1 := by rw [treeTokens_length,length]
  refine ⟨treeTokens t,(mem_finiteWords _ _ _).mpr ⟨htlen,treeTokens_allowed t alphabet cover⟩,?_⟩
  exact parseWholeTree_code t _ htlen.le

theorem backboneTrees_length_bound (alphabet : List Nat) (b : Nat) :
    (backboneTrees alphabet b).length≤(alphabet.length+1)^(2*b-1) := by
  have h := List.length_filterMap_le (parseWholeTree (2*b-1)) (finiteWords (none::alphabet.map some) (2*b-1))
  simpa only [backboneTrees,finiteWords_length,List.length_cons,List.length_map] using h

/-- The real low-error comparator branch occurs in the explicit outer anchor,
backbone-tree and bounded-correction enumerations. -/
theorem enumerated_backbone_witness (m b R : Nat) (hb : 2≤ b) (hm : 2*b≤ m)
    (t : Tree Nat) (valid : onLabels m t) (data : Profile) (C : ℚ)
    (density : (score 3 m data t : ℚ)≤ C*(m:ℚ)^2) (rounding : 12*(b:ℚ)^2*C≤ R) :
    ∃ anchors∈choose b (List.range m), ∃ B∈backboneTrees anchors b,
      prune (fun x => decide (x∈anchors.toFinset)) t=some B ∧
      (∀ e∈edgeNames B, (attachmentGroup anchors.toFinset t e).card≤4*((m+b-1)/b)) ∧
      ∃ edits∈correctionEdits (Finset.range m\anchors.toFinset) (edgeNames B) R,
        ∀ x∈Finset.range m\anchors.toFinset,
          patchPlacement (predict data B) edits x=truePlace anchors.toFinset x t := by
  obtain ⟨A,hsub,hcard,B,hp,hgroups,edits,hedits,hexact⟩ :=
    source_correction_witness m b R hb hm t valid data C density rounding
  let anchors := A.toList.mergeSort (·≤·)
  have hperm : anchors.Perm A.toList := List.mergeSort_perm _ _
  have hset : anchors.toFinset=A := by
    ext x
    simpa only [List.mem_toFinset,Finset.mem_toList] using hperm.mem_iff (a := x)
  have hanchors : anchors∈choose b (List.range m) := by
    apply sorted_query_mem m b A.toList A.nodup_toList
    · simpa using hcard
    · intro x hx
      exact Finset.mem_range.mp (hsub (Finset.mem_toList.mp hx))
  have hB : clade B=A := by
    rw [clade_of_prune A t B hp,clade_onLabels m t valid]
    exact Finset.inter_eq_left.mpr hsub
  have hBnd := prune_nodup _ t B (nodup_onLabels m t valid) hp
  have hlen : (labels B).length=b := by
    rw [← List.toFinset_card_of_nodup hBnd]
    change (clade B).card=b
    rw [hB,hcard]
  have hmemB : B∈backboneTrees anchors b := by
    apply mem_backboneTrees anchors b B hlen
    intro x hx
    apply List.mem_toFinset.mp
    rw [hset]
    exact hB ▸ (show x∈clade B by simpa using hx)
  refine ⟨anchors,hanchors,B,hmemB,?_,?_,edits,?_,?_⟩
  · simpa only [hset] using hp
  · simpa only [hset] using hgroups
  · simpa only [hset] using hedits
  · simpa only [hset] using hexact

end QuartetApprox
