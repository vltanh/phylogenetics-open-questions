module
public import QuartetApprox.RequestSanitizer
public import QuartetApprox.Decomposition
@[expose] public section
namespace QuartetApprox

def localDomain (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) : Finset (Option Nat) :=
  insert none ((extra.filter (fun x => loc x=e)).image some)

theorem local_tree_scope (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat)
    (T : Tree (Option Nat))
    (valid : (labels T).Perm (none::((extra.filter (fun x => loc x=e)).toList.map some))) :
    (labels T).Nodup ∧ (labels T).toFinset=localDomain extra loc e := by
  constructor
  · apply valid.nodup_iff.mpr
    apply List.nodup_cons.mpr
    exact ⟨by simp,(extra.filter (fun x => loc x=e)).nodup_toList.map (Option.some_injective Nat)⟩
  · ext x
    simpa [localDomain] using (valid.mem_iff (a := x))

/-- The exact weighted decomposition with every local nonconstant objective
proper and covered; invalid local requests have been absorbed into its constant. -/
theorem sanitized_weighted_decomposition (B : Tree Nat) (extra : Finset Nat)
    (loc : Nat → Finset Nat) (unique : (labels B).Nodup)
    (apart : Disjoint extra (clade B)) (valid : ∀ x∈extra, loc x∈edgeNames B)
    (requests : List (Request Nat)) :
    ∃ (C : Nat) (objective : Finset Nat → List (Request (Option Nat))),
      (∀ e, ∀ r∈objective e, [r.close₁,r.close₂,r.far].Nodup ∧
        ∀ x∈[r.close₁,r.close₂,r.far], x∈localDomain extra loc e) ∧
      ∀ U : Finset Nat → Tree (Option Nat),
      (∀ e∈edgeNames B, (labels (U e)).Perm
        (none::(extra.filter (fun x => loc x=e)).toList.map some)) →
      tripleLoss (install U B) requests=C+
        ((edgeNames B).map (fun e => tripleLoss (U e) (objective e))).sum := by
  obtain ⟨C,obj,hdecomp⟩ := actual_weighted_decomposition B extra loc unique apart valid requests
  let fixed := ((edgeNames B).map (fun e => invalidRequestCost (localDomain extra loc e) (obj e))).sum
  let objective := fun e => sanitizedRequests (localDomain extra loc e) (obj e)
  refine ⟨C+fixed,objective,(fun e => sanitizedRequests_proper _ _),?_⟩
  intro U hU
  rw [hdecomp U hU]
  have hlocal : ∀ e∈edgeNames B, tripleLoss (U e) (obj e)=
      invalidRequestCost (localDomain extra loc e) (obj e)+tripleLoss (U e) (objective e) := by
    intro e he
    have hs := local_tree_scope extra loc e (U e) (hU e he)
    exact sanitize_tripleLoss _ (U e) hs.1 hs.2 (obj e)
  have hsum : ((edgeNames B).map (fun e => tripleLoss (U e) (obj e))).sum=
      fixed+((edgeNames B).map (fun e => tripleLoss (U e) (objective e))).sum := by
    rw [List.map_congr_left hlocal]
    exact List.sum_map_add
  rw [hsum]
  omega

end QuartetApprox
