module
public import BackboneSearch.Results
public section

namespace BackboneSearchChallenge
open BackboneSearch

theorem exact_projection (c : Costs) (B : BTree) (xs : List Nat) (valid : proper B xs) :
    (∀ T∈grow B xs, bound c B xs ≤ retained B T c) ∧
    ∃ T∈grow B xs, retained B T c=bound c B xs := by
  exact BackboneSearch.exact_projection c B xs valid

theorem partial_lower (c : Costs) (B T : BTree) : retained B T c ≤ internal c T := by
  exact BackboneSearch.partial_lower c B T

theorem safe_pruning (c : Costs) (B : BTree) (xs : List Nat) (valid : proper B xs)
    (T : BTree) (child : T∈grow B xs) (k : Nat) («over» : k<bound c B xs) :
    k < internal c T := by
  exact BackboneSearch.safe_pruning c B xs valid T child k «over»

theorem monotone_bound (c : Costs) (B : BTree) (x : Nat) (xs : List Nat)
    (valid : proper B (x::xs)) (p : List Bool) (edge : p∈sites B) :
    bound c B (x::xs) ≤ bound c (insertAt B p x) xs := by
  exact BackboneSearch.monotone_bound c B x xs valid p edge

theorem weight_one {E} [DecidableEq E] (e : E) (n : Nat) (seen : E → Nat) :
    weight seen (List.replicate n e)*oddProduct (seen e) = oddProduct (seen e+n) := by
  exact BackboneSearch.weight_one e n seen

theorem edge_count (B : BTree) : (sites B).length+1=2*(labs B).length := by
  exact BackboneSearch.edge_count B

theorem weight_product {E} [Fintype E] [DecidableEq E] (choices : List E) (seen : E → Nat) :
    weight seen choices * ∏ e,oddProduct (seen e) =
      ∏ e,oddProduct (seen e+choices.count e) := by
  exact BackboneSearch.weight_product choices seen

theorem exact_count (c : Costs) (B : BTree) (xs : List Nat) (valid : proper B xs) :
    ((grow B xs).filter (fun T => retained B T c = bound c B xs)).length =
      ((assignments c B xs).map (weight (fun _ => 0))).sum := by
  exact BackboneSearch.exact_count c B xs valid

theorem private_patterns : fiveWords.Perm signatures ∧ signatures.length=15 ∧ radius [0,1,2,0]=2 ∧
    ((words 4).filter (fun v => radius v=0)).length=15 ∧
    ((words 4).filter (fun v => radius v=1)).length=60 ∧
    ((words 4).filter (fun v => radius v=2)).length=6 := by
  exact BackboneSearch.private_patterns

theorem separated (t : Nat) (pos : 0<t) :
    let xs := (List.range t).map (·+4)
    ∃ (prefer : Finset Nat → Fin 3),
      let c : Costs := fun q s => if s=prefer q then 0 else 1
      (∀ B∈initial, ∀ T∈grow B xs, 2*t ≤ internal c T) ∧
      (∃ B∈initial, ∃ T∈grow B xs, internal c T=2*t) ∧
      (initial.map (fun B => visit true c (2*t-1) B xs)).sum=3 ∧
      ∀ r, 4≤r → r≤t+4 → r.choose 4≤2*t-1 →
        prefixCount r≤(initial.map (fun B => visit false c (2*t-1) B xs)).sum := by
  exact BackboneSearch.separated t pos

end BackboneSearchChallenge
