module
public import BackboneSearch.Complete
public section
namespace BackboneSearch

/-- The missing construction is simultaneous attachment on original edges;
the minimum is taken over actual insertion-generated binary labeled trees. -/
theorem exact_projection (c : Costs) (B : BTree) (xs : List Nat) (valid : proper B xs) :
    (∀ T∈grow B xs, bound c B xs ≤ retained B T c) ∧
    ∃ T∈grow B xs, retained B T c=bound c B xs := by
  exact projection_exact c B xs valid

theorem partial_lower (c : Costs) (B T : BTree) : retained B T c ≤ internal c T := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (by intros; omega)

theorem safe_pruning (c : Costs) (B : BTree) (xs : List Nat) (valid : proper B xs)
    (T : BTree) (child : T∈grow B xs) (k : Nat) («over» : k<bound c B xs) :
    k < internal c T :=
  lt_of_lt_of_le «over» (((exact_projection c B xs valid).1 T child).trans (partial_lower c B T))

theorem monotone_bound (c : Costs) (B : BTree) (x : Nat) (xs : List Nat)
    (valid : proper B (x::xs)) (p : List Bool) (edge : p∈sites B) :
    bound c B (x::xs) ≤ bound c (insertAt B p x) xs := by
  exact projection_monotone c B x xs valid p edge

/-- The insertion representation gives precisely one position at the original
edge and two additional positions per new label assigned there. -/
theorem weight_one {E} [DecidableEq E] (e : E) (n : Nat) (seen : E → Nat) :
    weight seen (List.replicate n e)*oddProduct (seen e) = oddProduct (seen e+n) := by
  induction n generalizing seen with
  | zero => simp [weight]
  | succ n ih =>
    rw [List.replicate_succ,weight,Nat.mul_assoc]
    have h := ih (Function.update seen e (seen e+1))
    simp only [Function.update_self] at h
    have step : oddProduct (seen e+1)=(2*seen e+1)*oddProduct (seen e) := rfl
    rw [show seen e+(n+1)=seen e+1+n by omega,←h,step]
    ring

/-- Histories insert in a fixed order. The unrestricted child count is 2b−3. -/
theorem edge_count (B : BTree) : (sites B).length+1=2*(labs B).length := by
  induction B with
  | tip x => simp [sites,labs]
  | fork a b ha hb => simp [sites,labs]; omega

theorem weight_product {E} [Fintype E] [DecidableEq E] (choices : List E) (seen : E → Nat) :
    weight seen choices * ∏ e,oddProduct (seen e) =
      ∏ e,oddProduct (seen e+choices.count e) := by
  classical
  induction choices generalizing seen with
  | nil => simp [weight]
  | cons e rest ih =>
    let bumped := Function.update seen e (seen e+1)
    have step : (∏ u,oddProduct (bumped u))=(2*seen e+1)*(∏ u,oddProduct (seen u)) := by
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ e)]
      conv_rhs => rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ e)]
      have others : ∀ u∈Finset.univ.erase e, oddProduct (bumped u)=oddProduct (seen u) := by
        intro u hu
        simp [bumped,Function.update_of_ne (Finset.mem_erase.mp hu).1]
      rw [Finset.prod_congr rfl others]
      simp [bumped,oddProduct]
      ring
    calc
      _ = weight bumped rest * (∏ u,oddProduct (bumped u)) := by rw [step]; simp [weight,bumped]; ring
      _ = _ := by
        rw [ih]
        apply Finset.prod_congr rfl
        intro u _
        by_cases h : u=e
        · subst u; simp [bumped, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        · simp [bumped,Function.update_of_ne h,List.count_cons,Ne.symm h,h]

theorem exact_count (c : Costs) (B : BTree) (xs : List Nat) (valid : proper B xs) :
    ((grow B xs).filter (fun T => retained B T c = bound c B xs)).length =
      ((assignments c B xs).map (weight (fun _ => 0))).sum := by
  exact projection_exact_count c B xs valid

theorem private_patterns : fiveWords.Perm signatures ∧ signatures.length=15 ∧ radius [0,1,2,0]=2 ∧
    ((words 4).filter (fun v => radius v=0)).length=15 ∧
    ((words 4).filter (fun v => radius v=1)).length=60 ∧
    ((words 4).filter (fun v => radius v=2)).length=6  := by
  have h0124 : ([0,1,2,4] : List Nat).toFinset.sort (· ≤ ·) = [0,1,2,4] :=
    List.SortedLT.sort_toFinset (by decide)
  have h0134 : ([0,1,3,4] : List Nat).toFinset.sort (· ≤ ·) = [0,1,3,4] :=
    List.SortedLT.sort_toFinset (by decide)
  have h0234 : ([0,2,3,4] : List Nat).toFinset.sort (· ≤ ·) = [0,2,3,4] :=
    List.SortedLT.sort_toFinset (by decide)
  have h1234 : ([1,2,3,4] : List Nat).toFinset.sort (· ≤ ·) = [1,2,3,4] :=
    List.SortedLT.sort_toFinset (by decide)
  simp only [fiveWords, initial, grow, sites, insertAt, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    code, h0124, h0134, h0234, h1234]
  decide +kernel

/-- Actual complete unit-cost instances, with the exact comparison to the two
tests on the same insertion search. -/
theorem separated (t : Nat) (pos : 0<t) :
    let xs := (List.range t).map (·+4)
    ∃ (prefer : Finset Nat → Fin 3),
      let c : Costs := fun q s => if s=prefer q then 0 else 1
      (∀ B∈initial, ∀ T∈grow B xs, 2*t ≤ internal c T) ∧
      (∃ B∈initial, ∃ T∈grow B xs, internal c T=2*t) ∧
      (initial.map (fun B => visit true c (2*t-1) B xs)).sum=3 ∧
      ∀ r, 4≤r → r≤t+4 → r.choose 4≤2*t-1 →
        prefixCount r≤(initial.map (fun B => visit false c (2*t-1) B xs)).sum := by
  exact complete_separation t pos

end BackboneSearch
