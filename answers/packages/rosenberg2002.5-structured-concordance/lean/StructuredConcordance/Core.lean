module

public import StructuredConcordance.Defs

@[expose] public section

open scoped BigOperators

namespace StructuredConcordance

/-- Equal migration intensity for every labeled representative of a count state. -/
theorem migration_rate {I D C : Type*} [Fintype I] [DecidableEq D] [DecidableEq C]
    (position : I → D) (typeOf : I → C) (d : D) (c : C) (m : ℝ) :
    (∑ _i ∈ occupants position typeOf d c, m) = count position typeOf d c * m := by
  simp [count, nsmul_eq_mul]

/-- One coalescence clock for each unordered pair of lineages of one type. -/
theorem within_type_rate {I D C : Type*} [Fintype I] [LinearOrder I]
    [DecidableEq D] [DecidableEq C]
    (position : I → D) (typeOf : I → C) (d : D) (c : C) (rate : ℝ) :
    (∑ _ij ∈ pairsWithin (occupants position typeOf d c), rate) =
      ((count position typeOf d c).choose 2 : ℝ) * rate := by
  simp [pairsWithin, count, Finset.card_product_filter_lt, nsmul_eq_mul]

/-- One coalescence clock for each pair of lineages drawn from distinct types. -/
theorem between_type_rate {I D C : Type*} [Fintype I] [DecidableEq D] [DecidableEq C]
    (position : I → D) (typeOf : I → C) (d : D) (c f : C) (_hDistinct : c ≠ f) (rate : ℝ) :
    (∑ _ij ∈ (occupants position typeOf d c).product (occupants position typeOf d f), rate) =
      ((count position typeOf d c * count position typeOf d f : ℕ) : ℝ) * rate := by
  simp [count, Finset.card_product, nsmul_eq_mul]

/-- The independent demographic boundary kernel depends only on the type-by-deme counts. -/
theorem boundary_invariant {I D E C : Type*} [Fintype I] [Fintype D] [Fintype E] [Fintype C]
    [DecidableEq D] [DecidableEq E] [DecidableEq C]
    (position position' : I → D) (typeOf typeOf' : I → C)
    (kernel : D → E → ℝ) (target : E → C → ℕ)
    (hCounts : ∀ d c, count position typeOf d c = count position' typeOf' d c) :
    countBoundary position typeOf kernel target = countBoundary position' typeOf' kernel target := by
  classical
  let f := fun i => (position i, typeOf i)
  let g := fun i => (position' i, typeOf' i)
  let fiber (pos : I → D) (typ : I → C) (pair : D × C) :
      {i // (pos i, typ i) = pair} ≃ ↥(occupants pos typ pair.1 pair.2) :=
    Equiv.subtypeEquivProp (funext fun i => propext (by
      simp [occupants, Prod.ext_iff]))
  let fiberMap (b : D × C) : {i // f i = b} ≃ {i // g i = b} :=
    (fiber position typeOf b).trans ((Finset.equivOfCardEq (hCounts b.1 b.2)).trans
      (fiber position' typeOf' b).symm)
  let rename := Equiv.ofFiberEquiv fiberMap
  have hPos (i : I) : position' (rename i) = position i :=
    congrArg Prod.fst (Equiv.ofFiberEquiv_map fiberMap i)
  have hType (i : I) : typeOf' (rename i) = typeOf i :=
    congrArg Prod.snd (Equiv.ofFiberEquiv_map fiberMap i)
  unfold countBoundary
  apply Fintype.sum_equiv (Equiv.arrowCongr rename (Equiv.refl E))
  intro ending
  let ending' := (Equiv.arrowCongr rename (Equiv.refl E)) ending
  change (if (fun e c => count ending typeOf e c) = target then
      ∏ i, kernel (position i) (ending i) else 0) =
    if (fun e c => count ending' typeOf' e c) = target then
      ∏ i, kernel (position' i) (ending' i) else 0
  have hEnding (i : I) : ending' (rename i) = ending i := by
    simp [ending', Equiv.arrowCongr]
  have hEndCounts (e : E) (c : C) : count ending typeOf e c = count ending' typeOf' e c := by
    unfold count
    apply Finset.card_bij (fun i _ => rename i)
    · intro i hi
      simpa [occupants, hEnding, hType] using hi
    · intro a _ b _ h
      exact rename.injective h
    · intro j hj
      have hm : rename.symm j ∈ occupants ending typeOf e c := by
        simpa [occupants, ← hEnding (rename.symm j), ← hType (rename.symm j)] using hj
      exact ⟨rename.symm j, hm, rename.apply_symm_apply j⟩
  rw [show (fun e c => count ending typeOf e c) =
      (fun e c => count ending' typeOf' e c) from funext fun e => funext (hEndCounts e)]
  congr 1
  apply Fintype.prod_equiv rename
  intro i
  rw [hPos, hEnding]

/-- Summing the labeled forward operator over count blocks commutes with the reduced generator. -/
theorem forward_lumping {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
    (project : S → T) (q : S → S → ℝ) (r : T → T → ℝ) (p : S → ℝ)
    (hRates : ∀ s t,
      (∑ u ∈ Finset.univ.filter (fun u => project u = t), q s u) = r (project s) t) :
    pushCount project (forward p q) = forward (pushCount project p) r := by
  ext t
  unfold pushCount forward
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hRates, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset S))
    (t := (Finset.univ : Finset T)) (g := project) (fun _ _ => Finset.mem_univ _)
    (fun s => p s * r (project s) t)]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_filter.mp hs).2]

/-- A cross-species clade with only some of that species obstructs its monophyly. -/
theorem monophyly_obstruction {I : Type*} (species formed : Set I)
    (a b c : I)
    (haS : a ∈ species) (haF : a ∈ formed) (hbS : b ∈ species) (hbF : b ∉ formed)
    (hcF : c ∈ formed) (hcS : c ∉ species) :
    ¬ (species ⊆ formed ∨ formed ⊆ species ∨ Disjoint species formed) := by
  rintro (h | h | h)
  · exact hbF (h hbS)
  · exact hcS (h hcF)
  · exact Set.disjoint_left.mp h haS haF

/-- All weak compositions of size at most the sample count are counted by stars and bars. -/
theorem occupancy_count (D N : ℕ) :
    ((Finset.univ : Finset (Fin D → Fin (N + 1))).filter
        (fun a => (∑ i, (a i).val) ≤ N)).card = (N + D).choose D := by
  classical
  let Bounded := {a : Fin D → Fin (N + 1) // (∑ i, (a i).val) ≤ N}
  let fill (a : Bounded) : Fin (D + 1) → ℕ :=
    Fin.lastCases (N - ∑ i, (a.val i).val) (fun i => (a.val i).val)
  have fill_cast (a : Bounded) (i : Fin D) : fill a i.castSucc = (a.val i).val :=
    Fin.lastCases_castSucc i
  have fill_last (a : Bounded) : fill a (Fin.last D) = N - ∑ i, (a.val i).val :=
    Fin.lastCases_last
  let bag (a : Bounded) : Multiset (Fin (D + 1)) :=
    ∑ j : Fin (D + 1), Multiset.replicate (fill a j) j
  have bag_count (a : Bounded) (j : Fin (D + 1)) : (bag a).count j = fill a j := by
    simp [bag, Multiset.count_sum', Multiset.count_replicate]
  have card_bag (a : Bounded) : (bag a).card = N := by
    simp only [bag, Multiset.card_sum, Multiset.card_replicate]
    rw [Fin.sum_univ_castSucc, fill_last]
    simp only [fill_cast]
    exact Nat.add_sub_of_le a.prop
  let readCount (b : Sym (Fin (D + 1)) N) (i : Fin D) : Fin (N + 1) :=
    ⟨Multiset.count i.castSucc (↑b), Nat.lt_succ_of_le
      (by simpa only [Sym.card_coe] using Multiset.count_le_card i.castSucc (↑b))⟩
  have total_count (b : Sym (Fin (D + 1)) N) :
      (∑ i : Fin D, (readCount b i).val) + Multiset.count (Fin.last D) (↑b) = N := by
    change (∑ i : Fin D, Multiset.count i.castSucc (↑b)) + Multiset.count (Fin.last D) (↑b) = N
    rw [← Fin.sum_univ_castSucc (n := D) (fun i => Multiset.count i (↑b))]
    rw [Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _), Sym.card_coe]
  let e : Bounded ≃ Sym (Fin (D + 1)) N := {
    toFun := fun a => ⟨bag a, card_bag a⟩
    invFun := fun b => ⟨readCount b, by have h := total_count b; omega⟩
    left_inv := fun a => by
      apply Subtype.ext
      funext i
      apply Fin.ext
      exact (bag_count a i.castSucc).trans (fill_cast a i)
    right_inv := fun b => by
      apply Sym.ext
      apply Multiset.ext.mpr
      intro i
      let a : Bounded := ⟨readCount b, by have h := total_count b; omega⟩
      change (bag a).count i = Multiset.count i (↑b)
      rw [bag_count]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [fill_last]
        have h := total_count b
        change N - ∑ j, (readCount b j).val = Multiset.count (Fin.last D) (↑b)
        omega
      · exact fill_cast a _
  }
  have hCard : Fintype.card Bounded =
      ((Finset.univ : Finset (Fin D → Fin (N + 1))).filter
        (fun a => (∑ i, (a i).val) ≤ N)).card :=
    Fintype.card_of_subtype _ (fun a => by simp)
  rw [← hCard, Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_fin]
  have hTop : D + 1 + N - 1 = N + D := by omega
  rw [hTop, Nat.choose_symm_add (a := N) (b := D)]

end StructuredConcordance
