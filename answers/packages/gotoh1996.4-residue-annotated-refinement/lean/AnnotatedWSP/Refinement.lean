module

public import AnnotatedWSP.Defs

@[expose] public section

namespace AnnotatedWSP

private theorem projection_withoutRow {n : ℕ} {α : Type}
    (a : Alignment n α) (i j q : Fin n) (hi : i ≠ q) (hj : j ≠ q) :
    projectedPair (withoutRow a q) i j = projectedPair a i j := by
  classical
  unfold projectedPair withoutRow
  rw [List.filterMap_filter, List.filterMap_map]
  apply List.filterMap_congr rfl
  intro col _
  cases hleft : col i with
  | none =>
    cases hright : col j with
    | none => simp [hi,hj,hleft,hright]
    | some residue =>
      have hkeep : (Finset.univ.filter (fun k : Fin n =>
          ((if k = q then none else col k) : Option α).isSome = true)).Nonempty :=
        ⟨j, by simp [hj,hright]⟩
      simp [hi,hj,hleft,hright,hkeep]
  | some residue =>
    have hkeep : (Finset.univ.filter (fun k : Fin n =>
        ((if k = q then none else col k) : Option α).isSome = true)).Nonempty :=
      ⟨i, by simp [hi,hleft]⟩
    simp [hi,hj,hleft,hkeep]

theorem wsp_difference_eq_cross {n : ℕ} {α : Type} (score : PairScorer n α)
    (before after : Alignment n α) (q : Fin n) (hRetained : sameRetainedRows before after q) :
    wsp score after - wsp score before = crossWsp score after q - crossWsp score before q := by
  unfold wsp crossWsp
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · by_cases hq : i = q ∨ j = q
    · simp [hij,hq]
    · have hi : i ≠ q := fun h => hq (Or.inl h)
      have hj : j ≠ q := fun h => hq (Or.inr h)
      have he : projectedPair before i j = projectedPair after i j := by
        rw [← projection_withoutRow before i j q hi hj, ← projection_withoutRow after i j q hi hj]
        rw [show withoutRow before q = withoutRow after q from hRetained]
      simp [hij,hq,he]
  · simp [hij]

private theorem width_le_mass {n : ℕ} {α : Type} (a : Alignment n α)
    (hc : ∀ col ∈ a, ∃ i, (col i).isSome = true) :
    a.length ≤ ∑ i, (a.filterMap fun col => col i).length := by
  classical
  induction a with
  | nil => simp
  | cons col a ih =>
    obtain ⟨i,hi⟩ := hc col (by simp)
    have ha := ih (fun c h => hc c (by simp [h]))
    have hsum : (∑ j : Fin n, ((col::a).filterMap fun c => c j).length) =
        (∑ j : Fin n, if (col j).isSome then 1 else 0) +
          (∑ j : Fin n, (a.filterMap fun c => c j).length) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases h : col j <;> simp [h,Nat.add_comm]
    rw [hsum,List.length_cons]
    have hone : 1 ≤ ∑ j : Fin n, if (col j).isSome then 1 else 0 := by
      simpa only [hi,ite_true] using
        (Finset.single_le_sum (f := fun j : Fin n => if (col j).isSome then (1 : ℕ) else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    omega

theorem fixed_alignments_finite {n : ℕ} {α : Type} (words : Fin n → List α) :
    {a : Alignment n α | preservesRows words a}.Finite := by
  classical
  let symbols (i : Fin n) : Set (Option α) := {none} ∪ some '' {x | x ∈ words i}
  let cols := {col : Fin n → Option α | ∀ i, col i ∈ symbols i}
  let bound := ∑ i : Fin n, (words i).length
  have hsym (i : Fin n) : (symbols i).Finite :=
    (Set.finite_singleton _).union ((words i).finite_toSet.image _)
  have hcols : cols.Finite := Set.Finite.pi' hsym
  let _ : Finite cols := hcols.to_subtype
  have hfin := (List.finite_length_le cols bound).image (List.map Subtype.val)
  refine hfin.subset ?_
  intro a ha
  have ha' : preservesRows words a := ha
  have hbound : a.length ≤ bound := by
    have h := width_le_mass a ha'.2
    simpa only [ha'.1,bound] using h
  have hcol (c : Fin n → Option α) (hc : c ∈ a) : c ∈ cols := by
    intro i
    cases he : c i with
    | none => simp [symbols]
    | some x =>
      have hx : x ∈ a.filterMap (fun col => col i) :=
        List.mem_filterMap.mpr ⟨c,hc,he⟩
      rw [ha'.1] at hx
      exact Or.inr ⟨x,hx,rfl⟩
  let lifted := a.attach.map fun c => (⟨c.val, hcol c.val c.property⟩ : cols)
  refine ⟨lifted,?_,?_⟩
  · simpa [lifted] using hbound
  · simp [lifted, List.map_map, Function.comp_def]

theorem no_infinite_strict_refinement {n : ℕ} {α : Type} (words : Fin n → List α)
    (score : PairScorer n α) (steps : ℕ → Alignment n α)
    (hValid : ∀ t, preservesRows words (steps t)) :
    ¬ (∀ t, wsp score (steps t) < wsp score (steps (t + 1))) := by
  intro h
  have hmono : StrictMono (fun t => wsp score (steps t)) := strictMono_nat_of_lt_succ h
  have hi : Function.Injective steps := fun a b hab => hmono.injective (congrArg (wsp score) hab)
  have hf : (Set.range steps).Finite := (fixed_alignments_finite words).subset (by
    rintro _ ⟨t,rfl⟩
    exact hValid t)
  exact (Set.infinite_range_of_injective hi) hf

theorem stable_sweep_local_optimum {n : ℕ} {α : Type} (words : Fin n → List α)
    (score : PairScorer n α) (a : Alignment n α) (_hValid : preservesRows words a)
    (hSweep : ∀ q : Fin n, ∃ best : Alignment n α, preservesRows words best ∧
      sameRetainedRows a best q ∧ crossWsp score best q ≤ crossWsp score a q ∧
      ∀ alt, preservesRows words alt → sameRetainedRows a alt q →
        crossWsp score alt q ≤ crossWsp score best q) :
    ∀ q : Fin n, ∀ alt, preservesRows words alt → sameRetainedRows a alt q →
      wsp score alt ≤ wsp score a := by
  intro q alt ha hr
  obtain ⟨best,_,_,hbest,hopt⟩ := hSweep q
  have hc := (hopt alt ha hr).trans hbest
  have he := wsp_difference_eq_cross score a alt q hr
  linarith

end AnnotatedWSP
