module

public import TripletPareto.Coverage
public import TripletPareto.Counterexample

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {X Y : Type} {r : Nat} {H : Family (Label r)}

theorem append_blocks (xs : List X) (f : X → List Y) (g : Y → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem as_list (i : Fin r) (H : Family (Label r)) :
    ((listed i).map (award H)).sum = actualScore i H := by
  rw [listed,List.map_append,List.map_append,List.sum_append,List.sum_append,append_blocks]
  simp only [actualScore,blockValue,copyBlock,List.map_map]
  rfl

theorem perm_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap a b xs => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem drop_unsupported (xs : List (Request r)) (H : Family (Label r)) :
    (xs.map (award H)).sum =
    ((xs.filter fun q => decide (occurrences q ≠ 0)).map (award H)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases e : occurrences a = 0
    · simp [e,award]
    simp [e]

theorem supported (q : Request r) (e : occurrences q ≠ 0) :
    ∃ K ∈ growProfile r, recorded K q := by
  apply Classical.byContradiction
  intro n
  have z (K) (m : K ∈ growProfile r) : ¬recorded K q := fun h => n ⟨_,m,h⟩
  apply e
  simp [occurrences,growProfile,profile,z _ (show grown r inputA ∈ growProfile r by
      simp [growProfile,profile]),
    z _ (show grown r inputB ∈ growProfile r by simp [growProfile,profile]),
    z _ (show grown r inputC ∈ growProfile r by simp [growProfile,profile])]

/-- `lem:coverage` The supported canonical requests occur exactly once in the scoring list. -/
theorem supported_list (i : Fin r) :
    ((allRequests r).filter fun q => decide (occurrences q ≠ 0)).Perm
      ((listed i).filter fun q => decide (occurrences q ≠ 0)) := by
  rw [List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (requests_nodup r))
    (List.Pairwise.filter _ (listed_nodup i))]
  intro q
  rw [List.mem_filter,List.mem_filter,requests_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨c,e⟩
    obtain ⟨_,m,s⟩ := supported _ e
    exact ⟨listed_complete i q c m s,e⟩
  exact fun h => ⟨listed_sound i _ h.1,h.2⟩

/-- `thm:fit` Summing over every ordered-pair-normalized triple gives the block score. -/
theorem fit_formula (H : Family (Label r)) (i : Fin r) : tripletFit H = actualScore i H := by
  rw [tripletFit,← as_list,drop_unsupported,drop_unsupported (listed i)]
  exact perm_sum ((supported_list i).map _)

theorem best_iff (i : Fin r) : FitBest H ↔ Maximizes i H := by
  simp only [FitBest,Maximizes,fun K => fit_formula K i]

theorem star_eq (i : Fin r) : tripletStar r = strictConsensus i := by
  funext C
  simp only [tripletStar,strictConsensus,best_iff i]

/-- `thm:pareto` A binary profile on every number of labels from seven upwards forces an unsupported, incompatible resolution even under strict consensus. -/
theorem triplet_fit_counterexample (r : Nat) (h : 2 ≤ r) :
    (growProfile r).Nodup ∧
    (∀ K ∈ growProfile r, Binary K ∧ keeps K ∧ ¬opposes K) ∧
    Binary (grown r witness) ∧ FitBest (grown r witness) ∧
    tripletFit (grown r witness) = optimumValue r ∧
    (∀ K : Family (Label r), FitBest K →
      SameShape K (grown r witness) ∧ opposes K ∧ ¬keeps K) ∧
    opposes (tripletStar r) ∧ ¬keeps (tripletStar r) ∧
    SameShape (tripletStar r) (grown r witness) := by
  let i : Fin r := ⟨0,by omega⟩
  simp only [best_iff i,star_eq i,fun K => fit_formula K i]
  exact family_counterexample h i

/-- `thm:sharp` The sharp fit deficit for omitting the rival is linear in the number of extra labels. -/
theorem sharp_deficit (r : Nat) (h : 1 ≤ r) :
    keeps (grown r inputA) ∧ ¬opposes (grown r inputA) ∧
    tripletFit (grown r inputA) + (r-1) = optimumValue r ∧
    (∀ K : Family (Label r), Laminar K → ¬opposes K →
      tripletFit K ≤ tripletFit (grown r inputA)) := by
  let i : Fin r := ⟨0,by omega⟩
  refine ⟨(exact_loss i).2.1,(first_attains i).2,?_,?_⟩
  · rw [fit_formula _ i,(first_attains i).1,(exact_loss i).1]
  intro K l n
  rw [fit_formula _ i,fit_formula _ i,(first_attains i).1]
  exact exclusion_bound l n i

end
end TripletPareto
