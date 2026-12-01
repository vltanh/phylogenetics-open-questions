module
public import PendantKernel.SharpFamily
public import PendantKernel.Deletion
public section
namespace PendantKernel

theorem kernel_correct (h : Nat) (oracle : Instance → Bool) (Y N I : Instance)
    (yl : yes Y) (nl : ¬yes N) (ys : Y.taxa.card≤5) (ns : N.taxa.card≤5)
    (correct : (I.budget+h-1)/h<I.taxa.card → (oracle I=true ↔ yes I)) :
    (yes (kernel h oracle Y N I) ↔ yes I) ∧
      (kernel h oracle Y N I).taxa.card ≤ max 5 ((I.budget+h-1)/h) := by
  unfold kernel
  split
  · next small => exact ⟨Iff.rfl,small.trans (le_max_right _ _)⟩
  · next large =>
    have H := correct (by omega)
    cases e : oracle I <;> simp [e,H,yl,nl,ys.trans (le_max_left _ _),ns.trans (le_max_left _ _)] at *
    all_goals assumption

theorem recognition (V M : Finset Nat) (Q : Table) (R : Tree) (wf : wellFormed V Q)
    (good : Certified V M Q R) :
    ∃ o∈V\M, ∃ a∈M, ∃ b∈M, a≠b ∧ candidate V Q o a b=M := by
  exact certified_candidate V M Q R good

theorem graft_score (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (roots : Nat → Tree) (U : Tree) (wf : wellFormed V Q) (good : partition V Q groups)
    (inputTree : valid (groups.image rep) U)
    (inner : ∀ g∈groups,valid g (roots (rep g)) ∧
      (g.card=1 ∨ Certified V g Q (roots (rep g)))) :
    valid V (graft roots U) ∧ score V Q (graft roots U)=score (groups.image rep) Q U (mass groups) := by
  exact concrete_graft_score V Q groups roots U wf good inputTree inner

theorem quotient_value (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (nonempty : V.Nonempty) (wf : wellFormed V Q) (good : partition V Q groups) :
    optimum V Q=optimum (groups.image rep) Q (mass groups) := by
  exact quotient_exact V Q groups nonempty wf good

theorem min_mul_cap (K a b : Nat) :
    min K (min K a*min K b)=min K (a*b) := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  rcases eq_or_ne b 0 with rfl|hb
  · simp
  rcases eq_or_ne K 0 with rfl|hK
  · simp
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  by_cases A : K≤a <;> by_cases B : K≤b
  · have one : 1≤K := by omega
    have ha' : K≤a*b := by nlinarith
    simp [min_eq_left A,min_eq_left B,min_eq_left ha',min_eq_left (show K≤K*K by nlinarith)]
  · have hb' : b≤K := by omega
    have ha' : K≤a*b := by nlinarith
    simp [min_eq_left A,min_eq_right hb',min_eq_left ha',min_eq_left (show K≤K*b by nlinarith)]
  · have ha' : a≤K := by omega
    have hb' : K≤a*b := by nlinarith
    simp [min_eq_right ha',min_eq_left B,min_eq_left hb',min_eq_left (show K≤a*K by nlinarith)]
  · simp [min_eq_right (show a≤K by omega),min_eq_right (show b≤K by omega)]

theorem cap_product (K : Nat) (s : List Nat) :
    min K ((s.map (min K)).prod)=min K s.prod := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.map_cons,List.prod_cons]
    calc
      _ = min K (min K a * min K (s.map (min K)).prod) := by
        simpa [min_assoc] using (min_mul_cap K (min K a) (s.map (min K)).prod).symm
      _ = _ := by rw [ih,min_mul_cap]

theorem cap_sum (K : Nat) (a b : List Nat) (same : a.map (min K)=b.map (min K)) :
    min K a.sum=min K b.sum := by
  induction a generalizing b with
  | nil =>
    have hb : b = [] := by simpa using same.symm
    subst b
    rfl
  | cons x a ih =>
    cases b with
    | nil => simp at same
    | cons y b =>
      simp only [List.map_cons,List.cons.injEq] at same
      have tail := ih b same.2
      simp only [List.sum_cons]
      omega

theorem deletion (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (k : Nat) (keep : Finset Nat → Finset Nat) (nonempty : V.Nonempty)
    (wf : wellFormed V Q) (good : partition V Q groups)
    (sizes : ∀ g∈groups,keep g⊆g ∧ (keep g).card=min g.card (k+1)) :
    min (k+1) (optimum V Q)=min (k+1) (optimum (groups.biUnion keep) Q) := by
  exact deletion_capped V Q groups (k+1) (by omega) keep nonempty wf good sizes

theorem sharp_words : (partnerLists.map (fun rows => (rows.map
    (distance [0,0,2,1])).mergeSort (·≤·))) =
    [[1,3,3,3,4],[2,2,3,3,4],[2,2,2,3,3]] := by
  simp only [partnerLists, List.map_cons, List.map_nil, List.mergeSort_eq_insertionSort]
  norm_num [distance, List.insertionSort_cons, List.insertionSort_nil,
    List.orderedInsert_cons, List.orderedInsert_nil]

theorem sharp_threshold (k : Nat) (pos : 0 < k) :
    ∃ (V M : Finset Nat) (Q : Table) (R : Tree), wellFormed V Q ∧ Certified V M Q R ∧
      M.card=k+1 ∧ optimum V Q=k+1 ∧
      ∀ x∈M,optimum (V.erase x) Q=k := by
  exact sharp_family k pos

end PendantKernel
