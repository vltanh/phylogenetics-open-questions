module
public import PendantKernel.Defs
public section
namespace PendantKernel

theorem kernel_correct (h : Nat) (oracle : Instance → Bool) (Y N I : Instance)
    (yl : yes Y) (nl : ¬yes N) (ys : Y.taxa.card≤5) (ns : N.taxa.card≤5)
    (correct : (I.budget+h-1)/h<I.taxa.card → (oracle I=true ↔ yes I)) :
    (yes (kernel h oracle Y N I) ↔ yes I) ∧
      (kernel h oracle Y N I).taxa.card≤max 5 ((I.budget+h-1)/h) := by
  unfold kernel
  split
  · next small => exact ⟨Iff.rfl,small.trans (le_max_right _ _)⟩
  · next large =>
    have H := correct (by omega)
    cases e : oracle I <;> simp [e,H,yl,nl,ys.trans (le_max_left _ _),ns.trans (le_max_left _ _)] at *

theorem recognition (V M : Finset Nat) (Q : Table) (R : Tree) (wf : wellFormed V Q)
    (good : Certified V M Q R) :
    ∃ o∈V\M, ∃ a∈M, ∃ b∈M, a≠b ∧ candidate V Q o a b=M := by
  -- Choose a,b on opposite root sides of R. Their clade occupies all of M.
  sorry

theorem graft_score (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (roots : Nat → Tree) (U : Tree) (wf : wellFormed V Q) (good : partition V Q groups)
    (inputTree : valid (groups.image rep) U)
    (inner : ∀ g∈groups,valid g (roots (rep g)) ∧
      (g.card=1 ∨ Certified V g Q (roots (rep g)))) :
    valid V (graft roots U) ∧ score V Q (graft roots U)=score (groups.image rep) Q U (mass groups) := by
  -- Partition each four-set by its distribution among the certified groups.
  sorry

theorem quotient_value (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (nonempty : V.Nonempty) (wf : wellFormed V Q) (good : partition V Q groups) :
    optimum V Q=optimum (groups.image rep) Q (mass groups) := by
  -- Restrict an arbitrary tree to independent uniform class representatives,
  -- relabel them by their class representatives and graft the certified roots.
  sorry

theorem min_mul_cap (K a b : Nat) :
    min K (min K a*min K b)=min K (a*b) := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  rcases eq_or_ne b 0 with rfl|hb
  · simp
  rcases eq_or_ne K 0 with rfl|hK
  · simp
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
  | nil => simpa using same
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
  -- Apply quotient_value twice, reindex retained class representatives, and
  -- use cap_product and cap_sum before minimizing.
  sorry

theorem sharp_words : (partnerLists.map (fun rows => (rows.map
    (distance [0,0,2,1])).mergeSort (·≤·))) =
    [[1,3,3,3,4],[2,2,3,3,4],[2,2,2,3,3]] := by decide

theorem sharp_threshold (k : Nat) (pos : 0 < k) :
    ∃ (V M : Finset Nat) (Q : Table) (R : Tree), wellFormed V Q ∧ Certified V M Q R ∧
      M.card=k+1 ∧ optimum V Q=k+1 ∧
      ∀ x∈M,optimum (V.erase x) Q=k := by
  -- Replicate the sharp_words target on every member of a rooted pendant group.
  sorry

end PendantKernel
