module
public import TrinetBlocks.Obstruction
public import TrinetBlocks.Incidence
public section
noncomputable section
namespace TrinetBlocks

theorem decoded_graph_trace_of_ordinary_restriction
    (ordinaryRestriction : ∀ {X Y : Finset Nat} {n : Tree}, Ordinary X n → Y.Nonempty → Y ⊆ X →
      CleanRestriction (expand n) Y (expand (restrictOrd Y n)))
    {X Y : Finset Nat} {d : Tree} (hd : State X d) (hy : Y.Nonempty) (hsub : Y ⊆ X) :
    CleanRestriction (expand (decode d)) Y (expand (decode (trace Y d))) := by
  rw [decode_trace hd Y]
  exact ordinaryRestriction (decode_ordinary hd) hy hsub

theorem shared_binet : key (restrictOrd {0,1} (attachment 0 1 2)) =
    key (restrictOrd {0,1} (attachment 1 0 3)) := by
  decide +kernel

theorem edge_comparisons (b : Nat) (sizes : List (Nat × Nat))
    (h : ∀ e ∈ sizes, e.1 ≤ stateBound b ∧ e.2 ≤ stateBound b) :
    (sizes.map (fun e => e.1 * e.2)).sum ≤ comparisonsBound b sizes.length := by
  induction sizes with
  | nil => simp [comparisonsBound]
  | cons edge tail ih =>
    have he := h edge (by simp)
    have htail := ih (fun e he' => h e (by simp [he']))
    have hprod := Nat.mul_le_mul he.1 he.2
    simpa [comparisonsBound, Nat.succ_mul, pow_two, Nat.add_comm, Nat.add_left_comm]
      using Nat.add_le_add hprod htail

theorem incidence_bag_size (scopes : Nat → Finset Nat) (bag : Finset (Nat ⊕ Nat)) (r : Nat)
    (h : ∀ i, Sum.inr i ∈ bag → (scopes i).card ≤ r) :
    (toPrimal scopes bag).card ≤ max 1 r * bag.card := by
  classical
  unfold toPrimal
  calc
    _ ≤ ∑ v ∈ bag, (Sum.elim (fun x : Nat => {x}) scopes v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ bag, max 1 r := by
      apply Finset.sum_le_sum
      intro v hv
      cases v with
      | inl x => simp
      | inr i => exact (h i hv).trans (le_max_right 1 r)
    _ = _ := by simp [Nat.mul_comm]

theorem state_growth (b : Nat) : stateBound b ≤ (576 * (b+1))^b := by
  have fac : b.factorial ≤ (b+1)^b := by
    induction b with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, pow_succ]
      have hpow : (n+1)^n ≤ (n+2)^n := Nat.pow_le_pow_left (by omega) n
      simpa [Nat.mul_comm] using Nat.mul_le_mul (show n+1 ≤ n+2 by omega) (ih.trans hpow)
  unfold stateBound
  rw [pow_mul, mul_pow]
  exact Nat.mul_le_mul_left _ fac

private theorem score_full_iff (cs : List Constraint) (n : Tree)
    (hpos : ∀ c ∈ cs, 0 < c.weight) :
    score cs n = (cs.map Constraint.weight).sum ↔
      ∀ c ∈ cs, key (restrictOrd c.scope n) = key c.target := by
  induction cs with
  | nil => simp [score]
  | cons c cs ih =>
    obtain ⟨hcpos, htail⟩ := List.forall_mem_cons.mp hpos
    have hrest := ih htail
    change reward c n + score cs n = c.weight + (cs.map Constraint.weight).sum ↔ _
    rw [List.forall_mem_cons]
    by_cases hc : key (restrictOrd c.scope n) = key c.target
    · simpa [reward, hc] using hrest
    · have hub := score_le_total cs n
      simp only [reward, hc, if_false, Nat.zero_add, false_and, iff_false]
      omega

theorem feasible_iff_of_separator_extension (glue : SeparatorExtension) (t : Bags) (ht : Valid t)
    (hpos : ∀ c ∈ allConstraints t, 0 < c.weight) :
    (∃ n, Ordinary (allTaxa t) n ∧ ∀ c ∈ allConstraints t,
      key (restrictOrd c.scope n) = key c.target) ↔
    optimum t = ((allConstraints t).map Constraint.weight).sum := by
  obtain ⟨m, hm, hscore, hmax⟩ := weighted_witness_of_separator_extension glue t ht
  constructor
  · rintro ⟨n, hn, hall⟩
    have heq := (score_full_iff (allConstraints t) n hpos).2 hall
    have hlow := hmax n hn
    have hupp := score_le_total (allConstraints t) m
    omega
  · intro h
    exact ⟨m, hm, (score_full_iff (allConstraints t) m hpos).1 (hscore.trans h)⟩

end TrinetBlocks
