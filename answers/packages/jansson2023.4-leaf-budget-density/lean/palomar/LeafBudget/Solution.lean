module

public import LeafBudget

@[expose] public section
namespace LeafBudgetChallenge

open LeafBudget Finset

theorem restriction_tree {U S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hH : TreeOn U H) (hS : S.Nonempty) (hSU : S ⊆ U) :
    TreeOn S (restrict H S) := by
  exact LeafBudget.restriction_tree hH hS hSU

theorem restriction_display {U S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hSU : S ⊆ U) (t : Triplet) :
    Displays S (restrict H S) t ↔ support t ⊆ S ∧ Displays U H t := by
  exact LeafBudget.restriction_display hSU t

theorem caterpillar_tree {S : Finset ℕ} (hS : S.Nonempty) :
    TreeOn S (caterpillar S) := by
  exact LeafBudget.caterpillar_tree hS

theorem score_le_mass {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (S : Finset ℕ) (H : Finset (Finset ℕ)) :
    score I t w S H ≤ mass I t w S := by
  exact LeafBudget.score_le_mass I t w hw S H

theorem compatible_restriction_score {ι : Type*} (I : Finset ι)
    (t : ι → Triplet) (w : ι → ℚ) {U S : Finset ℕ}
    {H : Finset (Finset ℕ)} (hcompat : Compatible I t U H) (hSU : S ⊆ U) :
    score I t w S (restrict H S) = mass I t w S := by
  exact LeafBudget.compatible_restriction_score I t w hcompat hSU

theorem compatible_budget_threshold {ι : Type*} (I : Finset ι)
    (t : ι → Triplet) (w : ι → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i)
    {U : Finset ℕ} {H : Finset (Finset ℕ)} (hcompat : Compatible I t U H)
    (k : ℕ) (b : ℚ) :
    (∃ S K, BudgetFeasible U k S ∧ TreeOn S K ∧ b ≤ score I t w S K) ↔
    ∃ S, BudgetFeasible U k S ∧ b ≤ mass I t w S := by
  exact LeafBudget.compatible_budget_threshold I t w hw hcompat k b

theorem compatible_optimizer {ι : Type*} (I : Finset ι)
    (t : ι → Triplet) (w : ι → ℚ) (hw : ∀ i ∈ I, 0 ≤ w i)
    {U S : Finset ℕ} {H : Finset (Finset ℕ)}
    (hcompat : Compatible I t U H) (k : ℕ) (hS : BudgetFeasible U k S)
    (hmax : ∀ A, BudgetFeasible U k A → mass I t w A ≤ mass I t w S) :
    TreeOn S (restrict H S) ∧
    ∀ A K, BudgetFeasible U k A → TreeOn A K →
      score I t w A K ≤ score I t w S (restrict H S) := by
  exact LeafBudget.compatible_optimizer I t w hw hcompat k hS hmax

theorem weighted_transfer {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) {U S A : Finset ℕ} {H : Finset (Finset ℕ)}
    (hcompat : Compatible I t U H) (hSU : S ⊆ U)
    (r : ℚ) (happrox : r * mass I t w A ≤ mass I t w S) :
    r * mass I t w A ≤ score I t w S (restrict H S) := by
  exact LeafBudget.weighted_transfer I t w hcompat hSU r happrox

theorem hypergraph_realization {ι : Type*} (I : Finset ι)
    (a b c : ι → ℕ) (U : Finset ℕ) (hU : U.Nonempty)
    (hlabels : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U ∧ c i ∈ U)
    (horder : ∀ i ∈ I, a i < b i ∧ b i < c i) :
    Compatible I (fun i => ⟨b i, c i, a i⟩) U (caterpillar U) := by
  exact LeafBudget.hypergraph_realization I a b c U hU hlabels horder

theorem oriented_support (a b c : ℕ) :
    support (⟨b, c, a⟩ : Triplet) = ({a, b, c} : Finset ℕ) := by
  exact LeafBudget.oriented_support a b c

theorem orientation_mass {ι : Type*} (I : Finset ι) (a b c : ι → ℕ)
    (w : ι → ℚ) (S : Finset ℕ) :
    mass I (fun i => ⟨b i, c i, a i⟩) w S =
      hyperMass I (fun i => {a i, b i, c i}) w S := by
  exact LeafBudget.orientation_mass I a b c w S

theorem support_unique {t u : Triplet} (h : support t ≠ support u) : t ≠ u := by
  exact LeafBudget.support_unique h

theorem outgroup_tree {U : Finset ℕ} (hU : U.Nonempty) :
    TreeOn (lift U) (complete (lift U) {U.image Nat.succ}) := by
  exact LeafBudget.outgroup_tree hU

theorem outgroup_compatible (E : Finset (ℕ × ℕ)) (U : Finset ℕ)
    (hU : U.Nonempty) (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2) :
    Compatible E PairTriplet (lift U) (complete (lift U) {U.image Nat.succ}) := by
  exact LeafBudget.outgroup_compatible E U hU hE

theorem outgroup_mass (E : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℚ)
    (V : Finset ℕ) : mass E PairTriplet w (lift V) = edgeMass E w V := by
  exact LeafBudget.outgroup_mass E w V

theorem absent_outgroup_zero (E : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℚ)
    (S : Finset ℕ) (hzero : 0 ∉ S) : mass E PairTriplet w S = 0 := by
  exact LeafBudget.absent_outgroup_zero E w S hzero

theorem lift_unlift {S : Finset ℕ} (hzero : 0 ∈ S) : lift (unlift S) = S := by
  exact LeafBudget.lift_unlift hzero

theorem unlift_card {S : Finset ℕ} (hzero : 0 ∈ S) :
    (unlift S).card + 1 = S.card := by
  exact LeafBudget.unlift_card hzero

theorem outgroup_positive_threshold (E : Finset (ℕ × ℕ))
    (w : (ℕ × ℕ) → ℚ) (hw : ∀ p ∈ E, 0 ≤ w p)
    (U : Finset ℕ) (hU : U.Nonempty)
    (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2)
    (k : ℕ) (b : ℚ) (hb : 0 < b) :
    (∃ S H, BudgetFeasible (lift U) (k + 1) S ∧ TreeOn S H ∧
      b ≤ score E PairTriplet w S H) ↔
    ∃ V, V ⊆ U ∧ V.card = k ∧ b ≤ edgeMass E w V := by
  exact LeafBudget.outgroup_positive_threshold E w hw U hU hE k b hb

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem fork_tree (h : TreeOn A H) (k : TreeOn B K) (d : Disjoint A B) :
    TreeOn (A ∪ B) (fork A B H K) := by
  exact LeafBudget.fork_tree h k d

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem fork_display (h : TreeOn A H) (k : TreeOn B K) (d : Disjoint A B)
    (u : Triplet) :
    Displays (A ∪ B) (fork A B H K) u ↔
      Displays A H u ∨ Displays B K u ∨ Cross A B u := by
  exact LeafBudget.fork_display h k d u

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem fork_score (I : Finset ι) (t : ι → Triplet) (w : ι → ℚ)
    (h : TreeOn A H) (k : TreeOn B K) (d : Disjoint A B) :
    score I t w (A ∪ B) (fork A B H K) =
      score I t w A H + score I t w B K + cutWeight I t w A B := by
  exact LeafBudget.fork_score I t w h k d

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem refine_root (h : TreeOn S H) (hs : 2 ≤ S.card) :
    ∃ A B, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
      H ⊆ fork A B (restrict H A) (restrict H B) := by
  exact LeafBudget.refine_root h hs

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem score_mono (I : Finset ι) (t : ι → Triplet)
    (hw : ∀ i ∈ I, 0 ≤ w i) (S : Labels) (e : H ⊆ K) :
    score I t w S H ≤ score I t w S K := by
  exact LeafBudget.score_mono I t hw S e

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem binary_step (hs : 2 ≤ S.card) (hw : ∀ i ∈ I, 0 ≤ w i) :
    reachable I t w S q ↔ ∃ A B l r,
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
      reachable I t w A l ∧ reachable I t w B r ∧ q ≤ l + r + cutWeight I t w A B := by
  exact LeafBudget.binary_step hs hw

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem binary_leaf (I : Finset ι) (t : ι → Triplet) (w : ι → ℚ)
    (x : ℕ) (q : ℚ) : reachable I t w {x} q ↔ q ≤ 0 := by
  exact LeafBudget.binary_leaf I t w x q

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem first_sum (I : Finset ι) (t : ι → Triplet) (w : ι → ℚ) (S : Labels) :
    ∑ x ∈ S, firstWeight I t w S x = mass I t w S := by
  exact LeafBudget.first_sum I t w S

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem lost_sum (w : ι → ℚ) (S : Labels) (p : ∀ i ∈ I, Proper (t i)) :
    (∑ x ∈ S, (mass I t w S - mass I t w (S.erase x))) = 3 * mass I t w S := by
  exact LeafBudget.lost_sum w S p

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem good_first (w : ι → ℚ) (p : ∀ i ∈ I, Proper (t i)) (s : S.Nonempty) :
    ∃ x ∈ S, 0 ≤ credit I t w S x := by
  exact LeafBudget.good_first w p s

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem peeled_weight (hw : ∀ i ∈ I, 0 ≤ w i) (p : ∀ i ∈ I, Proper (t i))
    {x : ℕ} (hx : x ∈ S) :
    firstWeight I t w S x ≤ cutWeight I t w {x} (S.erase x) := by
  exact LeafBudget.peeled_weight hw p hx

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem one_third (hw : ∀ i ∈ I, 0 ≤ w i) (p : ∀ i ∈ I, Proper (t i))
    (s : S.Nonempty) :
    ∃ H, Comb S H ∧ TreeOn S H ∧ mass I t w S ≤ 3 * score I t w S H := by
  exact LeafBudget.one_third hw p s

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem approximate {r : ℚ} (hr : 0 ≤ r) (hw : ∀ i ∈ I, 0 ≤ w i)
    (p : ∀ i ∈ I, Proper (t i)) {k : ℕ} (s : BudgetFeasible U k S)
    (density : ∀ A, BudgetFeasible U k A → r * mass I t w A ≤ mass I t w S) :
    ∃ H, Comb S H ∧ TreeOn S H ∧
      ∀ A K, BudgetFeasible U k A → TreeOn A K →
        r * score I t w A K ≤ 3 * score I t w S H := by
  exact LeafBudget.approximate hr hw p s density

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem full_pad (h : TreeOn S H) : Full S (insert ∅ H) := by
  exact LeafBudget.full_pad h

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem full_strip (h : Full S H) (hs : S.Nonempty) : TreeOn S (H.erase ∅) := by
  exact LeafBudget.full_strip h hs

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem full_trace (h : Full S H) (a : A ⊆ S) : Full A (trace H A) := by
  exact LeafBudget.full_trace h a

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem trace_twice (H : Family) (a : A ⊆ S) : trace (trace H S) A = trace H A := by
  exact LeafBudget.trace_twice H a

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem extrema (h : Full S H) (ht : X ∈ trace H C) (hx : X.Nonempty) :
    (∃ A ∈ H, A ∩ C = X ∧ Highest H C A) ∧
      (∃ A ∈ H, A ∩ C = X ∧ Lowest H C A) := by
  exact LeafBudget.extrema h ht hx

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem splice_laminar (h : Full U H) (k : Full V K) : Laminar (splice H K (U ∩ V)) := by
  exact LeafBudget.splice_laminar h k

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem amalgamate (h : Full U H) (k : Full V K)
    (e : trace H (U ∩ V) = trace K (U ∩ V)) :
    ∃ F, Full (U ∪ V) F ∧ trace F U = H ∧ trace F V = K := by
  exact LeafBudget.amalgamate h k e

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem bag_value :
    Row U U f A G n q ↔ A ⊆ U ∧ Full A G ∧ A.card = n ∧ q ≤ f A G := by
  exact LeafBudget.bag_value

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem forget (a : C ⊆ B) :
    Row U C f A G n q ↔
      ∃ D K, Row U B f D K n q ∧ D ∩ C = A ∧ trace K A = G := by
  exact LeafBudget.forget a

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem join_iff (d : U ∩ V ⊆ B) (b : B ⊆ V) :
    Row (U ∪ V) B (combine U V f g) A G n q ↔
      ∃ i j l r, n + (A ∩ (U ∩ V)).card = i + j ∧ q ≤ l + r ∧
        Row U (U ∩ V) f (A ∩ (U ∩ V)) (trace G (A ∩ (U ∩ V))) i l ∧
        Row V B g A G j r := by
  exact LeafBudget.join_iff d b

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem trace_display (a : A ⊆ S) (u : Triplet) :
    Displays A (trace H A) u ↔ support u ⊆ A ∧ Displays S H u := by
  exact LeafBudget.trace_display a u

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem local_score (hi : supported I t U) :
    score I t w (S ∩ U) (trace H (S ∩ U)) = score I t w S H := by
  exact LeafBudget.local_score hi

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} [DecidableEq ι] {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem score_union (hi : supported I t U) (hj : supported J t V) (d : Disjoint I J) :
    score (I ∪ J) t w = combine U V (score I t w) (score J t w) := by
  exact LeafBudget.score_union hi hj d

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem erase_nil (I : Finset ι) (t : ι → Triplet) (w : ι → ℚ) (S : Labels)
    (H : Family) : score I t w S (H.erase ∅) = score I t w S H := by
  exact LeafBudget.erase_nil I t w S H

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} [DecidableEq ι] {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem tables (hp : Plan t w U B I L) :
    B ⊆ U ∧ supported I t U ∧ L = Row U B (score I t w) := by
  exact LeafBudget.tables hp

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} [DecidableEq ι] {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem budget_threshold (hp : Plan t w U B I L) (n : ℕ) (hn : 0 < n) (q : ℚ) :
    (∃ A G, L A G n q) ↔
      ∃ S H, BudgetFeasible U n S ∧ TreeOn S H ∧ q ≤ score I t w S H := by
  exact LeafBudget.budget_threshold hp n hn q

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} [DecidableEq ι] {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem budget_max (hp : Plan t w U B I L) (n : ℕ) (hn : 0 < n) (hu : n ≤ U.card) :
    ∃ S H, BudgetFeasible U n S ∧ TreeOn S H ∧
      (∃ A G, L A G n (score I t w S H)) ∧
      (∀ A G q, L A G n q → q ≤ score I t w S H) ∧
      ∀ D K, BudgetFeasible U n D → TreeOn D K → score I t w D K ≤ score I t w S H := by
  exact LeafBudget.budget_max hp n hn hu

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem same_support (ht : TreeOn S H) {u v : Triplet}
    (hu : Proper u) (hv : Proper v) (au : u.left < u.right) (av : v.left < v.right)
    (h : Displays S H u) (k : Displays S H v) (e : support u = support v) : u = v := by
  exact LeafBudget.same_support ht hu hv au av h k e

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem representatives (ht : TreeOn S H)
    (hw : ∀ i ∈ I, 0 ≤ w i) (pr : ∀ i ∈ I, Proper (t i))
    (order : ∀ i ∈ I, (t i).left < (t i).right)
    (unique : Set.InjOn t (I : Set ι)) (sub : J ⊆ I)
    (r : ι → ι) (rep : ∀ i ∈ I,
      r i ∈ J ∧ support (t (r i)) = support (t i) ∧ w i ≤ w (r i)) :
    score I t w S H ≤ mass J t w S := by
  exact LeafBudget.representatives ht hw pr order unique sub r rep

end

section
variable {U V S A B C X Y : Labels} {H K G : Family}
variable {ι : Type*} {I J : Finset ι} {t : ι → Triplet} {w : ι → ℚ}
variable {n : ℕ} {q : ℚ} {f g : Objective} {L : Table}

theorem orient_approx (hw : ∀ i ∈ I, 0 ≤ w i) (p : ∀ i ∈ I, Proper (t i))
    (order : ∀ i ∈ I, (t i).left < (t i).right)
    (unique : Set.InjOn t (I : Set ι)) (sub : J ⊆ I)
    (r : ι → ι) (rep : ∀ i ∈ I,
      r i ∈ J ∧ support (t (r i)) = support (t i) ∧ w i ≤ w (r i))
    {k : ℕ} (s : BudgetFeasible U k S) {z : ℚ} (hz : 0 ≤ z)
    (density : ∀ A, BudgetFeasible U k A → z * mass J t w A ≤ mass J t w S) :
    ∃ H, Comb S H ∧ TreeOn S H ∧
      ∀ A K, BudgetFeasible U k A → TreeOn A K →
        z * score I t w A K ≤ 3 * score I t w S H := by
  exact LeafBudget.orient_approx hw p order unique sub r rep s hz density

end

end LeafBudgetChallenge
