module

public import CasterGTR.ReadMetric

/-!
# Individual paths on a quartet

The edge-coefficient calculation follows the four-leaf hierarchy argument
in Caster.cons_pathLength_quartet (lean4-caster, Apache-2.0). Here each path is kept separately.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics Caster Wastral

namespace CasterGTR.History.Coupling

variable {H : Finset (Finset Leaves)} (len : Finset Leaves → ℝ)

private theorem compatible {a b : Leaves} (hH : IsHierarchy H)
    (hab : ({a, b} : Finset Leaves) ∈ unroot H) (C : Finset Leaves) (hC : C ∈ H) :
    C ⊆ {a,b} ∨ {a,b} ⊆ C ∨ C ⊆ ({a,b} : Finset Leaves)ᶜ ∨ ({a,b} : Finset Leaves)ᶜ ⊆ C := by
  rcases mem_unroot.mp hab with ⟨hu,-⟩|⟨hu,-⟩
  · rcases hH.2.2.2 C hC _ hu with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (subset_compl_iff_disjoint_right.mpr h)))
  · rcases hH.2.2.2 C hC _ hu with h|h|h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl (by simpa using subset_compl_iff_disjoint_right.mpr h)

set_option maxHeartbeats 900000 in
private theorem first_paths {a b c d : Leaves} (hs : (univ : Finset Leaves) = {a,b,c,d})
    (hn : [a,b,c,d].Nodup) (hH : IsHierarchy H)
    (hq : ({a,b} : Finset Leaves) ∈ unroot H) :
    cons_pathLength H len {a,b} = unrootedLen H len {a} + unrootedLen H len {b} ∧
    cons_pathLength H len {a,c} =
      unrootedLen H len {a} + unrootedLen H len {c} + unrootedLen H len {a,b} ∧
    cons_pathLength H len {a,d} =
      unrootedLen H len {a} + unrootedLen H len {d} + unrootedLen H len {a,b} := by
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := cons_nodup_four hn
  simp only [cons_pathLength_eq_sum, cons_unrootedLen_eq_sum, ← sum_add_distrib]
  suffices ∀ C ∈ H.erase univ,
      let I := fun (A : Finset Leaves) => if (C ∩ A).card = 1 then len C else 0
      let U := fun (A : Finset Leaves) => if C = A ∨ C = Aᶜ then len C else 0
      I {a,b} = U {a} + U {b} ∧ I {a,c} = U {a} + U {c} + U {a,b} ∧
        I {a,d} = U {a} + U {d} + U {a,b} from
    ⟨sum_congr rfl fun C hC => (this C hC).1,
      sum_congr rfl fun C hC => (this C hC).2.1,
      sum_congr rfl fun C hC => (this C hC).2.2⟩
  intro C hC
  have hv := compatible hH hq C (mem_of_mem_erase hC)
  have hne : a ∈ C ∨ b ∈ C ∨ c ∈ C ∨ d ∈ C := by
    obtain ⟨i,hi⟩ := hH.2.2.1 C (mem_of_mem_erase hC)
    have hi' := mem_univ i
    rw [hs, mem_insert, mem_insert, mem_insert, mem_singleton] at hi'
    rcases hi' with rfl|rfl|rfl|rfl <;> tauto
  have hpr : ¬ (a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C) := by
    rw [← cons_forall_four hs, ← Finset.eq_univ_iff_forall]
    exact ne_of_mem_erase hC
  simp only [cons_subset_iff_four hs] at hv
  dsimp only
  rw [cons_card_inter_pair C hab, cons_card_inter_pair C hac, cons_card_inter_pair C had]
  simp only [cons_eq_iff_four hs C]
  simp only [mem_compl, mem_insert, mem_singleton, hab, hac, had, hbc, hbd, hcd,
    hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm, or_false, not_false_eq_true,
    or_true, not_true_eq_false, iff_true, iff_false, true_implies, false_implies,
    and_true, true_and] at hv ⊢
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> by_cases hc : c ∈ C <;>
    by_cases hd : d ∈ C <;> simp [ha, hb, hc, hd] at hv hpr hne ⊢

def treePaths (e : Equiv.Perm Leaves) (H : Finset (Finset Leaves))
    (l : Finset Leaves → ℝ) : Paths :=
  fun i j => if i = j then 0 else cons_pathLength H l {e i,e j}

private theorem symmetric_paths (e : Equiv.Perm Leaves) (i j : Leaves) :
    treePaths e H len i j = treePaths e H len j i := by
  by_cases h : i = j
  · subst j; rfl
  · simp only [treePaths, h, Ne.symm h, ite_false, pair_comm (e i) (e j)]

theorem distance_comm (g : Raw) (i j : Leaves) : distance g i j = distance g j i := by
  have hk : ∀ i j q, mate i q = j ↔ mate j q = i := by decide
  simp only [distance, hk i j, add_comm (g.2.1 i)]

theorem paths_ext {D : Paths} {g : Raw}
    (hs : ∀ i j, D i j = D j i) (hd : ∀ i, D i i = 0)
    (hu : ∀ i j, i < j → D i j = distance g i j) : D = encode g := by
  funext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [encode, h.ne, hu i j h]
  · subst j
    simp [encode, hd]
  · simp [encode, h.ne', hs i j, hu j i h, distance_comm g i j]

theorem ordered_leaves (e : Equiv.Perm Leaves) (q : Fin 3) :
    (univ : Finset Leaves) = {e 0,e (mate 0 q),e (mate 0 (q+1)),e (mate 0 (q+2))} ∧
      [e 0,e (mate 0 q),e (mate 0 (q+1)),e (mate 0 (q+2))].Nodup := by
  constructor
  · ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [mem_univ, mem_insert, mem_singleton, e.injective.eq_iff, true_iff]
    exact (show ∀ (q : Fin 3) (j : Leaves),
      j = 0 ∨ j = mate 0 q ∨ j = mate 0 (q+1) ∨ j = mate 0 (q+2) by decide) q j
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, e.injective.eq_iff]
    fin_cases q <;> decide

theorem paths_encode (e : Equiv.Perm Leaves) (q : Fin 3) (hH : IsHierarchy H)
    (hq : ({e 0,e (mate 0 q)} : Finset Leaves) ∈ unroot H) :
    treePaths e H len = encode (q, fun i => unrootedLen H len {e i},
      unrootedLen H len {e 0,e (mate 0 q)}) := by
  obtain ⟨hs,hn⟩ := ordered_leaves e q
  obtain ⟨ab,ac,ad⟩ := first_paths len hs hn hH hq
  obtain ⟨s₁,s₂,s₃⟩ := cons_pathLength_quartet hs hn hH hq len
  have cd : cons_pathLength H len {e (mate 0 (q+1)),e (mate 0 (q+2))} =
      unrootedLen H len {e (mate 0 (q+1))} + unrootedLen H len {e (mate 0 (q+2))} := by
    linarith only [ab,s₁]
  have bd : cons_pathLength H len {e (mate 0 q),e (mate 0 (q+2))} =
      unrootedLen H len {e (mate 0 q)} + unrootedLen H len {e (mate 0 (q+2))} +
        unrootedLen H len {e 0,e (mate 0 q)} := by linarith only [ac,s₂]
  have bc : cons_pathLength H len {e (mate 0 q),e (mate 0 (q+1))} =
      unrootedLen H len {e (mate 0 q)} + unrootedLen H len {e (mate 0 (q+1))} +
        unrootedLen H len {e 0,e (mate 0 q)} := by linarith only [ad,s₃]
  refine paths_ext (symmetric_paths len e) (fun i => by simp [treePaths]) ?_
  intro i j hij
  rw [treePaths, ite_eq_right hij.ne]
  fin_cases q <;> norm_num [mate] at ab ac ad cd bd bc ⊢ <;>
    fin_cases i <;> fin_cases j <;> first | exact (False.elim ((by decide : ¬ _ ) hij)) |
      (norm_num [distance, mate] at hij ⊢; first | assumption |
        rwa [pair_comm, add_comm (unrootedLen _ _ {_}) (unrootedLen _ _ {_})])

theorem some_split (e : Equiv.Perm Leaves) (hH : IsBinaryHierarchy H) :
    ∃ q, ({e 0,e (mate 0 q)} : Finset Leaves) ∈ unroot H := by
  obtain ⟨hs,hn⟩ := ordered_leaves e 0
  rcases cons_topology hs hn hH with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

variable {α : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}

private theorem indicator_mean (z : Pattern α) (q : Fin 3) (s : Leaves → ℝ) (x : ℝ) :
    patternMean π Q (patternIndicator z) q s x =
      quartetPatternProb π Q (s 0) (s (mate 0 q)) (s (mate 0 (q+1))) (s (mate 0 (q+2))) x
        (z 0) (z (mate 0 q)) (z (mate 0 (q+1))) (z (mate 0 (q+2))) := by
  have h (u : Pattern α) :
      inOrder (patternIndicator z) q (u 0) (u (mate 0 q)) (u (mate 0 (q+1))) (u (mate 0 (q+2))) =
        patternIndicator z u := by
    unfold inOrder
    congr 1
    funext i
    fin_cases q <;> fin_cases i <;> rfl
  obtain ⟨hs,hn⟩ := ordered_leaves (Equiv.refl Leaves) q
  unfold patternMean cons_quartetMean
  let f := fun a b c d => quartetPatternProb π Q (s 0) (s (mate 0 q))
    (s (mate 0 (q+1))) (s (mate 0 (q+2))) x a b c d * inOrder (patternIndicator z) q a b c d
  refine (cons_sum_four hs hn f).symm.trans ?_
  simp only [f, Equiv.refl_apply, h, patternIndicator, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, mem_univ, ite_true]

def probAt (π : α → ℝ) (Q : Matrix α α ℝ) (z : Pattern α) (g : Raw) :=
  patternMean π Q (patternIndicator z) g.1 g.2.1 g.2.2

/-- The conditional pattern law depends on the labelled distance matrix.
The condition on its pairing sums excludes a star. -/
theorem site_decode (e : Equiv.Perm Leaves) (hH : IsBinaryHierarchy H)
    (hl : ∀ C ∈ H, C ≠ univ → 0 ≤ len C) (hu : uniqueSplit (treePaths e H len))
    (hrev : IsReversible π Q) (z : Pattern α) :
    treePatternProb H len π Q (z ∘ e.symm) = probAt π Q z (decode (treePaths e H len)) := by
  obtain ⟨q,hq⟩ := some_split e hH
  obtain ⟨hs,hn⟩ := ordered_leaves e q
  have he := paths_encode len e q hH.1 hq
  rw [he] at hu ⊢
  rw [decode_encode _ (cons_unrootedLen_nonneg hl _) hu, probAt, indicator_mean,
    treePatternProb_quartet hH hrev hs hn hq]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end CasterGTR.History.Coupling
