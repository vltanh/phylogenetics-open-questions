module

public import QuartetComponents.Defs

@[expose] public noncomputable section

open scoped Classical BigOperators
namespace QuartetComponents

theorem missed_eq_zero_iff {n : ℕ} (t : Topology n) (S : Finset (Fin n)) :
    missed t S = 0 ↔ hasSplit t S := by
  unfold missed hasSplit
  constructor
  · intro hz Q j hgroups
    by_contra hne
    have hm : Q ∈ (Finset.univ.filter (fun q : Quad n => ∃ k, groups S q k ∧ t.val q ≠ k)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hgroups, hne⟩
    rw [Finset.card_eq_zero.mp hz] at hm
    exact Finset.notMem_empty _ hm
  · intro h
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro Q hQ
    obtain ⟨j, hgroups, hne⟩ := (Finset.mem_filter.mp hQ).2
    exact hne (h Q j hgroups)

theorem projected_candidate_of_score_sum {n : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (P : Profile n) (t : Topology n) (S : Finset (Fin n)) (proxyTree : I → Topology n)
    (hsplit : ∀ i, hasSplit (proxyTree i) S)
    (hsum : Fintype.card I * (score P t + P.card * missed t S) ≤ ∑ i, score P (proxyTree i)) :
    ∃ u : Topology n, hasSplit u S ∧ score P t + P.card * missed t S ≤ score P u := by
  by_contra hfailure
  have hlt (i : I) : score P (proxyTree i) < score P t + P.card * missed t S :=
    lt_of_not_ge (fun hi => hfailure ⟨proxyTree i, hsplit i, hi⟩)
  have hltSum : (∑ i, score P (proxyTree i)) < ∑ _i : I, (score P t + P.card * missed t S) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
  exact (Nat.not_lt_of_ge hsum) (by simpa [Finset.sum_const, nsmul_eq_mul] using hltSum)

theorem allSplits_of_projection_bound {n : ℕ} (P : Profile n) (hp : 0 < P.card)
    (t : Topology n) (ht : optimal P t)
    (hprojection : ∀ S, shared P S → ∃ u : Topology n, hasSplit u S ∧
      score P t + P.card * missed t S ≤ score P u) : eligible P t := by
  intro S hS
  obtain ⟨u, _, hs⟩ := hprojection S hS
  apply (missed_eq_zero_iff t S).mp
  by_contra h
  have hm := Nat.mul_pos hp (Nat.pos_of_ne_zero h)
  have ht' := ht u
  omega

private theorem full_frequency {n : ℕ} (P : Profile n) (Q : Quad n) (j : Fin 3)
    (h : ∀ t ∈ P, t.val Q = j) : frequency P Q j = P.card := by
  rw [frequency, Multiset.filter_eq_self.mpr h]

theorem scoreParts_of_partition {n : ℕ} (P : Profile n) (o : Fin n) (t : Topology n)
    (hfixed : ∀ Q : Quad n, (∀ S ∈ vertices P o, ¬ centered P o S Q) →
      ∀ u ∈ P, u.val Q = t.val Q)
    (hunique : ∀ Q : Quad n, ∀ S ∈ vertices P o, ∀ T ∈ vertices P o,
      centered P o S Q → centered P o T Q → S = T) :
    score P t = P.card * fixedCount P o + ∑ S ∈ vertices P o, localScore P o S t := by
  let V := vertices P o
  let w := fun Q : Quad n => frequency P Q (t.val Q)
  let base := fun Q : Quad n => if ∀ S ∈ V, ¬ centered P o S Q then P.card else 0
  let localTerm := fun (S : Finset (Fin n)) (Q : Quad n) => if centered P o S Q then w Q else 0
  have baseTotal : (∑ Q, base Q) = P.card * fixedCount P o := by
    unfold fixedCount base
    rw [← Finset.sum_filter]
    simp [V, Finset.sum_const, Nat.mul_comm]
  have totalLocal : (∑ Q, ∑ S ∈ V, localTerm S Q) = ∑ S ∈ V, localScore P o S t := by
    rw [Finset.sum_comm]
    rfl
  have point (Q : Quad n) : w Q = base Q + ∑ S ∈ V, localTerm S Q := by
    by_cases hnone : ∀ S ∈ V, ¬ centered P o S Q
    · have hb : base Q = P.card := ite_eq_left hnone
      have hw : w Q = P.card := full_frequency _ _ _ (hfixed Q hnone)
      have hzero : (∑ S ∈ V, localTerm S Q) = 0 :=
        Finset.sum_eq_zero (fun S hS => ite_eq_right (hnone S hS))
      rw [hb, hw, hzero, Nat.add_zero]
    · push Not at hnone
      obtain ⟨S,hS,hcenter⟩ := hnone
      have hbase : base Q = 0 := by
        apply ite_eq_right
        exact fun h => h S hS hcenter
      have hsum : (∑ T ∈ V, localTerm T Q) = w Q := by
        rw [Finset.sum_eq_single S]
        · simp [localTerm, hcenter]
        · intro T hT hTne
          have hncenter : ¬ centered P o T Q := fun hTcenter =>
            hTne (hunique Q T hT S hS hTcenter hcenter)
          simp [localTerm, hncenter]
        · intro hbad
          exact (hbad hS).elim
      simp [hbase, hsum]
  calc
    score P t = ∑ Q, (base Q + ∑ S ∈ V, localTerm S Q) := Finset.sum_congr rfl (fun Q _ => point Q)
    _ = P.card * fixedCount P o + ∑ S ∈ V, localScore P o S t := by
      rw [Finset.sum_add_distrib, baseTotal, totalLocal]

theorem proxy_marginal_sum {A B : Type*} [Fintype A] [Fintype B]
    (left : A → ℕ) (right : B → ℕ) (fixed gain : ℕ) :
    (∑ a, ∑ b, (fixed + gain + Fintype.card A * left a + Fintype.card B * right b)) =
      Fintype.card A * Fintype.card B * (fixed + gain + (∑ a, left a) + ∑ b, right b) := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Nat.mul_assoc]
  simp only [Nat.cast_id]
  ring

end QuartetComponents
