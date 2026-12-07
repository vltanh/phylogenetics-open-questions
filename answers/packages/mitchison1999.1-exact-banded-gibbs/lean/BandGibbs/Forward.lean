module

public import BandGibbs.Defs

@[expose] public section

noncomputable section

open scoped BigOperators

namespace BandGibbsChallenge

open Classical

theorem band_forward_zero {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) (u : V) :
    bandForward G B 0 u = if G.start = u ∧ B 0 u then 1 else 0 := by
  unfold bandForward
  change (∑ p : Path V 0, if p 0 = G.start ∧ p 0 = u ∧ PrefixInside B 0 p
    then prefixProduct G 0 p else 0) = _
  rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
  change (∑ x : V, if x = G.start ∧ x = u ∧ PrefixInside B 0 (fun _ => x)
    then prefixProduct G 0 (fun _ => x) else 0) = _
  have h (v : V) : PrefixInside B 0 (fun _ => v) ↔ B 0 v := by
    constructor
    · intro hh
      exact hh 0
    · intro hh j
      have hj : j = 0 := by
        apply Fin.ext
        have hlt := j.isLt
        simp only [Fin.val_zero] at hlt ⊢
        omega
      subst j
      exact hh
  have hprod (v : V) : prefixProduct G 0 (fun _ => v) = 1 := by
    haveI : IsEmpty (Fin ((0 : Fin (m + 1)).val)) := by
      change IsEmpty (Fin 0)
      infer_instance
    unfold prefixProduct
    rw [Finset.univ_eq_empty, Finset.prod_empty]
  simp only [h, hprod]
  have hr (x : V) :
      (if x = G.start ∧ x = u ∧ B 0 x then (1 : ℝ) else 0) =
      if x = u then (if G.start = u ∧ B 0 u then 1 else 0) else 0 := by
    by_cases hh : x = u <;> simp [hh, eq_comm]
  simp_rw [hr, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem prefix_snoc_inside {V : Type} {m : ℕ} (B : Band V m) (i : Fin m)
    (p : Path V i.val) (w : V) :
    PrefixInside B i.succ (Fin.snoc p w) ↔ PrefixInside B i.castSucc p ∧ B i.succ w := by
  constructor
  · intro h
    exact ⟨fun j => by simpa using h j.castSucc, by simpa [Fin.succ] using h (Fin.last (i.val + 1))⟩
  · rintro ⟨hp, hw⟩ j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [Fin.succ] using hw
    · simpa using hp j

private theorem prefix_snoc_weight {V : Type} {m : ℕ} (G : PrefixGraph V m) (i : Fin m)
    (p : Path V i.val) (w : V) :
    prefixProduct G i.succ (Fin.snoc p w) =
      prefixProduct G i.castSucc p * G.edge i (p (Fin.last i.val)) w := by
  unfold prefixProduct
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [Fin.prod_univ_castSucc]
  have hcast (j : Fin i.val) : j.castSucc.succ = j.succ.castSucc := by
    apply Fin.ext
    rfl
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl
  · have hl : (Fin.last i.val).succ = Fin.last (i.val + 1) := by
      apply Fin.ext
      rfl
    rw [hl, Fin.snoc_last, Fin.snoc_castSucc]
    rfl

theorem band_forward_step {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) (i : Fin m) (v : V) :
    bandForward G B i.succ v =
      if B i.succ v then ∑ u, bandForward G B i.castSucc u * G.edge i u v else 0 := by
  let e : V × Path V i.val ≃ Path V (i.val + 1) := Fin.snocEquiv (fun _ => V)
  unfold bandForward
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hzero (p : Path V i.val) (w : V) : Fin.snoc (α := fun _ => V) p w 0 = p 0 := by
    rw [show (0 : Fin (i.val + 2)) = Fin.castSucc (0 : Fin (i.val + 1)) by exact Fin.ext rfl,
      Fin.snoc_castSucc]
  simp only [e, Fin.snocEquiv_apply, Fin.snoc_last, hzero, prefix_snoc_inside, prefix_snoc_weight]
  have hrow (w : V) :
      (∑ p : Path V i.val, if p 0 = G.start ∧ w = v ∧ PrefixInside B i.castSucc p ∧ B i.succ w
        then prefixProduct G i.castSucc p * G.edge i (p (Fin.last i.val)) w else 0) =
      if w = v then
        if B i.succ v then
          ∑ p : Path V i.val, if p 0 = G.start ∧ PrefixInside B i.castSucc p
            then prefixProduct G i.castSucc p * G.edge i (p (Fin.last i.val)) v else 0
        else 0
      else 0 := by
    by_cases h : w = v
    · subst w
      by_cases hv : B i.succ v <;> simp [hv]
    · simp [h]
  simp_rw [hrow]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs with hv
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    let last := p (Fin.last i.val)
    by_cases good : p 0 = G.start ∧ PrefixInside B i.castSucc p
    · simp only [if_pos good]
      rw [Finset.sum_eq_single last]
      · simp [last, good.1, good.2]
      · intro u _ hne
        have hlast : p (Fin.last i.val) ≠ u := Ne.symm hne
        simp [hlast]
      · simp
    · have hnone (u : V) : ¬ (p 0 = G.start ∧ p (Fin.last i.val) = u ∧
          PrefixInside B i.castSucc p) := fun h => good ⟨h.1, h.2.2⟩
      simp [good, hnone]
  · rfl

theorem terminal_band_forward {V : Type} [Fintype V] {m : ℕ}
    (G : PrefixGraph V m) (B : Band V m) :
    insideMass G B = ∑ v, if G.accepts v then bandForward G B (Fin.last m) v else 0 := by
  unfold insideMass bandForward
  change _ = ∑ v, if G.accepts v then ∑ p : Path V m,
    if p 0 = G.start ∧ p (Fin.last m) = v ∧ PrefixInside B (Fin.last m) p
      then prefixProduct G (Fin.last m) p else 0 else 0
  have h (v : V) :
      (if G.accepts v then ∑ p : Path V m, if p 0 = G.start ∧ p (Fin.last m) = v ∧
        PrefixInside B (Fin.last m) p then prefixProduct G (Fin.last m) p else 0 else 0) =
      ∑ p : Path V m, if G.accepts v ∧ p 0 = G.start ∧ p (Fin.last m) = v ∧ Inside B p
        then productWeight G p else 0 := by
    by_cases hv : G.accepts v <;> simp [hv, PrefixInside, Inside, prefixProduct, productWeight]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  let last := p (Fin.last m)
  symm
  rw [Finset.sum_eq_single_of_mem last (Finset.mem_univ last)]
  · rw [acceptedWeight]
    by_cases hp : Inside B p <;> by_cases hs : p 0 = G.start <;>
      by_cases hv : G.accepts last <;> simp [Accepted, hp, hs, hv, last] at *
  · intro v _ hne
    have hv : p (Fin.last m) ≠ v := Ne.symm hne
    simp [hv]

end BandGibbsChallenge
