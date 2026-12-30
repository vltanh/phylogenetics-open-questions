module

public import AllLevelsAPX.Canonical
public import AllLevelsAPX.Occurrences

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

variable {k i : ℕ} {T : Finset Triple} {D : Digraph} {N : Network}
  {e b : Bool} {r : ℕ → ℕ}

theorem forward_le_opt (D : Digraph) (r : ℕ → ℕ) (inj : Set.InjOn r (↑(range D.n) : Set ℕ)) :
    forward D r ≤ sourceOpt D := by
  apply le_csSup _ (show ∃ rank : ℕ → ℕ, Set.InjOn rank (↑(range D.n) : Set ℕ) ∧
    forward D rank = forward D r from ⟨r,inj,rfl⟩)
  refine ⟨D.A.length, ?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact List.length_filter_le _ _

theorem optimal_order (D : Digraph) :
    ∃ r : ℕ → ℕ, Set.InjOn r (↑(range D.n) : Set ℕ) ∧ forward D r = sourceOpt D := by
  let S := {m | ∃ f : ℕ → ℕ, Set.InjOn f (↑(range D.n) : Set ℕ) ∧ forward D f = m}
  have nonempty : S.Nonempty := ⟨_,id,fun _ _ _ _ eq => eq,rfl⟩
  have bound : BddAbove S := by
    refine ⟨D.A.length, ?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact List.length_filter_le _ _
  exact Nat.sSup_mem nonempty bound

theorem reverse_bound (D : Digraph) (ok : D.valid) : D.A.length ≤ 2 * sourceOpt D := by
  let back := fun v => D.n - v
  have inj : Set.InjOn back (↑(range D.n) : Set ℕ) := by
    intro x hx y hy eq
    have h := mem_range.mp hx
    have g := mem_range.mp hy
    unfold back at eq; omega
  have count : forward D id + forward D back = D.A.length := by
    rw [forward_sum, forward_sum, ← sum_add_distrib]
    have same (i : ℕ) (hi : i ∈ range D.A.length) :
        (if earns D id i then 1 else 0) + (if earns D back i then 1 else 0) = (1 : ℕ) := by
      obtain ⟨h,g,p⟩ := arc_valid ok (mem_range.mp hi)
      split_ifs <;> simp only [earns, back, id_eq] at * <;> omega
    rw [sum_congr rfl same]
    simp
  have x := forward_le_opt D id (fun _ _ _ _ h => h)
  have y := forward_le_opt D back inj
  omega

theorem optimum_upper (T : Finset Triple) (bound : ℕ)
    (cap : ∀ N, Valid N (support T).card k → score N (renumbered T) ≤ bound) :
    targetOpt k T ≤ bound := by
  unfold targetOpt
  apply csSup_le'
  rintro _ ⟨N,h,rfl⟩
  exact cap N h

theorem optimum_lower (T : Finset Triple) (valid : Valid N (support T).card k) :
    score N (renumbered T) ≤ targetOpt k T := by
  apply le_csSup _ (show ∃ M, Valid M (support T).card k ∧
    score M (renumbered T) = score N (renumbered T) from ⟨N,valid,rfl⟩)
  refine ⟨(renumbered T).card, ?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact card_filter_le _ _

theorem affine_optimum_of_geometry (k : ℕ) (hk : 1 ≤ k)
    (D : Digraph) (ok : D.valid) (b : Bool)
    (all : Active k) (pr : Projects k) (exp : Expands k) :
    targetOpt k (observations k D b) = baseline k D b + sourceOpt D := by
  apply affine_optimum_given_transfers
  · exact fun N h => repair_of_projection k hk D ok b N h all (pr _ _ h)
  · intro rank inj
    obtain ⟨N,h,_,count⟩ := canonical_of_expansion k hk D ok b rank inj all exp
    exact ⟨N,h,count⟩

theorem direct_upper (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (all : Active k) (pr : Projects k) :
    targetOpt k (direct k D) ≤ baseDirect k D + sourceOpt D := by
  apply optimum_upper
  intro N h
  obtain ⟨inj, count⟩ := direct_repair k hk D ok all N h (pr _ _ h)
  exact count.trans (Nat.add_le_add_left (forward_le_opt D _ inj) _)

theorem direct_optimum (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (all : Active k) (pr : Projects k) (exp : Expands k) :
    targetOpt k (direct k D) = baseDirect k D + sourceOpt D ∧
      ∃ N, Valid N (support (direct k D)).card k ∧ oneBlob N ∧
        score N (renumbered (direct k D)) = targetOpt k (direct k D) := by
  obtain ⟨r, inj, opt⟩ := optimal_order D
  obtain ⟨N,h,blob,count⟩ := direct_canonical k hk D ok r inj all exp
  rw [opt] at count
  have lower := optimum_lower (direct k D) h
  rw [count] at lower
  have eq := le_antisymm (direct_upper k hk D ok all pr) lower
  exact ⟨eq,N,h,blob,count.trans eq.symm⟩

theorem direct_loss (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (all : Active k) (exp : Expands k)
    (N : Network) (h : Valid N (support (direct k D)).card k)
    (trace : Subdivides k N (support (direct k D)).card) :
    sourceOpt D - forward D (recovered N (direct k D) D) ≤
      targetOpt k (direct k D) - score N (renumbered (direct k D)) := by
  obtain ⟨r, inj, opt⟩ := optimal_order D
  obtain ⟨M,v,_,count⟩ := direct_canonical k hk D ok r inj all exp
  have cap := (direct_repair k hk D ok all N h trace).2
  have low := optimum_lower (direct k D) v
  rw [count, opt] at low
  omega

theorem direct_l_constants (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (all : Active k) (pr : Projects k) :
    targetOpt k (direct k D) ≤ (2*packetSize k false+1)*sourceOpt D := by
  apply (direct_upper k hk D ok all pr).trans
  unfold baseDirect
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (reverse_bound D ok)) _).trans (by ring_nf; exact le_rfl)

theorem l_constants_of_projection (k : ℕ) (hk : 1 ≤ k) (D : Digraph) (ok : D.valid)
    (all : Active k) (pr : Projects k) :
    targetOpt k (observations k D false) ≤ (2*localSize k+1)*sourceOpt D ∧
    targetOpt k (observations k D true) ≤ (2*(localSize k+80*linkSize k)+1)*sourceOpt D := by
  have bound (b : Bool) : targetOpt k (observations k D b) ≤ baseline k D b + sourceOpt D := by
    apply optimum_upper
    intro N h
    obtain ⟨r,inj,cap⟩ := repair_of_projection k hk D ok b N h all (pr _ _ h)
    exact cap.trans (Nat.add_le_add_left (forward_le_opt D r inj) _)
  have f := Nat.mul_le_mul_left (localSize k) (reverse_bound D ok)
  have he := (links_bound D.A.length (List.length_pos_iff.mpr ok.1)).trans
    (Nat.mul_le_mul_left 16 (reverse_bound D ok))
  have g := Nat.mul_le_mul_left (5*linkSize k) he
  constructor
  · apply (bound false).trans
    simp only [baseline, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact (Nat.add_le_add_right f _).trans (by ring_nf; exact le_rfl)
  · apply (bound true).trans
    simp only [baseline, ↓reduceIte]
    exact (Nat.add_le_add_right (Nat.add_le_add f g) _).trans (by ring_nf; exact le_rfl)

end AllLevelsAPX
