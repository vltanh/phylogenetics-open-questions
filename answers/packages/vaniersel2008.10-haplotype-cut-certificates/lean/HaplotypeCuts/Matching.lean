module

public import HaplotypeCuts.Main
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace HaplotypeCuts

/-- Transfer the two matching bounds and the general lower bound into the
strict `3 * ell / 4 + 1` ratio, without division or real-number rounding. -/
theorem matching_approximation_arithmetic {q p n r ell : Nat}
    (houtput : q + p ≤ 2 * n) (hindependent : 2 * n ≤ r + 4 * p)
    (hlower : 2 * n ≤ (ell + 1) * (r - 1)) (hr : 0 < r) :
    4 * q < (3 * ell + 4) * r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simp only [Nat.succ_sub_one] at hlower
  have htriple := Nat.mul_le_mul_left 3 hlower
  have hfirst : 4 * q ≤ 6 * n + (s + 1) := by omega
  have hsecond : 6 * n + (s + 1) ≤ 3 * ((ell + 1) * s) + (s + 1) := by omega
  apply Nat.lt_of_le_of_lt (Nat.le_trans hfirst hsecond)
  simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc]
  omega

-- BEGIN SHARED MATCHING DEFINITIONS
/-- Two actual genotype rows are compatible precisely when a common haplotype
can participate in resolving both rows. -/
def RowCompatible {J : Type*} (g₁ g₂ : Genotype J) : Prop :=
  ∃ u v w : Haplotype J, blend u v = g₁ ∧ blend u w = g₂
-- END SHARED MATCHING DEFINITIONS

def resolutionEnd {E V : Type*} (a b : E → V) (e : E) (s : Bool) : V :=
  if s then b e else a e

theorem resolutionEnd_blend {E V J : Type*}
    {g : E → Genotype J} {h : V → Haplotype J} {a b : E → V}
    (res : Resolves g h a b) (e : E) (s : Bool) :
    blend (h (resolutionEnd a b e s)) (h (resolutionEnd a b e (!s))) = g e := by
  cases s
  · simpa only [resolutionEnd, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      using res e
  · simpa only [resolutionEnd, ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
      blend_symm] using res e

theorem rowCompatible_of_endpoint_eq {E V J : Type*}
    {g : E → Genotype J} {h : V → Haplotype J} {a b : E → V}
    (res : Resolves g h a b) {e f : E} {s t : Bool}
    (heq : resolutionEnd a b e s = resolutionEnd a b f t) :
    RowCompatible (g e) (g f) := by
  refine ⟨h (resolutionEnd a b e s), h (resolutionEnd a b e (!s)),
    h (resolutionEnd a b f (!t)), resolutionEnd_blend res e s, ?_⟩
  rw [heq]
  exact resolutionEnd_blend res f t

/-- Pairwise incompatible nontrivial rows require two distinct haplotypes each.
The conclusion counts actual endpoints of an arbitrary resolving family. -/
theorem incompatible_rows_lower_bound {E U V J : Type*} [Fintype U] [Fintype V]
    {g : E → Genotype J} {h : V → Haplotype J} {a b : E → V}
    (res : Resolves g h a b) (nt : Nontrivial g) (row : U → E)
    (incompatible : ∀ u v, u ≠ v → ¬ RowCompatible (g (row u)) (g (row v))) :
    2 * Fintype.card U ≤ Fintype.card V := by
  let f : U × Bool → V := fun x => resolutionEnd a b (row x.1) x.2
  have hinj : Function.Injective f := by
    rintro ⟨u, s⟩ ⟨v, t⟩ heq
    have huv : u = v := by
      by_contra hne
      exact incompatible u v hne (rowCompatible_of_endpoint_eq res heq)
    subst v
    have hst : s = t := by
      cases s <;> cases t
      · rfl
      · exact False.elim (resolution_nonloop res nt (row u) (by
          simpa only [f, resolutionEnd, Bool.false_eq_true, ite_false, ite_true] using heq))
      · exact False.elim (resolution_nonloop res nt (row u) (by
          simpa only [f, resolutionEnd, Bool.false_eq_true, ite_false, ite_true] using heq.symm))
      · rfl
    exact Prod.ext rfl hst
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm] using hc

/-- Rows are indexed by a partition into matched pairs and unmatched rows.
Each matched pair shares its first resolving endpoint; every output vertex is
used. These structural properties imply the usual `2*n-p` output bound. -/
theorem matching_used_haplotypes_bound {P U V : Type*}
    [Fintype P] [Fintype U] [Fintype V]
    (a b : P ⊕ (P ⊕ U) → V)
    (shared : ∀ p, a (Sum.inl p) = a (Sum.inr (Sum.inl p)))
    (used : ∀ v, (∃ e, a e = v) ∨ (∃ e, b e = v)) :
    Fintype.card V + Fintype.card P ≤ 2 * Fintype.card (P ⊕ (P ⊕ U)) := by
  let f : P ⊕ (P ⊕ (P ⊕ (U ⊕ U))) → V
    | .inl p => a (.inl p)
    | .inr (.inl p) => b (.inl p)
    | .inr (.inr (.inl p)) => b (.inr (.inl p))
    | .inr (.inr (.inr (.inl u))) => a (.inr (.inr u))
    | .inr (.inr (.inr (.inr u))) => b (.inr (.inr u))
  have hsurj : Function.Surjective f := by
    intro v
    rcases used v with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rcases e with p | (p | u)
      · exact ⟨.inl p, rfl⟩
      · exact ⟨.inl p, shared p⟩
      · exact ⟨.inr (.inr (.inr (.inl u))), rfl⟩
    · rcases e with p | (p | u)
      · exact ⟨.inr (.inl p), rfl⟩
      · exact ⟨.inr (.inr (.inl p)), rfl⟩
      · exact ⟨.inr (.inr (.inr (.inr u))), rfl⟩
  have hc := Fintype.card_le_of_surjective f hsurj
  simp only [Fintype.card_sum] at hc ⊢
  omega

/-- A matching certificate for actual genotype resolutions yields the strict
`3*ell/4+1` comparison. This theorem verifies the performance implication of
the certificate, not an implementation that finds a maximal matching. -/
theorem matching_resolution_approximation {P U V W J : Type*}
    [Fintype P] [Fintype U] [Fintype V] [Fintype W]
    [DecidableEq W] [Nonempty W]
    {g : P ⊕ (P ⊕ U) → Genotype J}
    {h₁ : V → Haplotype J} {h₂ : W → Haplotype J}
    {a₁ b₁ : P ⊕ (P ⊕ U) → V} {a₂ b₂ : P ⊕ (P ⊕ U) → W} {ell : Nat}
    (_res₁ : Resolves g h₁ a₁ b₁) (res₂ : Resolves g h₂ a₂ b₂)
    (nt : Nontrivial g) (hg : Function.Injective g) (hh₂ : Function.Injective h₂)
    (bound : ColumnBound g ell)
    (shared : ∀ p, a₁ (Sum.inl p) = a₁ (Sum.inr (Sum.inl p)))
    (used : ∀ v, (∃ e, a₁ e = v) ∨ (∃ e, b₁ e = v))
    (unmatched : ∀ u v, u ≠ v →
      ¬ RowCompatible (g (Sum.inr (Sum.inr u))) (g (Sum.inr (Sum.inr v)))) :
    4 * Fintype.card V < (3 * ell + 4) * Fintype.card W := by
  have hout := matching_used_haplotypes_bound a₁ b₁ shared used
  have hind := incompatible_rows_lower_bound res₂ nt
    (fun u => Sum.inr (Sum.inr u)) unmatched
  have hcount : 2 * Fintype.card (P ⊕ (P ⊕ U)) ≤
      Fintype.card W + 4 * Fintype.card P := by
    simp only [Fintype.card_sum]
    omega
  exact matching_approximation_arithmetic hout hcount
    (general_lbsha res₂ nt hg hh₂ bound) Fintype.card_pos

end HaplotypeCuts
