module

public import HaplotypeCuts.Counting
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Push

@[expose] public section

namespace HaplotypeCuts

theorem blend_symm {J : Type*} (u v : Haplotype J) : blend u v = blend v u := by
  funext j
  cases hu : u j <;> cases hv : v j <;> simp [blend, hu, hv]

theorem blend_two_iff {J : Type*} (u v : Haplotype J) (j : J) :
    blend u v j = 2 ↔ u j ≠ v j := by
  cases hu : u j <;> cases hv : v j <;> simp [blend, hu, hv]

theorem resolution_nonloop {E V J : Type*} {g : E → Genotype J}
    {h : V → Haplotype J} {a b : E → V} (res : Resolves g h a b)
    (nt : Nontrivial g) : ∀ e, a e ≠ b e := by
  intro e he
  obtain ⟨j, hj⟩ := nt e
  rw [← res e] at hj
  have := (blend_two_iff _ _ j).mp hj
  exact this (congrArg (fun v => h v j) he)

theorem resolution_pairs_injective {E V J : Type*} {g : E → Genotype J}
    {h : V → Haplotype J} {a b : E → V} (res : Resolves g h a b)
    (hg : Function.Injective g) :
    ∀ e f, (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) → e = f := by
  intro e f hp
  apply hg
  rw [← res e, ← res f]
  rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
  · rw [ha, hb, blend_symm]

def coordinateCut {V J : Type*} (h : V → Haplotype J) (j : J) : Cut V :=
  fun v => if h v j then 1 else 0

theorem coordinateCut_ne_iff {V J : Type*} (h : V → Haplotype J) (j : J) (u v : V) :
    coordinateCut h j u ≠ coordinateCut h j v ↔ h u j ≠ h v j := by
  cases hu : h u j <;> cases hv : h v j <;> simp [coordinateCut, hu, hv]

theorem coordinate_cut_size {E V J : Type*} [Fintype E]
    {g : E → Genotype J} {h : V → Haplotype J} {a b : E → V}
    (res : Resolves g h a b) (j : J) :
    cutSize a b (coordinateCut h j) = (Finset.univ.filter fun e => g e j = 2).card := by
  unfold cutSize
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, coordinateCut_ne_iff]
  rw [← res e, blend_two_iff]

/-- `thm:main` Distinct haplotypes are separated by a bounded coordinate cut. -/
theorem coordinate_small_separation {E V J : Type*} [Fintype E]
    {g : E → Genotype J} {h : V → Haplotype J} {a b : E → V} {ℓ : ℕ}
    (res : Resolves g h a b) (hh : Function.Injective h) (bound : ColumnBound g ℓ) :
    ∀ u v, u ≠ v → ∃ c : Cut V, cutSize a b c ≤ ℓ ∧ c u ≠ c v := by
  intro u v huv
  have hex : ∃ j, h u j ≠ h v j := by
    by_contra hn
    push Not at hn
    exact huv (hh (funext hn))
  obtain ⟨j, hj⟩ := hex
  refine ⟨coordinateCut h j, ?_, (coordinateCut_ne_iff h j u v).mpr hj⟩
  rw [coordinate_cut_size res]
  exact bound j

/-- The exact haplotyping lower bound from an explicit cut certificate. -/
theorem haplotype_certificate_lower_bound {E V J : Type*}
    [Fintype E] [Fintype V] [DecidableEq V]
    {g : E → Genotype J} {h : V → Haplotype J} {a b : E → V} {ℓ : ℕ}
    (res : Resolves g h a b) (nt : Nontrivial g) (hg : Function.Injective g)
    (cert : CutCertificate a b ℓ) :
    2 * Fintype.card E ≤ (ℓ + 1) * (Fintype.card V - 1) :=
  certificate_density a b cert (resolution_nonloop res nt) (resolution_pairs_injective res hg)

/-- Discarding unused haplotypes leaves at most two per genotype. -/
theorem used_haplotypes_bound {E V : Type*} [Fintype E] [Fintype V]
    (a b : E → V) (used : ∀ v, (∃ e, a e = v) ∨ (∃ e, b e = v)) :
    Fintype.card V ≤ 2 * Fintype.card E := by
  classical
  let f : E ⊕ E → V := Sum.elim a b
  have hf : Function.Surjective f := by
    intro v
    rcases used v with ⟨e, he⟩ | ⟨e, he⟩
    · exact ⟨Sum.inl e, he⟩
    · exact ⟨Sum.inr e, he⟩
  have hh := Fintype.card_le_of_surjective f hf
  simpa only [Fintype.card_sum, two_mul] using hh

theorem approximation_arithmetic {q r n ℓ : ℕ} (hq : q ≤ 2 * n)
    (hr : 2 * n ≤ (ℓ + 1) * (r - 1)) (hrp : 0 < r) : q < (ℓ + 1) * r := by
  have : (ℓ + 1) * (r - 1) < (ℓ + 1) * r := by
    apply Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  exact lt_of_le_of_lt (hq.trans hr) this

end HaplotypeCuts
