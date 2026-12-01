import DrMLFlow.Paths

set_option autoImplicit false

namespace DrMLFlow.Input

variable {n : ℕ} (I : Input n)

theorem anc_refl (g : Fin n) : I.Anc g g := prefix_refl _

theorem anc_trans {u v w : Fin n} (huv : I.Anc u v) (hvw : I.Anc v w) : I.Anc u w :=
  prefix_trans huv hvw

theorem anc_antisymm {u v : Fin n} (huv : I.Anc u v) (hvu : I.Anc v u) : u = v :=
  I.address_injective (prefix_antisymm huv hvu)

theorem mu_monotone {u v : Fin n} (huv : I.Anc u v) : Prefix (I.mu u) (I.mu v) := by
  apply (I.lca_property v (I.mu u)).2
  intro l hl hvl
  exact (I.lca_property u (I.mu u)).1 (prefix_refl _) l hl (I.anc_trans huv hvl)

theorem mu_leaf (g : Fin n) (hg : g ∉ I.internal) : I.mu g = I.label g := by
  apply prefix_antisymm
  · exact (I.lca_property g (I.mu g)).1 (prefix_refl _) g hg (I.anc_refl g)
  · apply (I.lca_property g (I.label g)).2
    intro l hl hgl
    have : l = g := I.leaf_maximal g hg l hgl
    subst l
    exact prefix_refl _

theorem left_anc (g : Fin n) (hg : g ∈ I.internal) : I.Anc g (I.left g) :=
  ⟨[false], I.left_address g hg⟩

theorem right_anc (g : Fin n) (hg : g ∈ I.internal) : I.Anc g (I.right g) :=
  ⟨[true], I.right_address g hg⟩

theorem candidate_strict_descendant {a g : Fin n} (ha : I.Candidate a)
    (hag : I.Anc a g) (hne : a ≠ g) : (I.mu a).length < (I.mu g).length := by
  rcases I.descendant_child a ha.1 g hag (Ne.symm hne) with h | h
  · have hfirst := prefix_strict_length (I.mu_monotone (I.left_anc a ha.1)) ha.2.1
    have hsecond := prefix_length (I.mu_monotone h)
    omega
  · have hfirst := prefix_strict_length (I.mu_monotone (I.right_anc a ha.1)) ha.2.2
    have hsecond := prefix_length (I.mu_monotone h)
    omega

theorem mu_reconciles {specs : Finset (Fin n)} (hSpecs : I.ValidSpecs specs) : I.Reconciles specs I.mu := by
  refine ⟨I.mu_mem, I.mu_leaf, ?_, ?_, ?_⟩
  · intro u v huv; exact I.mu_monotone huv
  · intro g hg; rfl
  · intro a ha g hag hne
    exact I.candidate_strict_descendant (hSpecs a ha) hag hne

theorem reconciles_relaxed {specs : Finset (Fin n)} (hSpecs : I.ValidSpecs specs)
    {f : Fin n → Path} (hf : I.Reconciles specs f) : I.Relaxed specs f := by
  refine ⟨hf.range, ?_, ?_, ?_⟩
  · intro g
    apply (I.lca_property g (f g)).2
    intro l hl hgl
    rw [← hf.leaf l hl]
    exact hf.ancestry g l hgl
  · intro g hg
    by_cases hint : g ∈ I.internal
    · have hs : g ∈ specs := by simpa [duplicates, hint] using hg
      exact hf.speciation g hs
    · exact (hf.leaf g hint).trans (I.mu_leaf g hint).symm
  · intro a ha g hag hne
    rw [← hf.speciation a ha]
    exact hf.strict a ha g hag hne

theorem relaxed_ordered_reconciles {specs : Finset (Fin n)} (hSpecs : I.ValidSpecs specs)
    {f : Fin n → Path} (hf : I.Relaxed specs f) (ho : I.Ordered f) : I.Reconciles specs f := by
  refine ⟨hf.range, ?_, ho, ?_, ?_⟩
  · intro g hg
    have hn : g ∉ I.duplicates specs := by simp [duplicates, hg]
    exact (hf.fixed g hn).trans (I.mu_leaf g hg)
  · intro g hg
    exact hf.fixed g (by simp [duplicates, hg])
  · intro a ha g hag hne
    rw [hf.fixed a (by simp [duplicates, ha])]
    exact hf.strict a ha g hag hne

theorem source_interval_equivalence {specs : Finset (Fin n)} (hSpecs : I.ValidSpecs specs)
    (f : Fin n → Path) : I.Reconciles specs f ↔ I.Relaxed specs f ∧ I.Ordered f := by
  exact ⟨fun hf => ⟨I.reconciles_relaxed hSpecs hf, hf.ancestry⟩,
    fun hf => I.relaxed_ordered_reconciles hSpecs hf.1 hf.2⟩

end DrMLFlow.Input
