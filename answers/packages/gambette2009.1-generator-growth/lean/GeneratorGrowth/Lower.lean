module

public import GeneratorGrowth.MatchingIso
public import GeneratorGrowth.Ports

@[expose] public section
noncomputable section

namespace GeneratorGrowth
attribute [local instance] Classical.propDecidable
open Finset

private theorem source_class_card_le_relabel {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B) (k : ℕ) :
    Fintype.card (SourceClass A k) ≤ Fintype.card (SourceClass B k) := by
  classical
  let lift : {G : Raw A // SourceGood k G} → {G : Raw B // SourceGood k G} :=
    fun G => ⟨relabelRaw e G.1,
      sourceGood_iso G.2 e (fun u v => by simp [relabelRaw])⟩
  let f : SourceClass A k → SourceClass B k := Quotient.map lift (by
    rintro G H ⟨i, hi⟩
    refine ⟨e.symm.trans (i.trans e), ?_⟩
    intro u v
    simpa [lift, relabelRaw] using hi (e.symm u) (e.symm v))
  apply Fintype.card_le_of_injective f
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro G H hab
  have hb : Quotient.mk (rawSetoid k) (lift G) =
      Quotient.mk (rawSetoid k) (lift H) := hab
  have hh : GraphIso (relabelRaw e G.1) (relabelRaw e H.1) := Quotient.exact hb
  obtain ⟨i, hi⟩ := hh
  apply Quotient.sound
  refine ⟨e.trans (i.trans e.symm), ?_⟩
  intro u v
  simpa [relabelRaw] using hi (e u) (e v)

/-- Changing the finite vertex universe does not change the source isomorphism count. -/
theorem source_class_card_congr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (k : ℕ) :
    Fintype.card (SourceClass V k) = Fintype.card (SourceClass W k) :=
  Nat.le_antisymm (source_class_card_le_relabel e k) (source_class_card_le_relabel e.symm k)

theorem source_class_le_total {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (hV : Fintype.card V < 3 * k) :
    Fintype.card (SourceClass V k) ≤ g k := by
  classical
  rw [source_class_card_congr (Fintype.equivFin V) k]
  unfold g
  exact single_le_sum (f := fun n => Fintype.card (SourceClass (Fin n) k))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hV)

/-- The permutation construction is counted in the uncoloured source quotient. -/
theorem matching_lower (q : ℕ) :
    (q + 2).factorial ≤ 8 * Fintype.card (SourceClass (Node q) (q + 2)) := by
  classical
  let f : Equiv.Perm (Fin (q + 2)) → SourceClass (Node q) (q + 2) :=
    fun π => Quotient.mk _ ⟨matching π, matching_source_good π⟩
  have hf (c : SourceClass (Node q) (q + 2)) :
      Fintype.card {π // f π = c} ≤ 8 := by
    by_cases hc : ∃ π, f π = c
    · obtain ⟨π, hπ⟩ := hc
      let code : {σ // f σ = c} → {σ // σ ∈ variants π} := fun σ =>
        ⟨σ.1, matching_iso_variants π σ.1 (Quotient.exact (hπ.trans σ.2.symm))⟩
      have hi : Function.Injective code := by
        intro a b hab
        apply Subtype.ext
        exact congrArg (fun σ : {σ // σ ∈ variants π} => σ.val) hab
      calc
        Fintype.card {σ // f σ = c} ≤ Fintype.card {σ // σ ∈ variants π} :=
          Fintype.card_le_of_injective code hi
        _ = (variants π).card := Fintype.card_coe _
        _ ≤ 8 := variants_card π
    · let : IsEmpty {π // f π = c} := ⟨fun π => hc ⟨π.1, π.2⟩⟩
      simp
  simpa only [Fintype.card_perm, Fintype.card_fin, Nat.mul_comm] using
    card_le_mul_fibres f 8 (fun c => (le_of_eq (card_eq_of_fintypes _ _)).trans (hf c))

/-- A factorial lower bound for the original, unlabelled level-k generators. -/
theorem generator_lower (k : ℕ) (hk : 2 ≤ k) : k.factorial ≤ 8 * g k := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 2 := ⟨k - 2, by omega⟩
  have hv : Fintype.card (Node q) < 3 * (q + 2) := by rw [node_card]; omega
  exact (matching_lower q).trans (Nat.mul_le_mul_left 8 (source_class_le_total (q + 2) hv))

/-- The finite sandwich; the logarithmic asymptotic follows from Stirling's formula. -/
theorem generator_sandwich (k : ℕ) (hk : 2 ≤ k) :
    k.factorial ≤ 8 * g k ∧ g k ≤ (256 * k) ^ k := by
  exact ⟨generator_lower k hk, generator_upper k (by omega)⟩

end GeneratorGrowth
