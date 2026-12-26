import TropicalKernels.Defs

namespace TropicalKernels
open scoped BigOperators
noncomputable section

theorem tropicalDist_le_iff {ι : Type*} [Fintype ι] (u v : ι → ℝ) (r : ℝ) :
    tropicalDist u v ≤ r ↔
      0 ≤ r ∧ ∀ i j, (u i - v i) - (u j - v j) ≤ r := by
  classical
  unfold tropicalDist
  rw [Finset.sup'_le_iff]
  constructor
  · intro h
    refine ⟨h 0 (by simp), ?_⟩
    intro i j
    exact h _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
  · rintro ⟨h0, h⟩ x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · simpa [hx] using h0
    · rcases Finset.mem_image.mp hx with ⟨⟨i, j⟩, _, rfl⟩
      exact h i j

theorem tropicalDist_eq_of_certificate {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (r : ℝ) (h : SpanCertificate u v r) :
    tropicalDist u v = r := by
  apply le_antisymm ((tropicalDist_le_iff u v r).mpr ⟨h.1, h.2.1⟩)
  rcases h.2.2 with ⟨i, j, hij⟩
  have hb := ((tropicalDist_le_iff u v (tropicalDist u v)).mp le_rfl).2 i j
  simpa [hij] using hb

theorem scale_span_certificate {ι : Type*} (u v : ι → ℝ) (r s a b : ℝ)
    (h : SpanCertificate u v r) (hs : 0 ≤ s) :
    SpanCertificate (fun i => s * u i + a) (fun i => s * v i + b) (s * r) := by
  refine ⟨mul_nonneg hs h.1, ?_, ?_⟩
  · intro i j
    have hb := mul_le_mul_of_nonneg_left (h.2.1 i j) hs
    nlinarith
  · rcases h.2.2 with ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    calc
      (s * u i + a - (s * v i + b)) -
          (s * u j + a - (s * v j + b)) =
          s * ((u i - v i) - (u j - v j)) := by ring
      _ = s * r := by rw [hij]

theorem tropicalDist_common_offset {ι : Type*} [Fintype ι]
    (u v b : ι → ℝ) :
    tropicalDist (fun i => u i + b i) (fun i => v i + b i) = tropicalDist u v := by
  apply le_antisymm
  · apply (tropicalDist_le_iff _ _ _).mpr
    have h := (tropicalDist_le_iff u v _).mp le_rfl
    refine ⟨h.1, ?_⟩
    intro i j
    simpa only [add_sub_add_right_eq_sub] using h.2 i j
  · apply (tropicalDist_le_iff _ _ _).mpr
    have h := (tropicalDist_le_iff (fun i => u i + b i) (fun i => v i + b i) _).mp
      (le_refl (tropicalDist (fun i => u i + b i) (fun i => v i + b i)))
    exact ⟨h.1, fun i j => by simpa only [add_sub_add_right_eq_sub] using h.2 i j⟩

theorem tropicalDist_projective {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (a b : ℝ) :
    tropicalDist (fun i => u i + a) (fun i => v i + b) = tropicalDist u v := by
  have heq : ∀ i j,
      ((u i + a) - (v i + b)) - ((u j + a) - (v j + b)) =
        (u i - v i) - (u j - v j) := by intros; ring
  apply le_antisymm
  · have h := (tropicalDist_le_iff u v _).mp le_rfl
    exact (tropicalDist_le_iff _ _ _).mpr ⟨h.1, fun i j => by rw [heq]; exact h.2 i j⟩
  · have h := (tropicalDist_le_iff (fun i => u i + a) (fun i => v i + b) _).mp
      (le_refl (tropicalDist (fun i => u i + a) (fun i => v i + b)))
    exact (tropicalDist_le_iff _ _ _).mpr
      ⟨h.1, fun i j => by have := h.2 i j; rwa [heq] at this⟩

theorem tropicalDist_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : κ → ι) (hf : Function.Surjective f) (u v : ι → ℝ) :
    tropicalDist (u ∘ f) (v ∘ f) = tropicalDist u v := by
  apply le_antisymm
  · have h := (tropicalDist_le_iff u v _).mp le_rfl
    exact (tropicalDist_le_iff _ _ _).mpr ⟨h.1, fun i j => h.2 (f i) (f j)⟩
  · have h := (tropicalDist_le_iff (u ∘ f) (v ∘ f) _).mp le_rfl
    refine (tropicalDist_le_iff _ _ _).mpr ⟨h.1, ?_⟩
    intro i j
    rcases hf i with ⟨a, rfl⟩
    rcases hf j with ⟨b, rfl⟩
    exact h.2 a b

theorem edgeLevel_surjective (q : ℕ) : Function.Surjective (@edgeLevel q) := by
  intro k
  refine ⟨⟨(⟨0, by omega⟩, ⟨k.val + 1, by omega⟩), Nat.zero_lt_succ k.val⟩, ?_⟩
  apply Fin.ext
  simp [edgeLevel]

theorem caterpillar_distance {q : ℕ} (h g : Fin q → ℝ) :
    tropicalDist (caterpillar h) (caterpillar g) = tropicalDist h g :=
  tropicalDist_reindex edgeLevel (edgeLevel_surjective q) h g

theorem caterpillar_strict {q : ℕ} (h : Fin q → ℝ) (hh : StrictHeights h) :
    StrictUltrametric (caterpillar h) := by
  refine ⟨fun e => hh.1 (edgeLevel e), ?_⟩
  intro a b c hab hbc
  left
  constructor
  · apply hh.2
    change b.val - 1 < c.val - 1
    have hab' : a.val < b.val := hab
    have hbc' : b.val < c.val := hbc
    omega
  · rfl

theorem normalize_strict_heights {q : ℕ} (h : Fin q → ℝ) (hh : StrictHeights h)
    (a : Fin q) (C : ℝ) (hC : h a ≤ C) :
    StrictHeights (fun k => h k - h a + C) ∧ (h a - h a + C = C) := by
  refine ⟨⟨?_, ?_⟩, by ring⟩
  · intro k
    have hk := hh.1 k
    linarith
  · intro k l hkl
    have hlt := hh.2 hkl
    linarith

theorem normalization_preserves_distance {q : ℕ} (h g : Fin q → ℝ)
    (a : Fin q) (C : ℝ) :
    tropicalDist (caterpillar (fun k => h k - h a + C))
      (caterpillar (fun k => g k - g a + C)) =
        tropicalDist (caterpillar h) (caterpillar g) := by
  rw [caterpillar_distance, caterpillar_distance]
  have heq₁ : (fun k => h k - h a + C) = (fun k => h k + (-h a + C)) := by
    funext k; ring
  have heq₂ : (fun k => g k - g a + C) = (fun k => g k + (-g a + C)) := by
    funext k; ring
  rw [heq₁, heq₂, tropicalDist_projective]

theorem radius_bounds {α : Type*} [Fintype α] (D : α → α → ℝ)
    (hD : MetricArray D) : 0 ≤ radius D ∧ ∀ i j, D i j ≤ radius D := by
  classical
  have hrow : ∀ i, 0 ≤ ∑ j, D i j := fun i =>
    Finset.sum_nonneg (fun j _ => hD.nonneg i j)
  refine ⟨Finset.sum_nonneg (fun i _ => hrow i), ?_⟩
  intro i j
  exact (Finset.single_le_sum (fun k _ => hD.nonneg i k) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => hrow k) (Finset.mem_univ i))

theorem embedded_heights_strict {α : Type*} [Fintype α] [DecidableEq α]
    (D : α → α → ℝ) (hD : MetricArray D) (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ i j, D i j ≤ R) (i : α) :
    StrictHeights (embeddedHeights D R i) := by
  constructor
  · intro k
    unfold embeddedHeights
    have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hd := hD.nonneg i ((Fintype.equivFin α).symm k)
    positivity
  · intro k l hkl
    have hnat : k.val + 1 ≤ l.val := by exact Nat.succ_le_of_lt hkl
    have hrank : (k.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast hnat
    have hbase := mul_le_mul_of_nonneg_left hrank (show 0 ≤ R + 1 by linarith)
    have hk := hbound i ((Fintype.equivFin α).symm k)
    have hl := hD.nonneg i ((Fintype.equivFin α).symm l)
    unfold embeddedHeights
    nlinarith

theorem metric_column_certificate {α : Type*} [Fintype α] [DecidableEq α]
    (D : α → α → ℝ) (hD : MetricArray D) (R : ℝ) (i j : α) :
    SpanCertificate (embeddedHeights D R i) (embeddedHeights D R j) (D i j) := by
  refine ⟨hD.nonneg i j, ?_, ?_⟩
  · intro k l
    have hk := hD.triangle i j ((Fintype.equivFin α).symm k)
    have hl := hD.triangle j i ((Fintype.equivFin α).symm l)
    rw [hD.symmetric j i] at hl
    unfold embeddedHeights
    linarith
  · refine ⟨(Fintype.equivFin α) j, (Fintype.equivFin α) i, ?_⟩
    simp only [embeddedHeights, Equiv.symm_apply_apply, hD.diagonal]
    rw [hD.symmetric j i]
    ring

theorem finite_metric_caterpillar_embedding {α : Type*} [Fintype α] [DecidableEq α]
    (D : α → α → ℝ) (hD : MetricArray D) :
    (∀ i, StrictUltrametric (caterpillar (embeddedHeights D (radius D) i))) ∧
    ∀ i j, tropicalDist (caterpillar (embeddedHeights D (radius D) i))
      (caterpillar (embeddedHeights D (radius D) j)) = D i j := by
  have hR := radius_bounds D hD
  refine ⟨fun i => caterpillar_strict _
    (embedded_heights_strict D hD _ hR.1 hR.2 i), ?_⟩
  intro i j
  rw [caterpillar_distance]
  exact tropicalDist_eq_of_certificate _ _ _ (metric_column_certificate D hD _ i j)

theorem caterpillar_universal_implies_metric (ψ : ℝ → ℝ)
    (hψ : CaterpillarUniversalPSD ψ) : MetricUniversalPSD ψ := by
  intro α _ _ D hD
  have hR := radius_bounds D hD
  have hs := fun i => embedded_heights_strict D hD (radius D) hR.1 hR.2 i
  have hp := hψ α (Fintype.card α) (embeddedHeights D (radius D)) hs
  intro c
  simpa only [(finite_metric_caterpillar_embedding D hD).2] using hp c

end
end TropicalKernels
