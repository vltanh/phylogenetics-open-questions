module

public import EditRadius.Advice

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- A sample of failed rows contains a row outside the solution's exception set. -/
private theorem sampled_row {I : Type} {t : ℕ} {S U : Finset I}
    (hs : t < S.card) (hu : U.card ≤ t) :
    ∃ i ∈ sampleRows t S, i ∈ S ∧ i ∉ U := by
  have h : sampleRows t S ⊆ S ∧ (sampleRows t S).card = t+1 := by
    unfold sampleRows
    rw [dite_eq_left hs]
    exact (exists_subset_card_eq (show t+1 ≤ S.card from hs)).choose_spec
  have miss : ¬ sampleRows t S ⊆ U := by
    intro sub
    have := card_le_card sub
    omega
  obtain ⟨i, hi, hmiss⟩ := not_subset.mp miss
  exact ⟨i, hi, h.1 hi, hmiss⟩

/-- Along the solution profile in `thm:search`, trials constrained by solution keys
either succeed or reveal another such key. -/
theorem finds_profile {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t : ℕ)
    (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (lengthOK : ℕ → Prop)
    (bounds : ∀ i, b i ≤ r) (alphabet : ∀ i, inside A (T i))
    (hc : ∀ i, transfers P r W A (T i))
    (s : List Event) (hs : legal W.length A 0 s) (hopt : s.length = lev W (write 0 W s))
    (hlen : s.length ≤ r) (hl : lengthOK (write 0 W s).length)
    (he : (failed T b (write 0 W s)).card ≤ t) :
    accepts T b t P r W A lengthOK := by
  let xs := profile P r W none s
  have hxs : xs ∈ codes (Shape r) r :=
    (codes_iff ..).mpr ((profile_length P r W none s).trans_le hlen)
  have hbound : (traceKeys P 0 s).card ≤ 3*r :=
    (key_count ..).trans (Nat.mul_le_mul_left _ hlen)
  refine ⟨xs, hxs, reach _ (traceKeys P 0 s) _ _ hbound ?_⟩
  intro J hJ
  have ex : ∃ z, realizes P r W A xs J z := ⟨s, hs, rfl, hJ⟩
  let y := ex.choose
  have hy : realizes P r W A xs J y := ex.choose_spec
  have tr : trial P r W A xs J = some y := by rw [trial, dite_eq_left ex]
  have hp : profile P r W none s = profile P r W none y := hy.2.1.symm
  by_cases ok : (failed T b (write 0 W y)).card ≤ t
  · refine .inl ⟨y, tr, ?_, ok⟩
    rw [← equal_output_length P r W A s y hs hy.1 hp]
    exact hl
  obtain ⟨i, hi, hfail, hgood⟩ := sampled_row (lt_of_not_ge ok) he
  have bad := (mem_filter.mp hfail).2
  have good : lev (write 0 W s) (T i) ≤ b i :=
    le_of_not_gt fun h => hgood (mem_filter.mpr ⟨mem_univ _, h⟩)
  have miss : ¬ traceKeys P 0 s ∩ view P r W A (T i) ⊆ traceKeys P 0 y := by
    intro keys
    exact bad.not_ge (preserves_budget P r W A (T i) (alphabet i) (hc i) s y
      hs hopt hlen hy.1 hp keys (b i) (bounds i) good)
  obtain ⟨a, ha, hm⟩ := not_subset.mp miss
  obtain ⟨ha, hview⟩ := mem_inter.mp ha
  refine .inr ⟨a, ?_, ha, fun haj => hm (hy.2.2 haj)⟩
  rw [advice, tr]
  exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hview, hm⟩⟩

end EditRadius
