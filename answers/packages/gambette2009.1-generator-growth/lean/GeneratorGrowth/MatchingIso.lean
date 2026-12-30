module

public import GeneratorGrowth.Caterpillars

@[expose] public section
noncomputable section

namespace GeneratorGrowth
attribute [local instance] Classical.propDecidable
open Finset

def sideFlip (flip side : Bool) : Bool := if side then !flip else flip

theorem matching_iso_root {q : ℕ} (π σ : Equiv.Perm (Fin (q + 2)))
    (e : Equiv.Perm (Node q)) (he : ∀ u v, matching π u v = matching σ (e u) (e v)) :
    e .root = .root := by
  apply root_unique (matching_root_pattern σ)
  rw [← (iso_degrees e he .root).1]
  exact (matching_root_degrees π).1

theorem matching_iso_stem {q : ℕ} (π σ : Equiv.Perm (Fin (q + 2)))
    (e : Equiv.Perm (Node q)) (he : ∀ u v, matching π u v = matching σ (e u) (e v))
    (side : Bool) (i : Fin (q + 1)) :
    ∃ s j, e (.stem side i) = .stem s j := by
  have hd := iso_degrees e he (.stem side i)
  have hs := matching_stem_degrees π side i
  cases hv : e (.stem side i) with
  | root =>
    rw [hv] at hd
    have ht := matching_root_degrees σ
    omega
  | stem s j => exact ⟨s, j, rfl⟩
  | sink j =>
    rw [hv] at hd
    have ht := matching_sink_degrees σ j
    omega

theorem matching_iso_sink {q : ℕ} (π σ : Equiv.Perm (Fin (q + 2)))
    (e : Equiv.Perm (Node q)) (he : ∀ u v, matching π u v = matching σ (e u) (e v))
    (i : Fin (q + 2)) : ∃ j, e (.sink i) = .sink j := by
  have hd := iso_degrees e he (.sink i)
  have hs := matching_sink_degrees π i
  cases hv : e (.sink i) with
  | root =>
    rw [hv] at hd
    have ht := matching_root_degrees σ
    omega
  | stem s j =>
    rw [hv] at hd
    have ht := matching_stem_degrees σ s j
    omega
  | sink j => exact ⟨j, rfl⟩

theorem match_preserved {q : ℕ} (π σ : Equiv.Perm (Fin (q + 2)))
    (e : Equiv.Perm (Node q)) (he : ∀ u v, matching π u v = matching σ (e u) (e v))
    {u v : Node q} (huv : MatchEdge π u v) : MatchEdge σ (e u) (e v) := by
  apply (matching_edge_iff σ _ _).mp
  change 0 < (matching σ (e u) (e v)).val
  rw [← he]
  exact (matching_edge_iff π _ _).mpr huv

/-- An unlabelled graph isomorphism can only preserve or swap the two whole stems. -/
theorem matching_iso_stems {q : ℕ} (π σ : Equiv.Perm (Fin (q + 2)))
    (e : Equiv.Perm (Node q)) (he : ∀ u v, matching π u v = matching σ (e u) (e v)) :
    ∃ flip : Bool, ∀ side i, e (.stem side i) = .stem (sideFlip flip side) i := by
  have hr := matching_iso_root π σ e he
  have hzero (side : Bool) : ∃ s, e (.stem side 0) = .stem s 0 := by
    obtain ⟨s, j, hj⟩ := matching_iso_stem π σ e he side 0
    have h := match_preserved π σ e he (u := .root) (v := .stem side 0) rfl
    rw [hr, hj] at h
    have hj0 : j = 0 := Fin.ext h
    exact ⟨s, by simpa only [hj0] using hj⟩
  obtain ⟨flip, hleft⟩ := hzero false
  obtain ⟨s, hright⟩ := hzero true
  have hs : s ≠ flip := by
    intro h
    have hn : e (.stem true 0) = e (.stem false 0) := by rw [hright, hleft, h]
    have hc := e.injective hn
    simp at hc
  have hs' : s = !flip := by cases s <;> cases flip <;> simp_all
  have hbase (side : Bool) : e (.stem side 0) = .stem (sideFlip flip side) 0 := by
    cases side
    · simpa [sideFlip] using hleft
    · simpa [sideFlip, hs'] using hright
  refine ⟨flip, ?_⟩
  intro side i
  have hind : ∀ d, ∀ j : Fin (q + 1), j.val = d →
      e (.stem side j) = .stem (sideFlip flip side) j := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hj0 : j = 0 := Fin.ext hj
      simpa only [hj0] using hbase side
    | succ d ih =>
      intro j hj
      let p : Fin (q + 1) := ⟨d, by have := j.isLt; omega⟩
      obtain ⟨s, l, hl⟩ := matching_iso_stem π σ e he side j
      have hedge : MatchEdge π (.stem side p) (.stem side j) := ⟨rfl, hj⟩
      have h := match_preserved π σ e he hedge
      rw [ih p rfl, hl] at h
      change sideFlip flip side = s ∧ l.val = p.val + 1 at h
      have hlj : l = j := by apply Fin.ext; dsimp [p] at h; omega
      simpa only [← h.1, hlj] using hl
  exact hind i.val i rfl

theorem matching_iso_sink_perm {q : ℕ} (π σ : Equiv.Perm (Fin (q + 2)))
    (e : Equiv.Perm (Node q)) (he : ∀ u v, matching π u v = matching σ (e u) (e v)) :
    ∃ τ : Equiv.Perm (Fin (q + 2)), ∀ i, e (.sink i) = .sink (τ i) := by
  classical
  choose f hf using matching_iso_sink π σ e he
  have hi : Function.Injective f := by
    intro i j hij
    have hnodes : e (.sink i) = e (.sink j) := by rw [hf i, hf j, hij]
    exact Node.sink.inj (e.injective hnodes)
  let τ : Equiv.Perm (Fin (q + 2)) := Equiv.ofBijective f
    ⟨hi, Finite.surjective_of_injective hi⟩
  exact ⟨τ, hf⟩

/-- A caterpillar has only the terminal-cherry interchange as a nontrivial leaf symmetry. -/
theorem attachment_symmetries {q : ℕ} (ρ : Equiv.Perm (Fin (q + 2)))
    (h : ∀ i, attach (ρ i) = attach i) :
    ∃ b : Bool, ρ = endpointFlip q b := by
  let a : Fin (q + 2) := ⟨q, by omega⟩
  let b : Fin (q + 2) := ⟨q + 1, by omega⟩
  have hab : a ≠ b := by intro he; have := congrArg Fin.val he; dsimp [a, b] at this; omega
  have small (i : Fin (q + 2)) (hi : i.val < q) : ρ i = i := by
    have hh := congrArg Fin.val (h i)
    dsimp [attach] at hh
    apply Fin.ext
    omega
  have endmem (i : Fin (q + 2)) (hi : q ≤ i.val) : ρ i = a ∨ ρ i = b := by
    have hh := congrArg Fin.val (h i)
    dsimp [attach] at hh
    have hr := (ρ i).isLt
    have hv : (ρ i).val = q ∨ (ρ i).val = q + 1 := by omega
    rcases hv with hv | hv
    · exact Or.inl (Fin.ext hv)
    · exact Or.inr (Fin.ext hv)
  have classify (i : Fin (q + 2)) : i.val < q ∨ i = a ∨ i = b := by
    have hi := i.isLt
    by_cases hs : i.val < q
    · exact Or.inl hs
    · have hv : i.val = q ∨ i.val = q + 1 := by omega
      exact Or.inr (hv.imp Fin.ext Fin.ext)
  rcases endmem a (by rfl) with ha | ha
  · have hb : ρ b = b := by
      rcases endmem b (by dsimp [b]; omega) with hb | hb
      · exact False.elim (hab (ρ.injective (ha.trans hb.symm)))
      · exact hb
    refine ⟨false, ?_⟩
    apply Equiv.ext
    intro i
    rcases classify i with hi | hi | hi
    · simpa [endpointFlip] using small i hi
    · subst i; simpa [endpointFlip] using ha
    · subst i; simpa [endpointFlip] using hb
  · have hb : ρ b = a := by
      rcases endmem b (by dsimp [b]; omega) with hb | hb
      · exact hb
      · exact False.elim (hab (ρ.injective (ha.trans hb.symm)))
    refine ⟨true, ?_⟩
    apply Equiv.ext
    intro i
    rcases classify i with hi | hi | hi
    · have hia : i ≠ a := by intro he; subst i; dsimp [a] at hi; omega
      have hib : i ≠ b := by intro he; subst i; dsimp [b] at hi; omega
      simpa [endpointFlip, Equiv.swap_apply_def, a, b, hia, hib,
        Ne.symm hia, Ne.symm hib] using small i hi
    · subst i
      simpa [endpointFlip, a, b, Equiv.swap_apply_def, hab] using ha
    · subst i
      simpa [endpointFlip, a, b, Equiv.swap_apply_def, hab, Ne.symm hab] using hb

theorem endpointFlip_symm (q : ℕ) (b : Bool) :
    (endpointFlip q b).symm = endpointFlip q b := by
  cases b <;> simp [endpointFlip]

theorem endpointFlip_twice (q : ℕ) (b : Bool) (x : Fin (q + 2)) :
    endpointFlip q b (endpointFlip q b x) = x := by
  cases b <;> simp [endpointFlip]

theorem same_side_variant {q : ℕ} (π σ τ : Equiv.Perm (Fin (q + 2)))
    (h₁ : ∀ i, attach (τ i) = attach i)
    (h₂ : ∀ i, attach (σ (τ i)) = attach (π i)) : σ ∈ variants π := by
  obtain ⟨b, hb⟩ := attachment_symmetries τ h₁
  let ρ := π.symm.trans (τ.trans σ)
  have hρ : ∀ x, attach (ρ x) = attach x := by
    intro x
    simpa [ρ] using h₂ (π.symm x)
  obtain ⟨c, hc⟩ := attachment_symmetries ρ hρ
  refine mem_image.mpr ⟨(false, c, b), mem_univ _, ?_⟩
  apply Equiv.ext
  intro x
  have hv := congrArg (fun E : Equiv.Perm (Fin (q + 2)) => E (π (τ.symm x))) hc
  simp only [ρ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at hv
  have hsym : τ.symm = endpointFlip q b := by rw [hb, endpointFlip_symm]
  change endpointFlip q c (π (endpointFlip q b x)) = σ x
  simpa only [hsym] using hv.symm

theorem swapped_side_variant {q : ℕ} (π σ τ : Equiv.Perm (Fin (q + 2)))
    (h₁ : ∀ i, attach (τ i) = attach (π i))
    (h₂ : ∀ i, attach (σ (τ i)) = attach i) : σ ∈ variants π := by
  let ρ := π.symm.trans τ
  have hρ : ∀ x, attach (ρ x) = attach x := by
    intro x
    simpa [ρ] using h₁ (π.symm x)
  obtain ⟨b, hb⟩ := attachment_symmetries ρ hρ
  obtain ⟨c, hc⟩ := attachment_symmetries (τ.trans σ) h₂
  have ht (i : Fin (q + 2)) : τ i = endpointFlip q b (π i) := by
    have hv := congrArg (fun E : Equiv.Perm (Fin (q + 2)) => E (π i)) hb
    simpa [ρ] using hv
  have hinv (x : Fin (q + 2)) : τ.symm x = π.symm (endpointFlip q b x) := by
    have h := congrArg (endpointFlip q b) (ht (τ.symm x))
    simp only [Equiv.apply_symm_apply, endpointFlip_twice] at h
    have h' := congrArg π.symm h
    simpa only [Equiv.symm_apply_apply] using h'.symm
  refine mem_image.mpr ⟨(true, c, b), mem_univ _, ?_⟩
  apply Equiv.ext
  intro x
  have hv := congrArg (fun E : Equiv.Perm (Fin (q + 2)) => E (τ.symm x)) hc
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at hv
  change endpointFlip q c (π.symm (endpointFlip q b x)) = σ x
  simpa only [hinv] using hv.symm

/-- Every isomorphism collision is among eight explicit matching permutations. -/
theorem matching_iso_variants {q : ℕ} (π σ : Equiv.Perm (Fin (q + 2)))
    (h : GraphIso (matching π) (matching σ)) : σ ∈ variants π := by
  obtain ⟨e, he⟩ := h
  obtain ⟨flip, hstem⟩ := matching_iso_stems π σ e he
  obtain ⟨τ, hsink⟩ := matching_iso_sink_perm π σ e he
  have hl (i : Fin (q + 2)) :
      MatchEdge σ (.stem (sideFlip flip false) (attach i)) (.sink (τ i)) := by
    have hh := match_preserved π σ e he (u := .stem false (attach i)) (v := .sink i) rfl
    simpa only [hstem, hsink] using hh
  have hr (i : Fin (q + 2)) :
      MatchEdge σ (.stem (sideFlip flip true) (attach (π i))) (.sink (τ i)) := by
    have hh := match_preserved π σ e he (u := .stem true (attach (π i))) (v := .sink i) rfl
    simpa only [hstem, hsink] using hh
  cases flip with
  | false =>
    apply same_side_variant π σ τ
    · intro i
      symm
      simpa [sideFlip, MatchEdge] using hl i
    · intro i
      symm
      simpa [sideFlip, MatchEdge] using hr i
  | true =>
    apply swapped_side_variant π σ τ
    · intro i
      symm
      simpa [sideFlip, MatchEdge] using hr i
    · intro i
      symm
      simpa [sideFlip, MatchEdge] using hl i

theorem variants_card {q : ℕ} (π : Equiv.Perm (Fin (q + 2))) : (variants π).card ≤ 8 := by
  classical
  have h := card_image_le (s := (univ : Finset (Bool × Bool × Bool)))
    (f := fun choice => (endpointFlip q choice.2.2).trans
      ((if choice.1 then π.symm else π).trans (endpointFlip q choice.2.1)))
  simpa only [variants, card_univ, Fintype.card_prod, Fintype.card_bool] using h

end GeneratorGrowth
