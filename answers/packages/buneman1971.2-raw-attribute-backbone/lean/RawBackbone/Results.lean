module
public import RawBackbone.Defs
public section
namespace RawBackbone

theorem optimal_display {T : Type*} (showing : T → Finset ℕ)
    (feasible : Finset ℕ → Prop) (score : Finset ℕ → ℕ)
    (sound : ∀ t, feasible (showing t))
    (exact_tree : ∀ I, feasible I → ∃ t, showing t = I) (tree : T) :
    Optimal (fun _ : T => True) (fun t => score (showing t)) tree ↔
      Optimal feasible score (showing tree) := by
  constructor
  · intro h
    refine ⟨sound tree, ?_⟩
    intro I good
    obtain ⟨t, rfl⟩ := exact_tree I good
    exact h.2 t trivial
  · exact fun h => ⟨trivial, fun t _ => h.2 (showing t) (sound t)⟩

theorem residual_extrema (r : ℕ → ℕ → Prop) (s t : ℕ)
    (refl : ∀ u, r u u) (trans : ∀ {i j k}, r i j → r j k → r i k)
    (separated : ¬r s t) :
    Cut r s t (low r s) ∧ Cut r s t (high r t) ∧
      ∀ C, Cut r s t C → low r s ⊆ C ∧ C ⊆ high r t := by
  refine ⟨⟨refl s, separated, ?_⟩, ⟨separated, ?_, ?_⟩, ?_⟩
  · intro u hu v hv
    exact trans hu hv
  · exact fun hn => hn (refl t)
  · intro u hu v hv ht
    exact hu (trans hv ht)
  · rintro C ⟨hs, ht, closed⟩
    exact ⟨fun v hv => closed s hs v hv, fun v hv hvt => ht (closed v hv t hvt)⟩

theorem always_picked (r : ℕ → ℕ → Prop) (s t : ℕ)
    (refl : ∀ u, r u u) (trans : ∀ {i j k}, r i j → r j k → r i k)
    (separated : ¬r s t) (L : Set ℕ) (v : ℕ) :
    (∀ C, Cut r s t C → picked L C v) ↔
      (v ∈ L ∧ r s v) ∨ (v ∉ L ∧ r v t) := by
  classical
  obtain ⟨lo, hi, bounds⟩ := residual_extrema r s t refl trans separated
  by_cases hv : v ∈ L
  · simp [picked, hv]
    exact ⟨fun h => h _ lo, fun h C ok => (bounds C ok).1 h⟩
  · simp [picked, hv]
    constructor
    · intro h
      by_contra nope
      exact h _ hi nope
    · intro h C ok hm
      exact (bounds C ok).2 hm h

theorem sometimes_picked (r : ℕ → ℕ → Prop) (s t : ℕ)
    (refl : ∀ u, r u u) (trans : ∀ {i j k}, r i j → r j k → r i k)
    (separated : ¬r s t) (L : Set ℕ) (v : ℕ) :
    (∃ C, Cut r s t C ∧ picked L C v) ↔
      (v ∈ L ∧ ¬r v t) ∨ (v ∉ L ∧ ¬r s v) := by
  classical
  obtain ⟨lo, hi, bounds⟩ := residual_extrema r s t refl trans separated
  by_cases hv : v ∈ L
  · simp [picked, hv]
    exact ⟨fun ⟨C, ok, hm⟩ => (bounds C ok).2 hm, fun h => ⟨_, hi, h⟩⟩
  · simp [picked, hv]
    exact ⟨fun ⟨C, ok, hm⟩ h => hm ((bounds C ok).1 h), fun h => ⟨_, lo, h⟩⟩

theorem branch_status {B F : Type*} (win : B → Prop) (localOpt : B → F → Prop)
    (globalOpt choose : F → Prop)
    (decomp : ∀ f, globalOpt f ↔ ∃ b, win b ∧ localOpt b f) :
    ((∀ f, globalOpt f → choose f) ↔ ∀ b, win b → ∀ f, localOpt b f → choose f) ∧
    ((∃ f, globalOpt f ∧ choose f) ↔ ∃ b, win b ∧ ∃ f, localOpt b f ∧ choose f) := by
  constructor
  · constructor
    · exact fun h b hb f hf => h f ((decomp f).2 ⟨b, hb, hf⟩)
    · intro h f hf
      obtain ⟨b, hb, hloc⟩ := (decomp f).1 hf
      exact h b hb f hloc
  · constructor
    · rintro ⟨f, hf, chosen⟩
      obtain ⟨b, hb, hloc⟩ := (decomp f).1 hf
      exact ⟨b, hb, f, hloc, chosen⟩
    · rintro ⟨b, hb, f, hloc, chosen⟩
      exact ⟨f, (decomp f).2 ⟨b, hb, hloc⟩, chosen⟩

theorem graph_patterns (bad : ℕ → ℕ → Prop) (symm : ∀ a b, bad a b → bad b a)
    (u v : ℕ) (different : u ≠ v) : fourPatterns bad u v ↔ bad u v := by
  constructor
  · rintro ⟨⟨row, hu, hv⟩, _⟩
    cases row with
    | anchor => exact False.elim hu
    | personal k => exact False.elim (different (hu.trans hv.symm))
    | both a b =>
      obtain ⟨hab, h₁⟩ := hu
      obtain ⟨_, h₂⟩ := hv
      rcases h₁ with h | h <;> rcases h₂ with j | j
      · exact False.elim (different (h.trans j.symm))
      · simpa [h, j] using hab
      · simpa [h, j] using symm a b hab
      · exact False.elim (different (h.trans j.symm))
  · intro h
    refine ⟨⟨.both u v, ⟨h, Or.inl rfl⟩, ⟨h, Or.inr rfl⟩⟩,
      ⟨.personal u, rfl, Ne.symm different⟩, ⟨.personal v, different, rfl⟩, ?_⟩
    exact ⟨.anchor, id, id⟩

theorem gap_stability (bestIn bestOut newIn newOut budget : ℤ)
    (drift : bestIn - bestOut - (newIn - newOut) ≤ budget)
    (small : budget < bestIn - bestOut) : newOut < newIn := by
  omega

end RawBackbone
