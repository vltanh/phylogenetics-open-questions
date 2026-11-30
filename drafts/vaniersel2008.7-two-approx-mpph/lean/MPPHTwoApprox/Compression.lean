import MPPHTwoApprox.Defs

/-! Coordinate reduction acts on actual Boolean haplotypes and their ternary
mixtures. Expansion preserves cardinality; projection can merge haplotypes.
The exact invariant is existence of a solution of size at most a given budget,
not a bijection between all unreduced and reduced solutions. -/

namespace MPPHTwoApprox

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

@[simp] theorem flipBit_involutive (e b : Bool) :
    flipBit e (flipBit e b) = b := by
  cases e <;> cases b <;> rfl

theorem flipBit_injective (e : Bool) : Function.Injective (flipBit e) := by
  intro a b h
  have hh := congrArg (flipBit e) h
  simpa only [flipBit_involutive] using hh

@[simp] theorem flipState_involutive (e : Bool) (s : Option Bool) :
    flipState e (flipState e s) = s := by
  cases s with
  | none => rfl
  | some b => cases e <;> cases b <;> rfl

theorem mixBit_flip (e a b : Bool) :
    mixBit (flipBit e a) (flipBit e b) = flipState e (mixBit a b) := by
  cases e <;> cases a <;> cases b <;> rfl

theorem mix_expand {ι κ : Type*} (spec : ι → ColSpec κ)
    (a b : Haplotype κ) :
    mix (expandH spec a) (expandH spec b) = expandG spec (mix a b) := by
  funext i
  cases hs : spec i with
  | inl c => cases c <;> simp [mix, expandH, expandG, hs, mixBit]
  | inr p =>
      rcases p with ⟨k, e⟩
      simpa only [mix, expandH, expandG, hs] using mixBit_flip e (a k) (b k)

theorem mix_project {ι κ : Type*} (rep : κ → ι) (twist : κ → Bool)
    (a b : Haplotype ι) :
    mix (projectH rep twist a) (projectH rep twist b) =
      projectG rep twist (mix a b) := by
  funext k
  exact mixBit_flip (twist k) (a (rep k)) (b (rep k))

theorem compatible_expand {ι κ : Type*} (spec : ι → ColSpec κ)
    {H : Finset (Haplotype κ)} (hH : Compatible H) :
    Compatible (H.image (expandH spec)) := by
  classical
  intro i j hfour
  cases hi : spec i with
  | inl c =>
      obtain ⟨h, hh, hbit, _⟩ := hfour (!c) false
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hh
      cases c <;> simp [expandH, hi] at hbit
  | inr p =>
      rcases p with ⟨k, e⟩
      cases hj : spec j with
      | inl c =>
          obtain ⟨h, hh, _, hbit⟩ := hfour false (!c)
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hh
          cases c <;> simp [expandH, hj] at hbit
      | inr p =>
          rcases p with ⟨l, f⟩
          apply hH k l
          intro a b
          obtain ⟨h, hh, hk, hl⟩ := hfour (flipBit e a) (flipBit f b)
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
          refine ⟨x, hx, ?_, ?_⟩
          · apply flipBit_injective e
            simpa only [expandH, hi] using hk
          · apply flipBit_injective f
            simpa only [expandH, hj] using hl

theorem compatible_project {ι κ : Type*} (rep : κ → ι) (twist : κ → Bool)
    {H : Finset (Haplotype ι)} (hH : Compatible H) :
    Compatible (H.image (projectH rep twist)) := by
  classical
  intro i j hfour
  apply hH (rep i) (rep j)
  intro a b
  obtain ⟨h, hh, hi, hj⟩ := hfour (flipBit (twist i) a) (flipBit (twist j) b)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
  refine ⟨x, hx, ?_, ?_⟩
  · exact flipBit_injective (twist i) hi
  · exact flipBit_injective (twist j) hj

variable {ι κ : Type*} {G : Finset (Genotype ι)} {R : Finset (Genotype κ)}
variable {spec : ι → ColSpec κ} {rep : κ → ι} {twist : κ → Bool}

theorem project_expand_h (c : ColumnReduction G R spec rep twist)
    (h : Haplotype κ) : projectH rep twist (expandH spec h) = h := by
  funext k
  simp [projectH, expandH, c.rep_spec k]

theorem project_expand_g (c : ColumnReduction G R spec rep twist)
    (g : Genotype κ) : projectG rep twist (expandG spec g) = g := by
  funext k
  simp [projectG, expandG, c.rep_spec k]

theorem expand_h_injective (c : ColumnReduction G R spec rep twist) :
    Function.Injective (expandH spec) := by
  intro a b hab
  have hh := congrArg (projectH rep twist) hab
  simpa only [project_expand_h c] using hh

theorem expand_g_injective (c : ColumnReduction G R spec rep twist) :
    Function.Injective (expandG spec) := by
  intro a b hab
  have hh := congrArg (projectG rep twist) hab
  simpa only [project_expand_g c] using hh

theorem card_expand (c : ColumnReduction G R spec rep twist)
    (H : Finset (Haplotype κ)) : (H.image (expandH spec)).card = H.card := by
  classical
  exact Finset.card_image_of_injective H (expand_h_injective c)

theorem card_project_le (rep : κ → ι) (twist : κ → Bool)
    (H : Finset (Haplotype ι)) : (H.image (projectH rep twist)).card ≤ H.card := by
  classical
  exact Finset.card_image_le

theorem resolves_expand (c : ColumnReduction G R spec rep twist)
    {H : Finset (Haplotype κ)} (hH : Resolves R H) :
    Resolves G (H.image (expandH spec)) := by
  classical
  intro g hg
  have hr : projectG rep twist g ∈ R := by
    rw [c.image_eq]
    exact Finset.mem_image.mpr ⟨g, hg, rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hH _ hr
  refine ⟨expandH spec a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
    expandH spec b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, ?_⟩
  rw [mix_expand, hab, c.reconstruct g hg]

theorem resolves_project (c : ColumnReduction G R spec rep twist)
    {H : Finset (Haplotype ι)} (hH : Resolves G H) :
    Resolves R (H.image (projectH rep twist)) := by
  classical
  intro g hg
  rw [c.image_eq] at hg
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨a, ha, b, hb, hab⟩ := hH _ hx
  refine ⟨projectH rep twist a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
    projectH rep twist b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, ?_⟩
  rw [mix_project, hab]

theorem valid_expand (c : ColumnReduction G R spec rep twist)
    {H : Finset (Haplotype κ)} (hH : Valid R H) :
    Valid G (H.image (expandH spec)) :=
  ⟨compatible_expand spec hH.1, resolves_expand c hH.2⟩

theorem valid_project (c : ColumnReduction G R spec rep twist)
    {H : Finset (Haplotype ι)} (hH : Valid G H) :
    Valid R (H.image (projectH rep twist)) :=
  ⟨compatible_project rep twist hH.1, resolves_project c hH.2⟩

/-- The set of feasible budgets is unchanged, which in particular preserves
the optimum. This statement also covers empty data and zero-coordinate data. -/
theorem reduction_budget_iff (c : ColumnReduction G R spec rep twist) (h : ℕ) :
    (∃ H : Finset (Haplotype ι), Valid G H ∧ H.card ≤ h) ↔
      (∃ H : Finset (Haplotype κ), Valid R H ∧ H.card ≤ h) := by
  constructor
  · rintro ⟨H, hH, hh⟩
    exact ⟨H.image (projectH rep twist), valid_project c hH,
      (card_project_le rep twist H).trans hh⟩
  · rintro ⟨H, hH, hh⟩
    refine ⟨H.image (expandH spec), valid_expand c hH, ?_⟩
    simpa only [card_expand c] using hh

/-- Every distinct genotype is the mixture of an actual ordered haplotype
pair. Counting ordered pairs suffices for the cubic decision kernel. -/
theorem genotype_card_le_square {H : Finset (Haplotype ι)}
    (hH : Resolves G H) : G.card ≤ H.card ^ 2 := by
  classical
  have hs : G ⊆ (H.product H).image (fun p => mix p.1 p.2) := by
    intro g hg
    obtain ⟨a, ha, b, hb, hab⟩ := hH g hg
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
  calc
    G.card ≤ ((H.product H).image (fun p => mix p.1 p.2)).card :=
      Finset.card_le_card hs
    _ ≤ (H.product H).card := Finset.card_image_le
    _ = H.card ^ 2 := by rw [Finset.card_product, pow_two]

end
end MPPHTwoApprox
