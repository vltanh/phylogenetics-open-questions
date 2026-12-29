module

public import HaplotypeCuts.MixedDefs
public import HaplotypeCuts.Greedy
public import HaplotypeCuts.Parity

@[expose] public section

namespace HaplotypeCuts

open Finset

theorem mixed_arithmetic {q t n c z p u r s ℓ : ℕ}
    (hq : q ≤ t + (n - c) + z) (hc : c ≤ n) (hz : z + p ≤ 2 * c)
    (hp : 2 * p + u = c) (hu : 2 * u ≤ s)
    (h₁ : 2 * n ≤ (ℓ + 1) * (r - 1)) (h₂ : 2 * c ≤ (ℓ + 1) * s)
    (hr : t + s = r) (pos : 0 < r) (two : 2 ≤ ℓ) :
    4 * q + (ℓ - 2) * t + 2 * (ℓ + 1) ≤ (3 * ℓ + 4) * r := by
  have h₃ : 2 * n + (ℓ + 1) ≤ (ℓ + 1) * r := by
    apply le_trans (Nat.add_le_add_right h₁ _)
    rw [← Nat.mul_succ, show (r - 1).succ = r by omega]
  have calc₁ : 4 * q ≤ 4 * t + 4 * n + 2 * c + 2 * u := by omega
  have eq : (ℓ - 2) * t + 4 * t + (ℓ + 1) * s + s + 2 * ((ℓ + 1) * r) =
      (3 * ℓ + 4) * r := by
    obtain ⟨k, he⟩ := Nat.exists_eq_add_of_le two
    rw [he, ← hr, Nat.add_sub_cancel_left]
    ring
  omega

variable {J E : Type*} [Fintype J] [Fintype E] {g : E → Genotype J}
  {S U : Finset E} {H : Vertices J} {ℓ : ℕ}

omit [Fintype J] in
theorem fixed_pair {f : Genotype J} {a b : Haplotype J} (h : ¬ ∃ j, f j = 2)
    (res : blend a b = f) : a = firstHaplotype f := by
  funext i
  have ne : f i ≠ 2 := fun he => h ⟨i, he⟩
  have ab : a i = b i := by
    by_contra hn
    exact ne (res ▸ (blend_two_iff _ _ i).mpr hn)
  have he : f i = fixed (a i) := res ▸ fixed_iff.mpr ⟨rfl, ab.symm⟩
  simp only [firstHaplotype, he]
  cases a i <;> decide

theorem competitor_splits (comp : ∀ e, ∃ a ∈ H, ∃ b ∈ H, blend a b = g e) :
    fixedRows g ⊆ H ∧ ∀ e ∈ residualRows g,
      ∃ a ∈ H \ fixedRows g, ∃ b ∈ H \ fixedRows g, blend a b = g e := by
  constructor
  · intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    obtain ⟨a, ha, b, _, h⟩ := comp e
    rw [← fixed_pair (mem_filter.mp he).2 h]
    exact ha
  intro e he
  obtain ⟨a, ha, b, hb, h⟩ := comp e
  have avoid (u v : Haplotype J) (huv : blend u v = g e) : u ∉ fixedRows g := by
    intro hu
    apply (mem_filter.mp he).2
    exact ⟨u, mem_filter.mpr ⟨hu, by rw [mate_unique huv]; exact huv⟩⟩
  exact ⟨a, mem_sdiff.mpr ⟨ha, avoid a b h⟩, b,
    mem_sdiff.mpr ⟨hb, avoid b a ((blend_symm b a).trans h)⟩, h⟩

theorem sub_bounds (hg : Function.Injective g) (bound : ColumnBound g ℓ)
    (sub : S ⊆ polymorphic g) (comp : ∀ e ∈ S, ∃ a ∈ H, ∃ b ∈ H, blend a b = g e)
    (us : U ⊆ S) (ind : ∀ e ∈ U, ∀ f ∈ U, e ≠ f → ¬ RowCompatible (g e) (g f)) :
    2 * S.card ≤ (ℓ + 1) * (H.card - 1) ∧ 2 * U.card ≤ H.card := by
  have res' : ∀ e : S, ∃ u v : H, blend u.val v.val = g e.val := by
    intro e
    obtain ⟨u, hu, v, hv, h⟩ := comp e.val e.property
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, h⟩
  choose a b h using res'
  let f := fun e : S => g e.val
  have res : Resolves f Subtype.val a b := h
  have nt : Nontrivial f := fun e => (mem_filter.mp (sub e.property)).2
  have fi : Function.Injective f := fun _ _ eq => Subtype.ext (hg eq)
  have cb : ColumnBound f ℓ := by
    intro j
    apply le_trans _ (bound j)
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
  constructor
  · by_cases ne : S.Nonempty
    · obtain ⟨e, he⟩ := ne
      let : Nonempty H := ⟨a ⟨e, he⟩⟩
      simpa using general_lbsha res nt fi Subtype.val_injective cb
    rw [not_nonempty_iff_eq_empty.mp ne]
    simp
  have hi := incompatible_rows_lower_bound res nt (fun e : U => ⟨e.val, us e.property⟩)
    (fun e f hn => ind _ e.property _ f.property (fun he => hn (Subtype.ext he)))
  simpa using hi

variable [LinearOrder E]

/-- `thm:mixed` Fixed rows and residual matching resolve the whole matrix. -/
theorem mixed_resolves (pick : Pick (Haplotype J)) (g : E → Genotype J) :
    ∀ e, ∃ a ∈ mixed pick g, ∃ b ∈ mixed pick g, blend a b = g e := by
  intro e
  let T := fixedRows g
  let C := residualRows g
  have forced : T ⊆ mixed pick g := fun _ hx => mem_union_left _ (mem_union_left _ hx)
  by_cases h : ∃ j, g e j = 2
  · by_cases he : e ∈ C
    · obtain ⟨u, hu, v, hv, h⟩ := (greedy_correct g C).1 e he
      exact ⟨u, mem_union_right _ hu, v, mem_union_right _ hv, h⟩
    have hn : e ∈ polymorphic g := mem_filter.mpr ⟨mem_univ _, h⟩
    have ok : (usable T (g e)).Nonempty := by
      by_contra hem
      exact he (mem_filter.mpr ⟨hn, hem⟩)
    obtain ⟨hT, res⟩ := mem_filter.mp (pick (usable T (g e)) ok).property
    have hp : extra pick T (g e) ∈ mixed pick g :=
      mem_union_left _ (mem_union_right _ (mem_image_of_mem
        (fun x => extra pick T (g x)) (mem_sdiff.mpr ⟨hn, he⟩)))
    exact ⟨_, forced hT, _, hp, by rw [extra, dite_eq_left ok]; exact res⟩
  have hp := forced (mem_image_of_mem (fun x => firstHaplotype (g x))
    (mem_filter.mpr ⟨mem_univ e, h⟩))
  have res := firstHaplotype_resolves (g e)
  have eq := fixed_pair h ((blend_symm _ _).trans res)
  rw [eq] at res
  exact ⟨_, hp, _, hp, res⟩

theorem mixed_size (pick : Pick (Haplotype J)) (g : E → Genotype J) :
    (mixed pick g).card ≤ (fixedRows g).card +
      ((polymorphic g).card - (residualRows g).card) + (greedy g (residualRows g)).haplotypes.card := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add_right
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  exact card_image_le.trans (card_sdiff_of_subset (filter_subset ..)).le

/-- `thm:mixed` Residual density yields an explicit additive saving. -/
theorem mixed_bound (pick : Pick (Haplotype J)) (hg : Function.Injective g)
    (bound : ColumnBound g ℓ) (two : 2 ≤ ℓ) (pos : H.Nonempty)
    (comp : ∀ e, ∃ a ∈ H, ∃ b ∈ H, blend a b = g e) :
    4 * (mixed pick g).card + (ℓ - 2) * (fixedRows g).card + 2 * (ℓ + 1) ≤
      (3 * ℓ + 4) * H.card := by
  let C := residualRows g
  have sub : C ⊆ polymorphic g := filter_subset ..
  obtain ⟨forced, far⟩ := competitor_splits comp
  obtain ⟨_, us, ind, pairs, size⟩ := greedy_correct g C
  obtain ⟨h₁, _⟩ := sub_bounds hg bound Subset.rfl (fun e _ => comp e)
    (us.trans sub) ind
  obtain ⟨h₂, hu⟩ := sub_bounds hg bound sub far us ind
  have hr := card_sdiff_add_card_eq_card forced
  exact mixed_arithmetic (mixed_size pick g) (card_le_card sub) size pairs hu h₁
    (h₂.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))) ((Nat.add_comm ..).trans hr)
    (card_pos.mpr pos) two

/-- `thm:mixed` The strict factor includes trivial rows. -/
theorem mixed_approximation (pick : Pick (Haplotype J)) (hg : Function.Injective g)
    (bound : ColumnBound g ℓ) (two : 2 ≤ ℓ) (pos : H.Nonempty)
    (comp : ∀ e, ∃ a ∈ H, ∃ b ∈ H, blend a b = g e) :
    4 * (mixed pick g).card < (3 * ℓ + 4) * H.card := by
  have h := mixed_bound pick hg bound two pos comp
  omega

end HaplotypeCuts
