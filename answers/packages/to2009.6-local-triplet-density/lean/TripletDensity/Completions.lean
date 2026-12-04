module

public import TripletDensity.Defs
import all TripletDensity.Defs

public noncomputable section
namespace TripletDensity

private theorem mem_holes {X : Taxa} {T : Profile} {c : Taxa}
    (h : c ∈ holes X T) : c ⊆ X ∧ c.card = 3 ∧ c ∉ T.image Prod.fst := by
  simpa [holes, Finset.mem_powersetCard, and_assoc] using h

private theorem mem_completions {X : Taxa} {T S : Profile} :
    S ∈ completions X T ↔ Completion X T S := by
  classical
  unfold completions
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  apply Finset.mem_powerset.mpr
  intro t ht
  obtain ⟨hsub,hcard,hs⟩ := h.1 t ht
  exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub,hcard⟩,hsub hs⟩

private abbrev HoleChoices (X : Taxa) (T : Profile) :=
  (c : {c // c ∈ holes X T}) → {x // x ∈ c.val}

private def extend {X : Taxa} {T : Profile} (choices : HoleChoices X T) : Profile :=
  T ∪ (holes X T).attach.image fun c => (c.val,(choices c).val)

private theorem mem_extend {X : Taxa} {T : Profile} {c : Taxa} {x : ℕ}
    {choices : HoleChoices X T} :
    (c,x) ∈ extend choices ↔ (c,x) ∈ T ∨ ∃ h : c ∈ holes X T, (choices ⟨c,h⟩).val = x := by
  simp only [extend, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨s,hs⟩, he⟩
    have hc := congrArg Prod.fst he
    change s = c at hc
    subst c
    exact ⟨hs,congrArg Prod.snd he⟩
  · rintro ⟨h,rfl⟩
    exact ⟨⟨c,h⟩,rfl⟩

private theorem no_existing {X : Taxa} {T : Profile} {c : Taxa} {x : ℕ}
    (hc : c ∈ holes X T) : (c,x) ∉ T :=
  fun hx => (mem_holes hc).2.2 (Finset.mem_image.mpr ⟨(c,x),hx,rfl⟩)

private theorem extend_completion {X : Taxa} {T : Profile} (hw : WellFormed X T)
    (choices : HoleChoices X T) : Completion X T (extend choices) := by
  refine ⟨?_, Finset.subset_union_left, ?_, ?_⟩
  · rintro ⟨c,x⟩ ht
    rcases mem_extend.mp ht with hT | ⟨hc,he⟩
    · exact hw _ hT
    · exact ⟨(mem_holes hc).1,(mem_holes hc).2.1,he ▸ (choices ⟨c,hc⟩).property⟩
  · intro c hc
    refine ⟨(choices ⟨c,hc⟩).val,mem_extend.mpr (Or.inr ⟨hc,rfl⟩),?_⟩
    intro y hy
    rcases mem_extend.mp hy with hT | ⟨hd,he⟩
    · exact (no_existing hc hT).elim
    · exact he.symm
  · rintro ⟨c,x⟩ ht
    exact (mem_extend.mp ht).imp_right fun ⟨hc,_⟩ => hc

private noncomputable def readChoice {X : Taxa} {T S : Profile}
    (h : Completion X T S) (c : {c // c ∈ holes X T}) : {x // x ∈ c.val} :=
  let ex := (h.2.2.1 c.val c.property).exists
  ⟨ex.choose,(h.1 (c.val,ex.choose) ex.choose_spec).2.2⟩

private theorem readChoice_mem {X : Taxa} {T S : Profile} (h : Completion X T S)
    (c : {c // c ∈ holes X T}) : (c.val,(readChoice h c).val) ∈ S :=
  (h.2.2.1 c.val c.property).exists.choose_spec

private noncomputable def completionEquiv {X : Taxa} {T : Profile} (hw : WellFormed X T) :
    HoleChoices X T ≃ {S // S ∈ completions X T} where
  toFun choices := ⟨extend choices, mem_completions.mpr (extend_completion hw choices)⟩
  invFun S := readChoice (mem_completions.mp S.property)
  left_inv choices := by
    funext c
    apply Subtype.ext
    change (readChoice (extend_completion hw choices) c).val = (choices c).val
    have h := readChoice_mem (extend_completion hw choices) c
    rcases mem_extend.mp h with hT | ⟨hc,he⟩
    · exact (no_existing c.property hT).elim
    · exact he.symm
  right_inv S := by
    apply Subtype.ext
    ext t
    obtain ⟨c,x⟩ := t
    let h := mem_completions.mp S.property
    change (c,x) ∈ extend (readChoice h) ↔ (c,x) ∈ S.val
    rw [mem_extend]
    constructor
    · rintro (hT | ⟨hc,he⟩)
      · exact h.2.1 hT
      · exact he ▸ readChoice_mem h ⟨c,hc⟩
    · intro ht
      rcases h.2.2.2 (c,x) ht with hT | hc
      · exact Or.inl hT
      · exact Or.inr ⟨hc,(h.2.2.1 c hc).unique (readChoice_mem h ⟨c,hc⟩) ht⟩

theorem completion_count (X : Taxa) (T : Profile) (hw : WellFormed X T) :
    (completions X T).card = 3^(holes X T).card := by
  classical
  rw [← Fintype.card_coe, ← Fintype.card_congr (completionEquiv hw), Fintype.card_pi]
  have cardChoice (c : {c // c ∈ holes X T}) : Fintype.card {x // x ∈ c.val} = 3 := by
    rw [Fintype.card_coe]
    exact (mem_holes c.property).2.1
  simp [cardChoice]


/-- Any witness that resolves each missing cell extends to one of the enumerated completions. -/
theorem local_completion_of_cell_coverage (k : Nat) (X : Taxa) (T : Profile)
    (hw : WellFormed X T)
    (hcover : ∀ N : Network, N.legal X → N.levelAtMost k → (∀ t ∈ T, N.displays t) →
      ∀ c ∈ holes X T, ∃ x ∈ c, N.displays (c,x)) :
    Feasible k X T ↔ ∃ S ∈ completions X T, Feasible k X S := by
  constructor
  · rintro ⟨_,N,hlegal,hlevel,hT⟩
    let choices : HoleChoices X T := fun c =>
      let h := hcover N hlegal hlevel hT c.val c.property
      ⟨h.choose,h.choose_spec.1⟩
    have hex := extend_completion hw choices
    refine ⟨extend choices, mem_completions.mpr hex, hex.1,N,hlegal,hlevel,?_⟩
    rintro ⟨c,x⟩ ht
    rcases mem_extend.mp ht with ht | ⟨hc,hx⟩
    · exact hT _ ht
    · have hnew := (hcover N hlegal hlevel hT c hc).choose_spec.2
      change (hcover N hlegal hlevel hT c hc).choose = x at hx
      rwa [← hx]
  · rintro ⟨S,hS,_,N,hlegal,hlevel,hdisplay⟩
    have hex := mem_completions.mp hS
    exact ⟨hw,N,hlegal,hlevel,fun t ht => hdisplay t (hex.2.1 ht)⟩

end TripletDensity
