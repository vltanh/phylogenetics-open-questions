module

public import StarMoments.MinimalRows

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace StarMoments

variable {ι : Type} [Fintype ι] {l : List (ι → ℝ)} {a b c g : ι → ℝ}

theorem blend_coefficients (ha : 0 < pair a g) (hb : pair b g < 0) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ∀ i, blend g a b i = x * a i + y * b i := by
  have hd : 0 < pair a g - pair b g := by linarith
  exact ⟨_,_,div_pos (neg_pos.mpr hb) hd,div_pos ha hd,fun i => by unfold blend; ring⟩

theorem active_blend (ha : a ∈ rows l) (hb : b ∈ rows l)
    (hpa : 0 < pair a g) (hpb : pair b g < 0) :
    active (blend g a b) = active a ∪ active b := by
  obtain ⟨x,y,hx,hy,he⟩ := blend_coefficients hpa hpb
  ext i
  have ha0 := (((rows_spec _).1 _).mp ha).1.1 i
  have hb0 := (((rows_spec _).1 _).mp hb).1.1 i
  rw [Finset.mem_union,active_mem,active_mem,active_mem,he]
  constructor
  · by_contra! h
    obtain ⟨h,h1,h2⟩ := h
    rw [← le_antisymm ha0 h1,← le_antisymm hb0 h2,mul_zero,mul_zero,zero_add] at h
    exact (lt_irrefl _) h
  · rintro (h|h)
    · exact add_pos_of_pos_of_nonneg (mul_pos hx h) (mul_nonneg hy.le hb0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hx.le ha0) (mul_pos hy h)

theorem mixture_unique (ha : a ∈ rows l) (hb : b ∈ rows l) (hc : c ∈ rows l)
    {x y u v : ℝ} (hx : 0 < x) (hu : 0 < u)
    (he : ∀ i, x * a i + y * c i = u * b i + v * c i) : a = b := by
  have ha' := ((rows_spec _).1 _).mp ha
  have hb' := ((rows_spec _).1 _).mp hb
  have hc' := ((rows_spec _).1 _).mp hc
  rcases le_total y v with h|h
  · apply Eq.symm
    apply ha'.2 b hb'.1
    intro i hi
    rw [active_mem] at hi ⊢
    apply pos_of_mul_pos_right _ hx.le
    linarith [he i,mul_pos hu hi,mul_le_mul_of_nonneg_right h (hc'.1.1 i)]
  · apply hb'.2 a ha'.1
    intro i hi
    rw [active_mem] at hi ⊢
    apply pos_of_mul_pos_right _ hu.le
    linarith [he i,mul_pos hx hi,mul_le_mul_of_nonneg_right h (hc'.1.1 i)]

/-- `lem:adjacent` A blend survives exactly when its pair passes the support test. -/
theorem surviving_pair (ha : a ∈ rows l) (hb : b ∈ rows l)
    (hpa : 0 < pair a g) (hpb : pair b g < 0) :
    blend g a b ∈ rows (g :: l) ↔ neighbors l a b := by
  have hr (p) (hp : p ∈ rows l) := (((rows_spec _).1 _).mp hp).1
  have hmem {u v} (hu : u ∈ rows l) (hv : v ∈ rows l)
      (h1 : 0 < pair u g) (h2 : pair v g < 0) :
      balanced (g :: l) (blend g u v) :=
    join_balanced g hr _ (row_cases.mpr (Or.inr ⟨u,hu,h1,v,hv,h2,rfl⟩))
  have hact := active_blend ha hb hpa hpb
  constructor
  · intro hp r hr' hs
    have he := ((rows_spec _).1 _).mp hp
    obtain ⟨x,y,hx,hy,heq⟩ := blend_coefficients hpa hpb
    rcases lt_trichotomy (pair r g) 0 with hn | hz | hpos
    · have hsub : active (blend g a r) ⊆ active (blend g a b) := by
        rw [hact,active_blend ha hr' hpa hn]
        exact Finset.union_subset Finset.subset_union_left hs
      have hb' := he.2 _ (hmem ha hr' hpa hn) hsub
      obtain ⟨u,v,_,hv,hjoin⟩ := blend_coefficients hpa hn
      right
      apply mixture_unique hr' hb ha hv hy
      intro i
      rw [add_comm,← hjoin,hb',heq,add_comm]
    · have hbalanced : balanced (g :: l) r :=
        ⟨(hr r hr').1,(hr r hr').2.1,fun f hf =>
          (List.mem_cons.mp hf).elim (fun e => e.symm ▸ hz) ((hr r hr').2.2 f)⟩
      have h := he.2 r hbalanced (by rwa [hact])
      left
      apply Eq.symm
      apply (((rows_spec _).1 _).mp hr').2 a (hr a ha)
      rw [h,hact]
      exact Finset.subset_union_left
    · have hsub : active (blend g r b) ⊆ active (blend g a b) := by
        rw [hact,active_blend hr' hb hpos hpb]
        exact Finset.union_subset hs Finset.subset_union_right
      have ha' := he.2 _ (hmem hr' hb hpos hpb) hsub
      obtain ⟨u,v,hu,_,hjoin⟩ := blend_coefficients hpos hpb
      left
      apply mixture_unique hr' ha hb hu hx
      intro i
      rw [← hjoin,ha',heq]
  · intro h
    obtain ⟨p,hp,hs⟩ := find_elementary (hmem ha hb hpa hpb)
    have hp' := ((rows_spec _).1 _).mpr hp
    have hp'' : p ∈ joinRows g (rows l) := (Finset.mem_filter.mp hp').1
    rw [hact] at hs
    rcases row_cases.mp hp'' with ⟨hr',hz⟩ | ⟨u,hu,h1,v,hv,h2,rfl⟩
    · rcases h p hr' hs with rfl|rfl <;> linarith
    · rw [active_blend hu hv h1 h2] at hs
      have he1 : u = a :=
        (h u hu (Finset.Subset.trans Finset.subset_union_left hs)).resolve_right (by
          rintro rfl;linarith)
      have he2 : v = b :=
        (h v hv (Finset.Subset.trans Finset.subset_union_right hs)).resolve_left (by
          rintro rfl;linarith)
      rwa [he1,he2] at hp'

/-- `lem:adjacent` Support adjacency decides which opposite pairs survive. -/
theorem next_rows (g : ι → ℝ) (l : List (ι → ℝ)) (p : ι → ℝ) :
    p ∈ rows (g :: l) ↔ (p ∈ rows l ∧ pair p g = 0) ∨
      ∃ a ∈ rows l, 0 < pair a g ∧ ∃ b ∈ rows l, pair b g < 0 ∧
        neighbors l a b ∧ blend g a b = p := by
  constructor
  · intro hp
    have hm : p ∈ joinRows g (rows l) := (Finset.mem_filter.mp hp).1
    rcases row_cases.mp hm with h | ⟨a,ha,h1,b,hb,h2,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨a,ha,h1,b,hb,h2,(surviving_pair ha hb h1 h2).mp hp,rfl⟩
  · rintro (⟨hp,hz⟩|⟨a,ha,h1,b,hb,h2,hn,rfl⟩)
    · have he := ((rows_spec _).1 _).mp hp
      apply ((rows_spec _).1 _).mpr
      refine ⟨⟨he.1.1,he.1.2.1,?_⟩,?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | h
        · exact hz
        · exact he.1.2.2 _ h
      · intro q hq
        exact he.2 q ⟨hq.1,hq.2.1,fun f hf => hq.2.2 f (List.mem_cons_of_mem g hf)⟩
    · exact (surviving_pair ha hb h1 h2).mpr hn

end StarMoments
