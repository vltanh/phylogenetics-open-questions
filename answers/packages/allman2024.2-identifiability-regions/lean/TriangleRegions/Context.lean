module

public import TriangleRegions.Defs

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical
open Filter Set Topology

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  {domain : X → Prop} {f : X → Y} {p : X}

def covers (domain : X → Prop) (f : X → Y) (p : X) :=
  ∀ T : Y → Prop, (∃ᶠ d in 𝓝 (f p), T d) → ∃ᶠ q in 𝓝 p, domain q ∧ T (f q)

theorem covers_of_section (s : ∃ g : Y → X, g (f p) = p ∧ ContinuousAt g (f p) ∧
    ∀ᶠ d in 𝓝 (f p), domain (g d) ∧ f (g d) = d) : covers domain f p := by
  obtain ⟨g,e,c,t⟩ := s
  have h : Tendsto g (𝓝 (f p)) (𝓝 p) := by simpa only [e] using c.tendsto
  intro T u
  apply h.frequently
  exact (u.and_eventually t).mono fun d r => ⟨r.2.1,by rw [r.2.2];exact r.1⟩

theorem covers.product (h : covers domain f p) (e : E) (T : E × Y → Prop)
    (u : ∃ᶠ z in 𝓝 (e,f p), T z) :
    ∃ᶠ z in 𝓝 (e,p), domain z.2 ∧ T (z.1,f z.2) := by
  rw [frequently_iff,nhds_prod_eq]
  intro U hU
  obtain ⟨V,m,Q,n,t⟩ := mem_prod_iff.mp hU
  have r : ∃ᶠ d in 𝓝 (f p), ∃ y ∈ V, T (y,d) := by
    have z := (continuous_fst.continuousAt (x:=(e,f p))).eventually (eventually_mem_set.mpr m)
    exact (continuous_snd.continuousAt (x:=(e,f p))).tendsto.frequently
      ((u.and_eventually z).mono fun z j => ⟨z.1,j.2,j.1⟩)
  obtain ⟨q,k,v,y,w,l⟩ := frequently_iff.mp (h _ r) n
  exact ⟨(y,q),t ⟨w,k⟩,v,l⟩

theorem context_test (e : E) (T : Set (E × Y)) (s : domain p) (c : ContinuousAt f p)
    (h : (e,f p) ∈ closure T → covers domain f p) :
    boundary (fun z : E × X => domain z.2) (fun z => (z.1,f z.2) ∉ T) (e,p) ↔
      (e,f p) ∈ frontier T := by
  have g : ContinuousAt (fun z : E × X => (z.1,f z.2)) (e,p) :=
    continuousAt_fst.prodMk (c.comp_of_eq continuousAt_snd rfl)
  rw [frontier,Set.mem_sdiff,←Set.mem_compl_iff,←closure_compl]
  constructor
  · rintro ⟨_,a,b⟩
    rw [mem_closure_iff_frequently] at a b
    simp only [mem_closure_iff_frequently]
    exact ⟨g.tendsto.frequently (b.mono fun _ i => not_not.mp i.2),
      g.tendsto.frequently (a.mono fun _ i => i.2)⟩
  rintro ⟨a,b⟩
  have t := h a
  rw [mem_closure_iff_frequently] at a b
  exact ⟨s,mem_closure_iff_frequently.mpr (t.product e _ b),
    mem_closure_iff_frequently.mpr ((t.product e _ a).mono fun _ i => ⟨i.1,not_not.mpr i.2⟩)⟩

end TriangleRegions
