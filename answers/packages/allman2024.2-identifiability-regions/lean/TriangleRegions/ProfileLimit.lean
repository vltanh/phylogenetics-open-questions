module

public import TriangleRegions.Weights

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Profile

theorem compact_frequency {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} {a : X} {R : X → Y → Prop} (k : IsCompact K)
    (h : ∃ᶠ x in 𝓝 a, ∃ y ∈ K, R x y) :
    ∃ y ∈ K, ∃ᶠ z in 𝓝 (a,y), R z.1 z.2 := by
  by_contra! n
  have b : {z : X × Y | ¬ R z.1 z.2} ∈ 𝓝 a ×ˢ 𝓝ˢ K := by
    apply k.mem_prod_nhdsSet_of_forall
    intro y hy
    rw [← nhds_prod_eq]
    exact n y hy
  obtain ⟨U,p,V,q,j⟩ := mem_prod_iff.mp b
  obtain ⟨x,hx,y,hy,t⟩ := frequently_iff.mp h p
  exact (j (show (x,y) ∈ U ×ˢ V from ⟨hx,subset_of_mem_nhdsSet q hy⟩)) t

variable {E : Type} [TopologicalSpace E] {x : E} {d : Values} {S : E → Set Weight}
  {w : Weight} {p : Params}

omit [TopologicalSpace E] in
theorem bounded.nonneg (s : bounded S) (h : w ∈ closure (⋃ x, S x)) : 0 ≤ w := by
  apply closure_minimal _ (isClosed_Ici (a:=(0:Weight))) h
  intro t ht
  obtain ⟨a,u⟩ := mem_iUnion.mp ht
  obtain ⟨i,j,k⟩ := s.1 a _ u
  exact ⟨i.le,j.le,k.le⟩

theorem weight_positive {d' : Values} (a : w.scale d = d') (h : d'.pos) (s : 0 ≤ w) : w.positive := by
  subst d'
  refine ⟨s.1.lt_of_ne ?_,s.2.1.lt_of_ne ?_,s.2.2.lt_of_ne ?_⟩
  · exact fun z => h.1.ne (by
      change 0 = w.1*d.x
      rw [← show 0 = w.1 from z,zero_mul])
  · exact fun z => h.2.1.ne (by
      change 0 = w.2.1*d.y
      rw [← show 0 = w.2.1 from z,zero_mul])
  exact fun z => h.2.2.1.ne (by
    change 0 = w.2.2*d.z
    rw [← show 0 = w.2.2 from z,zero_mul])

theorem supports_limit (h : d.pos) (mix : d.ratios.mixed) (b : 0 ≤ w)
    (v : p ∈ Icc 0 1) (e : w.scale p.observe = d) :
    w.positive ∧ w.supports .closed d := by
  have i := weight_positive e h b
  subst d
  have t := i.inv.apply_pos h
  rw [i.scale_inv] at t
  rw [i.ratios] at mix
  exact ⟨i,p,Params.limiting v t mix.nonzero,rfl⟩

theorem limit_iff (s : bounded S) (h : d.pos) (mix : d.ratios.mixed) :
    (∃ᶠ z in 𝓝 (x,d), accepts S z.1 z.2) ↔ limit S x d := by
  constructor
  · intro k
    let R := fun (z : E × Values) (v : Weight × Params) =>
      v.1 ∈ S z.1 ∧ v.1.scale v.2.observe = z.2
    have a : ∃ᶠ z in 𝓝 (x,d), ∃ y ∈ (closure (⋃ x, S x)) ×ˢ Icc (0:Params) 1, R z y := by
      apply k.mono
      rintro z ⟨u,w,q,j,t⟩
      exact ⟨(u,q),⟨subset_closure (mem_iUnion.mpr ⟨_,w⟩),j.box⟩,w,t⟩
    obtain ⟨⟨u,q⟩,⟨w,j⟩,f⟩ := compact_frequency (s.2.prod isCompact_Icc) a
    have g : Continuous (fun z : (E × Values) × Weight × Params => (z.1.1,z.2.1)) := by fun_prop
    have c : Continuous (fun z : (E × Values) × Weight × Params =>
        z.2.1.scale z.2.2.observe) :=
      Weight.scale_cont.comp (continuous_snd.fst.prodMk
        (Params.observe_continuous.comp continuous_snd.snd))
    have z : u.scale q.observe = d := by
      by_contra e
      have ne := (isOpen_ne_fun c (continuous_fst.snd)).mem_nhds
        (show ((x,d),u,q) ∈ {z | z.2.1.scale z.2.2.observe ≠ z.1.2} from e)
      obtain ⟨_,i,t⟩ := (f.and_eventually (eventually_mem_set.mpr ne)).exists
      exact t i.2
    refine ⟨u,mem_closure_iff_frequently.mpr ?_,supports_limit h mix (s.nonneg w) j z⟩
    exact (g.continuousAt (x:=((x,d),u,q))).tendsto.frequently
      (p:=fun t => t ∈ graph S) (f.mono fun _ a => a.1)
  rintro ⟨w,a,_,p,v,rfl⟩
  have t : ((x,w),p) ∈ closure (graph S ×ˢ {q : Params | q.valid .allowed}) := by
    rw [closure_prod_eq]
    exact ⟨a,Params.box_dense v.box⟩
  let g := fun z : (E × Weight) × Params => (z.1.1,z.1.2.scale z.2.observe)
  have c : Continuous g := continuous_fst.fst.prodMk (Weight.scale_cont.comp
    (continuous_fst.snd.prodMk (Params.observe_continuous.comp continuous_snd)))
  apply (c.continuousAt (x:=((x,w),p))).tendsto.frequently
  exact (mem_closure_iff_frequently.mp t).mono fun y i => ⟨y.1.2,i.1,y.2,i.2,rfl⟩

end Profile

end TriangleRegions
