module

public import TriangleRegions.Robust

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Profile

variable {E : Type} [TopologicalSpace E] {Y Z : E → Set Weight}
  {x : E} {p : Params} {d : Values}

theorem competing (a : bounded Y) (b : bounded Z) (h : p.valid .allowed) :
    (∃ᶠ z in 𝓝 (x,p.observe), contest Y Z z.1 z.2) ↔ candidate Y Z x p.observe := by
  have j := limit_iff (x:=x) a h.pos.swapY h.mixed.1
  have k := limit_iff (x:=x) b h.pos.swapZ h.mixed.2
  have u : Continuous (fun z : E × Values => (z.1,z.2.swapY)) :=
    continuous_fst.prodMk (Values.swapY_continuous.comp continuous_snd)
  have v : Continuous (fun z : E × Values => (z.1,z.2.swapZ)) :=
    continuous_fst.prodMk (Values.swapZ_continuous.comp continuous_snd)
  unfold contest candidate
  rw [frequently_or_distrib,←j,←k]
  apply or_congr
  · exact ⟨fun t => (u.continuousAt (x:=(x,p.observe))).tendsto.frequently t,
      fun t => (u.continuousAt (x:=(x,p.observe.swapY))).tendsto.frequently t⟩
  exact ⟨fun t => (v.continuousAt (x:=(x,p.observe))).tendsto.frequently t,
    fun t => (v.continuousAt (x:=(x,p.observe.swapZ))).tendsto.frequently t⟩

theorem confusion (a : bounded Y) (b : bounded Z) (h : p.valid .allowed) :
    (∃ᶠ z in 𝓝 (x,p), z.2.valid .allowed ∧ ¬identifiableAt Y Z z) ↔
      candidate Y Z x p.observe := by
  have c : Continuous (fun z : E × Params => (z.1,z.2.observe)) :=
    continuous_fst.prodMk (Params.observe_continuous.comp continuous_snd)
  constructor
  · intro k
    apply (competing a b h).mp
    exact (c.continuousAt (x:=(x,p))).tendsto.frequently
      (k.mono fun _ f => not_not.mp f.2)
  intro s
  have mix : p.observe.ratios.mixed := by
    rcases s with ⟨w,_,i,t⟩|⟨w,_,i,t⟩
    · exact (Weight.scale_mixed i t).1
    exact (Weight.scale_mixed i t).2
  have g := (competing a b h).mpr s
  rw [frequently_iff,nhds_prod_eq]
  intro U hU
  obtain ⟨V,m,Q,n,t⟩ := mem_prod_iff.mp hU
  have r : ∃ᶠ d in 𝓝 p.observe, ∃ y ∈ V, contest Y Z y d := by
    have e := (continuous_fst.continuousAt (x:=(x,p.observe))).eventually (eventually_mem_set.mpr m)
    exact (continuous_snd.continuousAt (x:=(x,p.observe))).tendsto.frequently
      ((g.and_eventually e).mono fun z j => ⟨z.1,j.2,j.1⟩)
  obtain ⟨q,k,v,y,w,l⟩ := frequently_iff.mp (h.pullback mix r) n
  exact ⟨(y,q),t ⟨w,k⟩,v,not_not.mpr l⟩

theorem expand (h : p.valid .allowed) (U : Set Params) (m : U ∈ 𝓝 p) :
    ∃ t, 1 < t ∧ ∃ q ∈ U, q.valid .allowed ∧ q.observe = inflate t p.observe := by
  let f := fun t : ℝ => Weight.adjust (t,t,t) p
  have c : Continuous f := by unfold f Weight.adjust; fun_prop
  have e : f 1 = p := by simp only [f,Weight.adjust,one_mul]; rfl
  have n : ∀ᶠ t in 𝓝 (1:ℝ), f t ∈ U :=
    c.continuousAt.eventually (eventually_mem_set.mpr (e.symm ▸ m))
  have valid (x : ℝ) (s : Params.stem .allowed x) :
      ∀ᶠ t in 𝓝 (1:ℝ), Params.stem .allowed (t*x) := by
    change ∀ᶠ t in 𝓝 (1:ℝ), 0 < t*x ∧ 0 < 1-t*x
    rw [eventually_and]
    exact ⟨positive_near (by simpa using s.1) (by fun_prop),
      positive_near (by simpa using (show 0 < 1-x from s.2)) (by fun_prop)⟩
  have z : ∀ᶠ t in 𝓝 (1:ℝ), 1 < t → ∃ q ∈ U, q.valid .allowed ∧
      q.observe = inflate t p.observe := by
    filter_upwards [n,valid _ h.2.1,valid _ h.2.2.1,valid _ h.2.2.2] with t u x y w
    intro _
    refine ⟨f t,u,⟨h.1,x,y,w⟩,?_⟩
    simp only [f,Weight.adjust,inflate,Weight.scale,Params.observe,Params.cycle,Params.x,
      Params.y,Params.z,Values.x,Values.y,Values.z,Values.xy,Values.xz,Values.yz,Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring
  obtain ⟨t,o,k⟩ := ((eventually_mem_nhdsWithin (a:=(1:ℝ)) (s:=Ioi 1)).and
    (z.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,o,k o⟩

theorem identification (a : bounded Y) (b : bounded Z) (h : p.valid .allowed) :
    (∃ᶠ z in 𝓝 (x,p), z.2.valid .allowed ∧ identifiableAt Y Z z) ↔
      ∀ t, 1 < t → ∃ᶠ y in 𝓝 x, ¬ contest Y Z y (inflate t p.observe) := by
  constructor
  · intro g t i
    have n := (continuous_snd.continuousAt (x:=(x,p))).eventually (robust_contest a b h i)
    exact (continuous_fst.continuousAt (x:=(x,p))).tendsto.frequently
      ((g.and_eventually n).mono fun z j r => j.1.2 (j.2 z.1 r))
  intro g
  rw [frequently_iff,nhds_prod_eq]
  intro U hU
  obtain ⟨V,m,Q,n,f⟩ := mem_prod_iff.mp hU
  obtain ⟨t,i,q,j,v,e⟩ := expand h Q n
  obtain ⟨y,k,r⟩ := frequently_iff.mp (g t i) m
  exact ⟨(y,q),f ⟨k,j⟩,v,show ¬contest Y Z y q.observe by rw [e]; exact r⟩

theorem frontier (a : bounded Y) (b : bounded Z) (x : E) (p : Params) :
    boundary (fun z : E × Params => z.2.valid .allowed) (identifiableAt Y Z) (x,p) ↔
      p.valid .allowed ∧
        (∀ t, 1 < t → ∃ᶠ y in 𝓝 x, ¬ contest Y Z y (inflate t p.observe)) ∧
        candidate Y Z x p.observe := by
  simp only [boundary,mem_closure_iff_frequently,mem_ofPred_eq]
  exact and_congr_right fun h => and_congr (identification a b h) (confusion a b h)

end Profile

namespace Profile

theorem static_limit {S : Set Weight} {d : Values} :
    limit (fun _ : Unit => S) () d ↔
      ∃ w ∈ closure S, w.positive ∧ w.supports .closed d := by
  have e : graph (fun _ : Unit => S) = univ ×ˢ S := by ext; simp [graph]
  simp [limit,e,closure_prod_eq]

theorem static_frontier {Y Z : Set Weight} (a : bounded (fun _ : Unit => Y))
    (b : bounded (fun _ : Unit => Z)) (p : Params) :
    boundary (fun q : Params => q.valid .allowed)
        (fun q => ¬((∃ w ∈ Y, w.supports .allowed q.observe.swapY) ∨
          ∃ w ∈ Z, w.supports .allowed q.observe.swapZ)) p ↔
      p.valid .allowed ∧
      ¬((∃ w ∈ Y, w.supports .allowed p.observe.swapY) ∨
          ∃ w ∈ Z, w.supports .allowed p.observe.swapZ) ∧
      ((∃ w ∈ closure Y, w.positive ∧ w.supports .closed p.observe.swapY) ∨
        ∃ w ∈ closure Z, w.positive ∧ w.supports .closed p.observe.swapZ) := by
  let S := fun _ : Unit => Y
  let T := fun _ : Unit => Z
  have openNo (q : Params) (h : q.valid .allowed)
      (n : ¬ ¬ contest S T () q.observe) : ∀ᶠ u in 𝓝 q, ¬ ¬contest S T () u.observe := by
    rcases not_not.mp n with ⟨w,i,k⟩|⟨w,i,k⟩
    · have c : Continuous (fun u : Params => (w,u.observe.swapY)) :=
        continuous_const.prodMk (Values.swapY_continuous.comp Params.observe_continuous)
      exact (c.continuousAt.eventually (k.near (a.1 () w i) h.mixed.1)).mono
        fun _ j => not_not.mpr (.inl ⟨w,i,j⟩)
    have c : Continuous (fun u : Params => (w,u.observe.swapZ)) :=
      continuous_const.prodMk (Values.swapZ_continuous.comp Params.observe_continuous)
    exact (c.continuousAt.eventually (k.near (b.1 () w i) h.mixed.2)).mono
      fun _ j => not_not.mpr (.inr ⟨w,i,j⟩)
  change boundary _ (fun q : Params => ¬ contest S T () q.observe) _ ↔ _
  rw [boundary_iff openNo]
  apply and_congr_right
  intro h
  apply and_congr_right'
  have e := confusion (x:=()) a b h
  unfold candidate at e
  rw [static_limit,static_limit] at e
  rw [← e]
  exact ⟨fun f => (show Continuous (fun q : Params => ((),q)) by fun_prop).continuousAt.tendsto.frequently f,
    fun f => (continuous_snd.continuousAt (x:=((),p))).tendsto.frequently f⟩

end Profile

end TriangleRegions
