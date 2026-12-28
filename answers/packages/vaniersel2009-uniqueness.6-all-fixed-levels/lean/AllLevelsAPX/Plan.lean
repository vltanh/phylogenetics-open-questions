module

public import AllLevelsAPX.Switch

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

structure Stage (k n : ℕ) (f r : ℕ → ℕ) (N : Network) where
  port : ℕ → ℕ
  B : Finset ℕ
  valid : Valid N n k
  core : Core N B
  exit : ∀ i < n, f i = slotZ k → port i ∈ B ∧ N.toGraph.indeg (port i) = 1 ∧
    N.toGraph.rel (port i) (N.leaf i)
  first : ∃ i < n, f i = slotZ k ∧ ∀ j < n, f j = slotZ k → Rail N (port i) (port j)
  serial : ∀ i < n, ∀ j < n, f i = slotZ k → f j = slotZ k →
    r i < r j → Rail N (port i) (port j) ∧ port i ≠ port j
  enters : ∃ S, Switching N S ∧ ∀ i < n, ∀ x < n, f i = slotZ k → f x = slotX k →
    reaches S (port i) (N.leaf x)
  projects : ClusterMap k n f N

variable {N : Network} {k n a x i j p c m : ℕ} {f r : ℕ → ℕ} {S : Arcs}

theorem Stage.tip (A : Stage k n f r N) (hi : i < n) : N.toGraph.indeg (N.leaf i) = 1 :=
  A.core.outside _ (label_tip A.valid hi).1 (A.core.excludes_tip A.valid hi)

theorem Stage.region (A : Stage k n f r N) (hi : i < n) (hx : x < n)
    (fi : f i = slotZ k) (ne : i ≠ x) : Nonempty (Region N (A.port i) i x) := by
  obtain ⟨hp,_,e⟩ := A.exit i hi fi
  have h := label_tip A.valid hi
  have root : N.root ≠ N.leaf i := fun eq => by
    have := A.valid.1.2.2.1; rw [eq,h.2] at this; contradiction
  refine ⟨⟨{N.leaf i},singleton_subset_iff.mpr h.1,A.core.blob.2.1 hp,?_,
    fun t => root (mem_singleton.mp t),mem_singleton_self _,
    fun t => ne (A.valid.2.2.2.2.1 (mem_range.mpr hi) (mem_range.mpr hx)
      (mem_singleton.mp t).symm),?_,?_⟩⟩
  · exact fun t => A.core.excludes_tip A.valid hi ((mem_singleton.mp t) ▸ hp)
  · intro u v edge hu
    rw [mem_singleton.mp hu] at edge
    exact mem_singleton.mpr (tip_stop A.valid hi (.single edge)).symm
  · intro u v edge _ hv
    rw [mem_singleton.mp hv] at edge
    exact only_source (A.tip hi) edge e

theorem Stage.finish (hk : 1 ≤ k) (A : Stage k n f r N) :
    Valid N n k ∧ oneBlob N ∧ Nonempty (Arrangement k n f r N) := by
  refine ⟨A.valid,⟨A.B,A.core.blob,fun _ => A.core.contains A.valid.1⟩,
    ⟨⟨A.port,?_,fun i hi j hj _ _ fi fj _ => A.serial i hi j hj fi fj,A.enters,A.projects⟩⟩⟩
  intro i hi x hx fi fx
  exact A.region hi hx fi (fun eq => (slots hk).2.2.2.2.2 (fx.symm.trans (eq ▸ fi)))

def relabel (N : Network) (σ : ℕ → ℕ) : Network := ⟨N.toGraph,N.leaf ∘ σ⟩

theorem relabel_valid {σ : ℕ → ℕ} (h : Valid N n k) (into : ∀ i < m, σ i < n)
    (onto : ∀ i < n, ∃ j < m, σ j = i) (inj : Set.InjOn σ (↑(range m) : Set ℕ)) :
    Valid (relabel N σ) m k := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_,?_,h.2.2.2.2.2.2⟩
  · intro x hx y hy eq
    exact inj hx hy (h.2.2.2.2.1 (mem_range.mpr (into _ (mem_range.mp hx)))
      (mem_range.mpr (into _ (mem_range.mp hy))) eq)
  · have range_eq : (range m).image σ = range n := by
      ext v
      simp only [mem_image,mem_range]
      exact ⟨fun ⟨j,hj,eq⟩ => eq ▸ into _ hj,onto _⟩
    change (range m).image (N.leaf ∘ σ) = _
    rw [← image_image,range_eq]; exact h.2.2.2.2.2.1

theorem basic_stage (hk : 1 ≤ k) (shape : FrameShape k) (assign : Assignment k n f)
    (inj : Set.InjOn f (↑(range n) : Set ℕ)) (r : ℕ → ℕ) :
    ∃ N, Nonempty (Stage k n f r N) := by
  obtain ⟨ok,B,core,p,hp,deg,e,S,sw,reach⟩ := shape
  obtain ⟨i,hi,fi⟩ := assign.2 (slotZ k) (slots hk).2.1
  refine ⟨relabel (frame k) f,⟨⟨fun _ => p,B,relabel_valid ok assign.1 assign.2 inj,
    ⟨core.blob,core.outside,core.upstream⟩,?_,⟨i,hi,fi,fun _ _ _ => .refl⟩,?_,⟨S,sw,?_⟩,?_⟩⟩⟩
  · intro j _ fj
    exact ⟨hp,deg,by simpa only [relabel,Function.comp_apply,fj] using e⟩
  · intro a ha b hb fa fb lt
    have eq := inj (mem_range.mpr ha) (mem_range.mpr hb) (fa.trans fb.symm)
    exact (lt.ne (congrArg r eq)).elim
  · intro _ _ x _ _ fx
    simpa only [relabel,Function.comp_apply,fx] using reach
  · intro T st
    exact ⟨T,st,fun w hw _ => ⟨w,hw,fun _ _ => Iff.rfl⟩⟩

theorem Stage.reindex (A : Stage k n f r N) (σ : ℕ ≃ ℕ)
    (into : ∀ i < n, σ i < n) (onto : ∀ i < n, ∃ j < n, σ j = i) :
    Nonempty (Stage k n (f ∘ σ) (r ∘ σ) (relabel N σ)) := by
  refine ⟨⟨A.port ∘ σ,A.B,relabel_valid A.valid into onto σ.injective.injOn,
    ⟨A.core.blob,A.core.outside,A.core.upstream⟩,fun i hi => A.exit _ (into i hi),?_,
    fun i hi j hj => A.serial _ (into i hi) _ (into j hj),?_,?_⟩⟩
  · obtain ⟨h,hh,fh,first⟩ := A.first
    obtain ⟨i,hi,eq⟩ := onto h hh
    subst h
    exact ⟨i,hi,fh,fun j hj => first _ (into j hj)⟩
  · obtain ⟨S,sw,reach⟩ := A.enters
    exact ⟨S,sw,fun i hi x hx => reach _ (into i hi) _ (into x hx)⟩
  · intro S sw
    obtain ⟨R,sr,proj⟩ := A.projects S sw
    refine ⟨R,sr,?_⟩
    intro a ha pair
    obtain ⟨v,hv,hit⟩ := proj a ha pair
    exact ⟨v,hv,fun j hj => hit _ (into j hj)⟩

end AllLevelsAPX
