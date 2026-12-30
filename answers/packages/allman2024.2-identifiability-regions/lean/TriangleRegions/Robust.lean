module

public import TriangleRegions.ProfileLimit

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Profile

variable {E : Type} {x : E} {d : Values} {S : E → Set Weight}
  {w : Weight} {p : Params} {t : ℝ}

theorem inflate_pos (h : d.pos) (k : 1 < t) : (inflate t d).pos := by
  have u : 0 < t := by linarith
  exact (show Weight.positive (t,t,t) from ⟨u,u,u⟩).apply_pos h

theorem robust (s : bounded S) (h : d.pos) (mix : d.ratios.mixed) (e : 1 < t) :
    ∀ᶠ b in 𝓝 d, ∀ y, accepts S y (inflate t d) → accepts S y b := by
  by_contra k
  have f : ∃ᶠ b in 𝓝 d, ∃ v ∈ (closure (⋃ x, S x)) ×ˢ Icc (0:Params) 1,
      v.1.positive ∧ v.2.valid .allowed ∧ v.1.scale v.2.observe = inflate t d ∧
        ¬v.1.supports .allowed b := by
    rw [not_eventually] at k
    push Not at k
    apply k.mono
    rintro b ⟨y,⟨u,i,q,j,a⟩,n⟩
    exact ⟨(u,q),⟨subset_closure (mem_iUnion.mpr ⟨_,i⟩),j.box⟩,s.1 _ _ i,j,a,
      fun r => n ⟨_,i,r⟩⟩
  obtain ⟨⟨w,q⟩,⟨u,_⟩,r⟩ := compact_frequency (s.2.prod isCompact_Icc) f
  have c : Continuous (fun z : Values × Weight × Params => z.2.1.scale z.2.2.observe) :=
    Weight.scale_cont.comp (continuous_snd.fst.prodMk
      (Params.observe_continuous.comp continuous_snd.snd))
  have m : w.scale q.observe = inflate t d := by
    by_contra n
    have ne := (isOpen_ne_fun c (continuous_const (y:=inflate t d))).mem_nhds
      (show (d,w,q) ∈ {z | z.2.1.scale z.2.2.observe ≠ inflate t d} from n)
    obtain ⟨_,a,b⟩ := (r.and_eventually (eventually_mem_set.mpr ne)).exists
    exact b a.2.2.1
  have b := weight_positive m (inflate_pos h e) (s.nonneg u)
  have close : ∀ᶠ z in 𝓝 (d,w,q),
      z.2.1.1 < t*w.1 ∧ z.2.1.2.1 < t*w.2.1 ∧ z.2.1.2.2 < t*w.2.2 := by
    simp only [eventually_and]
    exact ⟨(show ContinuousAt (fun z : Values × Weight × Params => z.2.1.1) (d,w,q)
        by fun_prop).eventually_lt continuousAt_const (lt_mul_of_one_lt_left b.1 e),
      (show ContinuousAt (fun z : Values × Weight × Params => z.2.1.2.1) (d,w,q)
        by fun_prop).eventually_lt continuousAt_const (lt_mul_of_one_lt_left b.2.1 e),
      (show ContinuousAt (fun z : Values × Weight × Params => z.2.1.2.2) (d,w,q)
        by fun_prop).eventually_lt continuousAt_const (lt_mul_of_one_lt_left b.2.2 e)⟩
  obtain ⟨z,⟨a,i,j,_⟩,l⟩ := (r.and_eventually close).exists
  have support := Weight.shrink (u:=z.2.1) ⟨z.2.2,i,j⟩ a b e l
  have g : Continuous (fun z : Values × Weight × Params => (z.2.1,z.1)) := by fun_prop
  obtain ⟨_,⟨_,_,_,n⟩,v⟩ := (r.and_eventually
    ((g.continuousAt (x:=(d,w,q))).eventually (support.near b mix))).exists
  exact n v

variable {Y Z : E → Set Weight}

theorem robust_contest (a : bounded Y) (b : bounded Z) (h : p.valid .allowed) (e : 1 < t) :
    ∀ᶠ q in 𝓝 p, ∀ y, contest Y Z y (inflate t p.observe) → contest Y Z y q.observe := by
  have c := (Values.swapY_continuous.comp Params.observe_continuous).continuousAt (x:=p)
  have f := (Values.swapZ_continuous.comp Params.observe_continuous).continuousAt (x:=p)
  have j := c.eventually (robust a h.pos.swapY h.mixed.1 e)
  have k := f.eventually (robust b h.pos.swapZ h.mixed.2 e)
  exact (j.and k).mono fun _ w y z => z.imp (w.1 y) (w.2 y)

end Profile

end TriangleRegions
