module

public import FoldingGap.GapDefs
public import FoldingGap.Minimizer
public import FoldingGap.Deep
public import FoldingGap.Displays

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {I S V : Type} [Fintype I] [Fintype S] [Fintype V]
variable {b : Span} {T : Gene I S} {N : Graph V S}

theorem budgets (m : Mode) (h : T.Good) (well : T.well) :
    Fintype.card S ≤ T.genes ∧ (Necessary m T → Fintype.card S < T.genes) := by
  have count := h.count_excess
  have p := h.bound_incidence
  have q := Valid.mass T.network
  refine ⟨by omega,fun f => ?_⟩
  have low := f _ T.network ⟨.inl h.valid,h.reconciles well,fun _ => h.terminal,fun _ => h.covers⟩
  omega

theorem Span.no_information (b : Span) (a x y : b.Label) :
    ¬ b.comb.informative a x y := by
  rintro ⟨⟨ax,ay,xy⟩,i,⟨p,r⟩,j,e,ha,hx,hy⟩
  have all (k : b.Index) (h : k.val ≤ 1) (s : b.Label) (m : s ∈ b.comb.colors k) :
      s.val ≤ 1 := by
    have t := b.repeatable p
    simp [Span.comb,t.ne'] at m
    omega
  have a1 := all i r a (b.good.subset e ha)
  have x1 := all i r x (b.good.subset e hx)
  have y1 : y.val ≤ 1 := by
    apply all i r
    rw [b.good.support]
    rcases hy with hy|⟨k,f,_,q⟩
    · exact .inl hy
    · exact .inr ⟨k,f,q⟩
  simp only [ne_eq, Fin.ext_iff] at ax ay xy
  omega

theorem available (g : T.Good) (well : T.well) (m : Mode) :
    Admits m T T.network :=
  ⟨.inl g.valid,g.reconciles well,fun _ => g.terminal,fun _ => g.covers⟩

theorem Admissible.extremes {mode : Mode} (h : Admissible mode b T) (ok : Admits mode T N) :
    floorCost b.s b.pos ≤ costs N ∧ costs T.network ≤ ceilingCost b.s b.g := by
  obtain ⟨g,well,s,m,p⟩ := h
  have multi := ok.1.elim Valid.multi And.right
  rw [← s,← m]
  exact ⟨multi.floor g well b.pos p.mp ok,g.bounds⟩

theorem Span.exact (b : Span) (m : Mode) :
    Admissible m b b.comb ∧ b.comb.full ∧ costs b.comb.network = ceilingCost b.s b.g ∧
    Admits m b.comb b.tiny.network ∧
    costs b.tiny.network = floorCost b.s b.pos := by
  have tiny_ok : Admits m b.comb b.tiny.network :=
    ⟨.inl b.tiny_good.valid,⟨_,b.realizes⟩,fun _ => b.tiny_good.terminal,
      fun _ a x y e => (b.no_information a x y e).elim⟩
  refine ⟨⟨b.good,b.well,Fintype.card_fin _,b.gene_count,?_,?_⟩,b.binary,b.ceiling,
    tiny_ok,b.tiny_costs⟩
  · intro pos W inst N ok
    by_contra h
    have multi := ok.1.elim Valid.multi And.right
    exact h (b.forced pos _ N (multi.simple (by omega)) ok.2.1)
  intro h
  have p := h _ b.tiny.network tiny_ok
  change 1 ≤ (costs b.tiny.network).h at p
  rw [b.tiny_costs,floorCost] at p
  split at p
  · assumption
  · contradiction

variable (m : Mode) (b : Span) (c : Costs → ℝ)
variable (inc : ∀ x y : Costs, x ≤ y → c x ≤ c y)
include inc

theorem Span.optimal :
    Optimal m c b.comb b.tiny.network := by
  obtain ⟨h,_,_,ok,cost⟩ := b.exact m
  refine ⟨ok,?_⟩
  intro W inst M valid
  rw [cost]
  exact inc _ _ (h.extremes valid).1

theorem Span.attains (compare : ℝ → ℝ → ℝ) :
    compare (c (ceilingCost b.s b.g)) (c (floorCost b.s b.pos)) ∈ penalties m b c compare :=
  ⟨_,_,_,inferInstance,inferInstance,inferInstance,b.comb,b.tiny.network,
    (b.exact m).1,b.optimal m c inc,by rw [b.ceiling,b.tiny_costs]⟩

theorem exact_additive : IsGreatest (penalties m b c (· - ·))
    (c (ceilingCost b.s b.g) - c (floorCost b.s b.pos)) := by
  refine ⟨b.attains m c inc _,?_⟩
  rintro _ ⟨S,I,V,instS,instI,instV,T,N,h,⟨ok,_⟩,rfl⟩
  have bounds := h.extremes ok
  exact sub_le_sub (inc _ _ bounds.2) (inc _ _ bounds.1)

theorem exact_ratio (pos : 0 < c (floorCost b.s b.pos)) :
    IsGreatest (penalties m b c (· / ·))
      (c (ceilingCost b.s b.g) / c (floorCost b.s b.pos)) := by
  refine ⟨b.attains m c inc _,?_⟩
  rintro _ ⟨S,I,V,instS,instI,instV,T,N,h,⟨ok,best⟩,rfl⟩
  have bounds := h.extremes ok
  have low := inc _ _ bounds.1
  have high := inc _ _ bounds.2
  have mid := best _ T.network (available h.1 h.2.1 m)
  exact div_le_div₀ (pos.le.trans (low.trans (mid.trans high))) high pos low

end FoldingGap
