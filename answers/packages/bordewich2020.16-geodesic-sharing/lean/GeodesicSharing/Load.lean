module
public import GeodesicSharing.Rooted
@[expose] public noncomputable section
namespace GeodesicSharing
open scoped NNReal ENNReal Classical
open Finset

def cutsPair (F : V → Prop) (p : Pair) := ¬(F p.1 ↔ F p.2)

def doubleLoad (d : Dist) (E : Finset Pair) :=
  ∀ p ∈ E, ∀ q ∈ E, ∀ r ∈ E, interacts d p q → interacts d p r → interacts d q r →
    ∀ F : V → Prop, cutsPair F p → cutsPair F q → cutsPair F r → False

def total (d : Dist) (E : Finset Pair) := ∑ p ∈ E, d p.1 p.2

variable {x y : V} {G S : Network} {f : Edge → ℕ} {e : Edge}
  {E : Finset Pair} {P : Pair → Network} {d : Dist}

def side (G : Network) (e : Edge) (x : V) := rho G x e.1 < rho G x e.2.1

theorem Good.other_side (g : Positive G) (p : Good G f x y S) (m : e ∈ S)
    (h : ¬side G e x) : side G e y := by
  obtain ⟨i,j⟩ := edge_nodes (x := x) (y := y) m
  have a := p.profile i
  have b := p.profile j
  obtain ⟨_,_,_,u,_,_⟩ := p.split i
  obtain ⟨_,_,_,v,_,_⟩ := p.split j
  have t : rho G x e.2.1 < rho G x e.1 :=
    lt_of_le_of_ne (not_lt.mp h) fun eq => p.no_loop g m (p.rank_inj g i j eq.symm)
  have l : rho G e.1 y < rho G e.2.1 y := by
    by_contra! k
    exact (a.trans b.symm).not_gt (add_lt_add_of_lt_of_le t k)
  unfold side
  rwa [u.rev.rho_eq,v.rev.rho_eq,← u.rho_eq,← v.rho_eq]

theorem Good.cut (g : Positive G) (p : Good G f x y S) (m : e ∈ S) :
    cutsPair (side G e) (x,y) := by
  change ¬(side G e x ↔ side G e y)
  intro eq
  by_cases t : side G e x
  · have a := p.profile (edge_nodes m).1
    have b := p.profile (edge_nodes m).2
    obtain ⟨_,_,_,u,_,_⟩ := p.split (edge_nodes m).1
    obtain ⟨_,_,_,v,_,_⟩ := p.split (edge_nodes m).2
    have k := eq.mp t
    unfold side at k
    rw [u.rev.rho_eq,v.rev.rho_eq,← u.rho_eq,← v.rho_eq] at k
    exact (a.trans b.symm).not_lt (add_lt_add t k)
  exact t (eq.mpr (p.other_side g m t))

theorem Routes.congestion (r : Routes G f d E P) (h : realizes d E G) (sep : Separates f G)
    (k : doubleLoad d E) (e : Edge) : (E.filter fun p => e ∈ P p).card ≤ 2 := by
  by_contra! n
  obtain ⟨p,i,q,j,t,m,a,b,c⟩ := two_lt_card.mp n
  obtain ⟨pi,pe⟩ := mem_filter.mp i
  obtain ⟨qi,qe⟩ := mem_filter.mp j
  obtain ⟨ti,te⟩ := mem_filter.mp m
  exact k p pi q qi t ti
    (r.interact h sep pi qi a ⟨e,mem_inter.mpr ⟨pe,qe⟩⟩)
    (r.interact h sep pi ti b ⟨e,mem_inter.mpr ⟨pe,te⟩⟩)
    (r.interact h sep qi ti c ⟨e,mem_inter.mpr ⟨qe,te⟩⟩)
    (side G e) ((r.good _ pi).cut h.1 pe) ((r.good _ qi).cut h.1 qe) ((r.good _ ti).cut h.1 te)

theorem load_lower (d : Dist) (E : Finset Pair) (k : doubleLoad d E) :
    ↑(total d E / 2) ≤ opt d E := by
  apply le_sInf
  rintro _ ⟨G,h,rfl⟩
  obtain ⟨f,sep⟩ := separate G
  obtain ⟨P,r⟩ := choose_routes f h
  rw [len_eq,ENNReal.coe_le_coe,div_le_iff₀ (by norm_num : (0:ℝ≥0)<2),mul_comm]
  have eq (p) (i : p ∈ E) : d p.1 p.2 = ∑ e ∈ G, if e ∈ P p then e.2.2 else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr (r.good p i).sub]
    exact (r.cost p i).symm
  unfold total mass
  rw [sum_congr rfl eq,sum_comm,mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (by exact_mod_cast r.congestion h sep k e) _

end GeodesicSharing
