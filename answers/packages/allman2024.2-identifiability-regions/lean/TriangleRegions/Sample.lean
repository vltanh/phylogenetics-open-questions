module

public import TriangleRegions.SampleDefs
public import TriangleRegions.Chart

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Test
open Polynomial

variable {d : Values} {x y : ℝ} {m : Mode}

theorem size (d : Values) : (Test.roots (polys d)).card ≤ 16 := by
  have total (l : List (Polynomial ℝ)) :
      (Test.roots l).card ≤ (l.map Polynomial.natDegree).sum := by
    induction l with
    | nil => simp [Test.roots]
    | cons p l ih =>
      apply (Finset.card_union_le p.roots.toFinset (Test.roots l)).trans
      exact Nat.add_le_add ((Multiset.toFinset_card_le _).trans (card_roots' p)) ih
  have a : (D d).natDegree ≤ 2 := by unfold D A; compute_degree!
  have b : (N₁ d).natDegree ≤ 3 := by unfold N₁ F D A; compute_degree!
  have c : (E₁ d).natDegree ≤ 2 := by unfold E₁ D A; compute_degree!
  have e : (N₂ d).natDegree ≤ 3 := by unfold N₂ F D A; compute_degree!
  have f : (E₂ d).natDegree ≤ 2 := by unfold E₂ D A; compute_degree!
  have j : (J d).natDegree ≤ 2 := by unfold J D A; compute_degree!
  have k : (Y d).natDegree ≤ 1 := by unfold Y; compute_degree!
  have l : (Z d).natDegree ≤ 1 := by unfold Z A; compute_degree!
  apply (total (polys d)).trans
  simp only [polys,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem mark {p : Polynomial ℝ} (t : p ∈ polys d) (u : p ≠ 0) (v : p.eval x = 0) :
    x ∈ marks d := by
  have all (l : List (Polynomial ℝ)) (h : p ∈ l) : x ∈ Test.roots l := by
    induction l with
    | nil => simp at h
    | cons q l ih =>
      rw [Test.roots,Finset.mem_union]
      rcases List.mem_cons.mp h with rfl|z
      · exact .inl (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots u).mpr v))
      exact .inr (ih z)
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (all _ t))

def carries (x y : ℝ) (p : Polynomial ℝ) :=
  (0 < p.eval x → 0 < p.eval y) ∧ (0 ≤ p.eval x → 0 ≤ p.eval y)

theorem intervals (s : d.feasible x m) :
    ∃ y ∈ samples d, 0 < y ∧ ∀ p ∈ polys d, carries x y p := by
  have o := s.2.1.1.2.1
  by_cases hx : x ∈ marks d
  · exact ⟨x,Finset.mem_union_left _ hx,o,fun _ _ => ⟨id,id⟩⟩
  have z := s.1.2.2.1
  have u := s.2.1.1.1.1
  have r : x < 1/(d.z*d.ratios.u) := by
    have w := Mode.lower_nonneg s.2.2.2.2
    unfold Values.Z Ratio.A at w
    exact (lt_div_iff₀ (mul_pos z u)).mpr (by linarith)
  let L := (marks d).filter (· < x)
  let R := (marks d).filter (x < ·)
  have l₀ : 0 ∈ L := Finset.mem_filter.mpr ⟨by simp [marks],o⟩
  have r₀ : 1/(d.z*d.ratios.u) ∈ R := Finset.mem_filter.mpr ⟨by simp [marks],r⟩
  let a := L.max' ⟨_,l₀⟩
  let b := R.min' ⟨_,r₀⟩
  obtain ⟨i,h⟩ := Finset.mem_filter.mp (show a ∈ L from L.max'_mem _)
  obtain ⟨j,k⟩ := Finset.mem_filter.mp (show b ∈ R from R.min'_mem _)
  have adj : adjacent d a b := by
    refine ⟨h.trans k,?_⟩
    intro w hw
    rcases lt_trichotomy w x with y|e|y
    · exact .inl (L.le_max' _ (Finset.mem_filter.mpr ⟨hw,y⟩))
    · exact (hx (e ▸ hw)).elim
    exact .inr (R.min'_le _ (Finset.mem_filter.mpr ⟨hw,y⟩))
  let y := (a+b)/2
  have hy : y ∈ Ioo a b := ⟨by unfold y; linarith,by unfold y; linarith⟩
  refine ⟨y,Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨i,j⟩,adj⟩,rfl⟩),
    lt_of_le_of_lt (L.le_max' _ l₀) hy.1,?_⟩
  intro p hp
  by_cases e : p = 0
  · simp [carries,e]
  have prop : 0 ≤ p.eval x → 0 < p.eval y := by
    intro q
    by_contra! n
    obtain ⟨t,ht,v⟩ := isPreconnected_Ioo.intermediate_value hy
      (show x ∈ Ioo a b from ⟨h,k⟩) p.continuousOn ⟨n,q⟩
    exact (adj.2 t (mark hp e v)).elim ht.1.not_ge ht.2.not_ge
  exact ⟨fun k => prop k.le,fun k => (prop k).le⟩

theorem transfer (h : d.feasible x m) (o : 0 < y)
    (t : ∀ p ∈ polys d, carries x y p) : d.feasible y m := by
  have l : ∀ p ∈ polys d, m.lower (eval x p) → m.lower (eval y p) := by
    intro p hp
    unfold Mode.lower
    split
    · exact (t p hp).2
    exact (t p hp).1
  have u : ∀ p ∈ polys d, m.upper (eval x p) → m.upper (eval y p) := by
    intro p hp
    unfold Mode.upper
    split
    · exact (t p hp).1
    exact (t p hp).2
  have i := (t (D d) (by simp [polys])).1
  have j := l (N₁ d) (by simp [polys])
  have k := u (E₁ d) (by simp [polys])
  have a := l (N₂ d) (by simp [polys])
  have b := u (E₂ d) (by simp [polys])
  have c := l (J d) (by simp [polys])
  have f := l (Y d) (by simp [polys])
  have g := l (Z d) (by simp [polys])
  simp [N₁,N₂,E₁,E₂,J,Y,Z,D,F,A] at i j k a b c f g
  obtain ⟨p,⟨⟨w,_,r⟩,s,e,n,t₀⟩,q₀,q₁,q₂⟩ := h
  exact ⟨p,⟨⟨w,o,i r⟩,j s,k e,a n,b t₀⟩,c q₀,f q₁,g q₂⟩

theorem finite_image (d : Values) (m : Mode) :
    d.attainable m ↔ ∃ r ∈ samples d, d.feasible r m := by
  rw [Values.chart]
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,j,o,t⟩ := intervals h
    exact ⟨y,j,transfer h o t⟩
  rintro ⟨r,_,s⟩
  exact ⟨r,s⟩

end Test

end TriangleRegions
