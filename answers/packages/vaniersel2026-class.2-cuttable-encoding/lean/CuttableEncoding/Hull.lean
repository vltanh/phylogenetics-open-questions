module

public import CuttableEncoding.FourPoint
public import CuttableEncoding.KernelDefs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Probe

open SimpleGraph Kernel
open scoped BigOperators

variable {V W I : Type}

variable {G : SimpleGraph V} {H : SimpleGraph W} {a b c x y : V} {u v : W}

def Line (G : SimpleGraph V) (x a b : V) :=
  G.Reachable x a ∧ G.Reachable x b ∧ G.dist a b = G.dist x a + G.dist x b

def Spans (G : SimpleGraph V) (f : I → V) := ∀ x, ∃ i j, Line G x (f i) (f j)

lemma Line.far (h : Line G x a b) (acy : G.IsAcyclic) (y : V) :
    G.edist x y + G.edist x a = G.edist y a ∨ G.edist x y + G.edist x b = G.edist y b := by
  obtain ⟨ra,rb,e⟩ := h
  by_cases r : G.Reachable x y
  · rw [← r.coe_dist_eq_edist,← ra.coe_dist_eq_edist,← rb.coe_dist_eq_edist,
      ← (r.symm.trans ra).coe_dist_eq_edist, ← (r.symm.trans rb).coe_dist_eq_edist,
      ← Nat.cast_add,← Nat.cast_add,Nat.cast_inj,Nat.cast_inj,
      dist_comm (u := y) (v := a),dist_comm (u := y) (v := b)]
    rcases through_other acy ra rb r e with e|e
    · exact Or.inl (by omega)
    exact Or.inr (by omega)
  left
  have no : ¬G.Reachable y a := fun h => r (ra.trans h.symm)
  simp [edist_eq_top_of_not_reachable r,edist_eq_top_of_not_reachable no]

lemma extend_away [Fintype V] {K : Kernel V I} (reg : K.Regular)
    {a b : V} (r : K.rest.Reachable a b) :
    ∃ i t, Line K.rest b a (K.pin i t) := by
  classical
  let G := K.rest
  let S := Finset.univ.filter (fun v => Line G b a v)
  have mem : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,r.symm,.refl _,
    by simp [dist_comm]⟩
  obtain ⟨v,hv,mx⟩ := Finset.exists_max_image S (fun v => G.dist a v) ⟨b,mem⟩
  obtain ⟨ra,rv,e⟩ := (Finset.mem_filter.mp hv).2
  rcases reg.2.2 v with ⟨i,t,rfl⟩|⟨p,q,hp,hq,pq⟩
  · exact ⟨i,t,ra,rv,e⟩
  have step : ∃ z, G.Adj v z ∧ G.dist a z = G.dist a v + 1 := by
    by_cases he : v = a
    · subst a
      exact ⟨_,hp,by simp [G,dist_eq_one_iff_adj.mpr hp]⟩
    obtain ⟨u,hu⟩ := exists_toward (rv.symm.trans ra) he
    obtain ⟨z,hz,ne⟩ : ∃ z, G.Adj v z ∧ u ≠ z := by
      by_cases ez : u = p
      · exact ⟨q,hq,ez ▸ pq⟩
      exact ⟨p,hp,ez⟩
    have t : Toward G v z z := ⟨hz,hz.reachable,by simp [dist_eq_one_iff_adj.mpr hz]⟩
    exact ⟨z,hz,by rw [different_dirs reg.2.1 hu t ne,dist_eq_one_iff_adj.mpr hz,dist_comm]⟩
  obtain ⟨z,hz,ez⟩ := step
  have q1 := rv.dist_triangle_left z
  rw [dist_eq_one_iff_adj.mpr hz] at q1
  have q2 := ra.symm.dist_triangle_left z
  rw [dist_comm (u := a) (v := b)] at q2
  have hz' := mx z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ra,rv.trans hz.reachable,
    show G.dist a z = G.dist b a + G.dist b z by omega⟩)
  exact (show False by omega).elim

lemma spans [Fintype V] {K : Kernel V I} (reg : K.Regular) :
    Spans K.rest (fun t : I × Bool => K.pin t.1 t.2) := by
  intro x
  obtain ⟨i,a,_,r,_⟩ := extend_away reg (SimpleGraph.Reachable.refl (G := K.rest) x)
  obtain ⟨j,b,h⟩ := extend_away reg r.symm
  exact ⟨(i,a),(j,b),h⟩

lemma locate (r : G.Reachable a b) (n : ℕ) (h : n ≤ G.dist a b) :
    ∃ x, Line G x a b ∧ G.dist x a = n := by
  induction n generalizing a with
  | zero => exact ⟨a,⟨.refl _,r,by simp⟩,dist_self⟩
  | succ n ih =>
    have ne : a ≠ b := by rintro rfl; simp at h
    obtain ⟨i,hi⟩ := exists_toward r ne
    obtain ⟨e,_,eq⟩ := hi
    obtain ⟨x,⟨rx,rb,ex⟩,dx⟩ := ih (e.reachable.symm.trans r) (by omega)
    have le := rx.dist_triangle_left a
    rw [dist_eq_one_iff_adj.mpr e.symm] at le
    have ge := (rx.trans e.reachable.symm).symm.dist_triangle_left b
    rw [dist_comm (u := a) (v := x)] at ge
    exact ⟨x,⟨rx.trans e.reachable.symm,rb,by omega⟩,by omega⟩

lemma compare_far {a' b' : W} (acy : G.IsAcyclic) (h : Line G x a b)
    (ea : G.edist x a = H.edist u a') (eb : G.edist x b = H.edist u b')
    (fa : G.edist y a = H.edist v a') (fb : G.edist y b = H.edist v b') :
    G.edist x y ≤ H.edist u v := by
  rcases h.far acy y with e|e
  · apply (ENat.add_le_add_iff_right (edist_ne_top_iff_reachable.mpr h.1)).mp
    rw [e,fa,ea,edist_comm (G := H) (u := u) (v := v)]
    exact SimpleGraph.edist_triangle
  apply (ENat.add_le_add_iff_right (edist_ne_top_iff_reachable.mpr h.2.1)).mp
  rw [e,fb,eb,edist_comm (G := H) (u := u) (v := v)]
  exact SimpleGraph.edist_triangle

def Agree (G : SimpleGraph V) (H : SimpleGraph W) (f : I → V) (g : I → W) (x : V) (u : W) :=
  ∀ i, G.edist x (f i) = H.edist u (g i)

lemma place (ag : G.IsAcyclic) (ah : H.IsAcyclic) {f : I → V} {g : I → W}
    (sg : Spans G f) (mask : ∀ i j, G.edist (f i) (f j) = H.edist (g i) (g j))
    (x : V) : ∃ u, Agree G H f g x u := by
  obtain ⟨i,j,h⟩ := sg x
  obtain ⟨ri,rj,eq⟩ := h
  have r : H.Reachable (g i) (g j) := edist_ne_top_iff_reachable.mp
    (by rw [←mask]; exact edist_ne_top_iff_reachable.mpr (ri.symm.trans rj))
  have len : H.dist (g i) (g j) = G.dist x (f i) + G.dist x (f j) :=
    (congrArg ENat.toNat (mask i j).symm).trans eq
  obtain ⟨u,w,e⟩ := locate r (G.dist x (f i)) (by omega)
  have ea : G.edist x (f i) = H.edist u (g i) := by
    rw [←ri.coe_dist_eq_edist,← w.1.coe_dist_eq_edist,e]
  have eb : G.edist x (f j) = H.edist u (g j) := by
    rw [←rj.coe_dist_eq_edist,← w.2.1.coe_dist_eq_edist,Nat.cast_inj]
    have := w.2.2
    omega
  exact ⟨u,fun k => le_antisymm
    (compare_far ag ⟨ri,rj,eq⟩ ea eb (mask k i) (mask k j))
    (compare_far ah w ea.symm eb.symm (mask k i).symm (mask k j).symm)⟩

lemma agree_dist (ag : G.IsAcyclic) (ah : H.IsAcyclic) {f : I → V} {g : I → W}
    (sg : Spans G f) (sh : Spans H g) (ex : Agree G H f g x u) (ey : Agree G H f g y v) :
    G.edist x y = H.edist u v := by
  obtain ⟨i,j,h⟩ := sg x
  obtain ⟨k,l,h'⟩ := sh u
  exact le_antisymm (compare_far ag h (ex i) (ex j) (ey i) (ey j))
    (compare_far ah h' (ex k).symm (ex l).symm (ey k).symm (ey l).symm)

lemma extend_map (ag : G.IsAcyclic) (ah : H.IsAcyclic) {f : I → V} {g : I → W}
    (sg : Spans G f) (sh : Spans H g) (mask : ∀ i j, G.edist (f i) (f j) = H.edist (g i) (g j)) :
    ∃ e : V ≃ W, (∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)) ∧ ∀ i, e (f i) = g i := by
  choose t ht using place ag ah sg mask
  have link (x : V) (u : W) (hu : Agree G H f g x u) : t x = u :=
    edist_eq_zero_iff.mp ((agree_dist ag ah sg sh (ht x) hu).symm.trans edist_self)
  have inj : Function.Injective t := by
    intro x y e
    have h := agree_dist ag ah sg sh (ht x) (ht y)
    rw [e,edist_self] at h
    exact edist_eq_zero_iff.mp h
  have sur : Function.Surjective t := by
    intro u
    obtain ⟨x,h⟩ := place ah ag sh (fun i j => (mask i j).symm) u
    exact ⟨_,link x u (fun i => (h i).symm)⟩
  refine ⟨Equiv.ofBijective t ⟨inj,sur⟩,fun x y => ?_,fun i => link _ _ (mask i)⟩
  change G.Adj x y ↔ H.Adj (t x) (t y)
  rw [← edist_eq_one_iff_adj,← edist_eq_one_iff_adj,agree_dist ag ah sg sh (ht x) (ht y)]

end Probe

end CuttableEncodingProof
