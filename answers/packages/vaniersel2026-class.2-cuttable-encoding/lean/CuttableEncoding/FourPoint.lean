module

public import CuttableEncoding.Fork

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Probe

open SimpleGraph
open scoped BigOperators

variable {V W I : Type}

variable {G : SimpleGraph V} {a b c d v : V}

lemma through_other (acy : G.IsAcyclic) (ra : G.Reachable v a) (rb : G.Reachable v b)
    (rx : G.Reachable v c) (ab : G.dist a b = G.dist v a + G.dist v b) :
    G.dist a c = G.dist v a + G.dist v c ∨ G.dist b c = G.dist v b + G.dist v c := by
  by_cases ha : v = a
  · subst a
    exact Or.inl (by simp)
  by_cases hb : v = b
  · subst b
    exact Or.inr (by simp)
  exact or_iff_not_imp_left.mpr (fork_other acy ra rb rx ha hb ab)

lemma median [Fintype V] (acy : G.IsAcyclic) (rab : G.Reachable a b) (rac : G.Reachable a c) :
    ∃ v, G.Reachable v a ∧ G.dist a b = G.dist v a + G.dist v b ∧
      G.dist a c = G.dist v a + G.dist v c ∧ G.dist b c = G.dist v b + G.dist v c := by
  classical
  let S := Finset.univ.filter (fun v => G.Reachable v a)
  have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl _⟩
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S
    (fun v => G.dist v a + G.dist v b + G.dist v c) ⟨a,ha⟩
  have ra := (Finset.mem_filter.mp hv).2
  have rb := ra.trans rab
  have rc := ra.trans rac
  have unique (i : V) (h : G.Adj v i) :
      ¬ ((G.dist v a = G.dist i a + 1 ∧ G.dist v b = G.dist i b + 1) ∨
        (G.dist v a = G.dist i a + 1 ∧ G.dist v c = G.dist i c + 1) ∨
        (G.dist v b = G.dist i b + 1 ∧ G.dist v c = G.dist i c + 1)) := by
    have hle := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.reachable.symm.trans ra⟩)
    have pa := h.reachable.symm.dist_triangle_left a
    have pb := h.reachable.symm.dist_triangle_left b
    have pc := h.reachable.symm.dist_triangle_left c
    have he := dist_eq_one_iff_adj.mpr h.symm
    omega
  have split {x y : V} (rx : G.Reachable v x) (ry : G.Reachable v y)
      (notBoth : ∀ i, G.Adj v i → G.dist v x = G.dist i x + 1 →
        G.dist v y = G.dist i y + 1 → False) : G.dist x y = G.dist v x + G.dist v y := by
    by_cases hx : v = x
    · subst x
      simp
    by_cases hy : v = y
    · subst y
      simp [dist_comm]
    obtain ⟨i,hi⟩ := exists_toward rx hx
    obtain ⟨j,hj⟩ := exists_toward ry hy
    apply different_dirs acy hi hj
    rintro rfl
    exact notBoth _ hi.1 hi.2.2 hj.2.2
  refine ⟨v,ra,split ra rb ?_,split ra rc ?_,split rb rc ?_⟩
  · exact fun i hi a b => unique i hi (Or.inl ⟨a,b⟩)
  · exact fun i hi a c => unique i hi (Or.inr (Or.inl ⟨a,c⟩))
  exact fun i hi b c => unique i hi (Or.inr (Or.inr ⟨b,c⟩))

lemma four [Fintype V] (acy : G.IsAcyclic) (rab : G.Reachable a b)
    (rac : G.Reachable a c) (rad : G.Reachable a d) :
    G.dist a b + G.dist c d ≤ max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) := by
  obtain ⟨v,ra,h1,h2,h3⟩ := median acy rab rac
  have le := (ra.trans rac).symm.dist_triangle_left d
  rw [dist_comm (u := c) (v := v)] at le
  rcases through_other acy ra (ra.trans rab) (ra.trans rad) h1 with e|e <;> omega

lemma finite_lt {x y : V} {z : ℕ∞} (h : G.edist x y < z) : G.Reachable x y :=
  edist_ne_top_iff_reachable.mp (lt_of_lt_of_le h le_top).ne

lemma preferred [Fintype V] (acy : G.IsAcyclic)
    (hx : G.edist a c < G.edist b c) (hy : G.edist b d < G.edist a d)
    (rab : G.Reachable a b) :
    G.dist a b + G.dist c d = G.dist a d + G.dist b c := by
  have rac := finite_lt hx
  have rbd := finite_lt hy
  have rad := rab.trans rbd
  have rbc := rab.symm.trans rac
  rw [← rac.coe_dist_eq_edist,← rbc.coe_dist_eq_edist,ENat.natCast_lt_natCast] at hx
  rw [← rbd.coe_dist_eq_edist,← rad.coe_dist_eq_edist,ENat.natCast_lt_natCast] at hy
  have h := four acy rab rac rad
  have k := four acy rad rab rac
  rw [dist_comm (u := d) (v := b),dist_comm (u := d) (v := c)] at k
  omega

lemma same_side [Fintype V] [Fintype W] {H : SimpleGraph W} {a' b' c' d' : W}
    (acy : G.IsAcyclic) (acy' : H.IsAcyclic)
    (hc : G.edist a c < G.edist b c) (hd : G.edist a d < G.edist b d)
    (ab : G.edist a b = H.edist a' b') (cd : G.edist c d = H.edist c' d')
    (ac : G.edist a c = H.edist a' c') (bc : G.edist b c = H.edist b' c')
    (ad : G.edist a d = H.edist b' d') (bd : G.edist b d = H.edist a' d') : False := by
  have hc' : H.edist a' c' < H.edist b' c' := by rw [←ac,←bc]; exact hc
  have hd' : H.edist b' d' < H.edist a' d' := by rw [←ad,←bd]; exact hd
  have rac := finite_lt hc
  have rad := finite_lt hd
  have rac' := finite_lt hc'
  have rbd' := finite_lt hd'
  have rcd := rac.symm.trans rad
  have rcd' : H.Reachable c' d' := edist_ne_top_iff_reachable.mp
    (by rw [←cd]; exact edist_ne_top_iff_reachable.mpr rcd)
  have rab' := (rac'.trans rcd').trans rbd'.symm
  have rab : G.Reachable a b := edist_ne_top_iff_reachable.mp
    (by rw [ab]; exact edist_ne_top_iff_reachable.mpr rab')
  have h := preferred acy' hc' hd' rab'
  have e := four acy rab rac rad
  have rbc := rab.symm.trans rac
  have rbd := rab.symm.trans rad
  rw [←rac.coe_dist_eq_edist,←rbc.coe_dist_eq_edist,ENat.natCast_lt_natCast] at hc
  rw [←rad.coe_dist_eq_edist,←rbd.coe_dist_eq_edist,ENat.natCast_lt_natCast] at hd
  rw [←rab.coe_dist_eq_edist,←rab'.coe_dist_eq_edist,Nat.cast_inj] at ab
  rw [←rcd.coe_dist_eq_edist,←rcd'.coe_dist_eq_edist,Nat.cast_inj] at cd
  rw [←rbc.coe_dist_eq_edist,←(rab'.symm.trans rac').coe_dist_eq_edist,Nat.cast_inj] at bc
  rw [←rbd.coe_dist_eq_edist,←(rab'.trans rbd').coe_dist_eq_edist,Nat.cast_inj] at bd
  omega

lemma follows [Fintype V] (acy : G.IsAcyclic)
    (h : G.edist a c = G.edist b d) (k : G.edist b c = G.edist a d)
    (lt : G.edist a c < G.edist b c) (lv : G.edist a v < G.edist b v) :
    G.edist c v < G.edist d v := by
  have ld : G.edist b d < G.edist a d := by rw [←h,←k]; exact lt
  have ac := finite_lt lt
  have av := finite_lt lv
  have bd := finite_lt ld
  by_cases ab : G.Reachable a b
  · have bc := ab.symm.trans ac
    have bv := ab.symm.trans av
    have ad := ab.trans bd
    have top := preferred acy lv ld ab
    have le := four acy ab ac av
    rw [dist_comm (u := v) (v := d)] at top
    rw [← bc.coe_dist_eq_edist,← ad.coe_dist_eq_edist,Nat.cast_inj] at k
    rw [← ac.coe_dist_eq_edist,← bc.coe_dist_eq_edist,ENat.natCast_lt_natCast] at lt
    rw [← av.coe_dist_eq_edist,← bv.coe_dist_eq_edist,ENat.natCast_lt_natCast] at lv
    rw [← (ac.symm.trans av).coe_dist_eq_edist,← (bd.symm.trans bv).coe_dist_eq_edist,
      ENat.natCast_lt_natCast]
    omega
  have ndv : ¬G.Reachable d v := fun e => ab ((av.trans e.symm).trans bd.symm)
  rw [edist_eq_top_of_not_reachable ndv,← (ac.symm.trans av).coe_dist_eq_edist]
  exact ENat.natCast_lt_top _

end Probe

end CuttableEncodingProof
