module

public import RestrictedLCA.Normal

@[expose] public noncomputable section

open RestrictedLCA
open scoped Classical

namespace RestrictedLCAProof

variable {X : Type} {C : Set (Set X)} {A B D U : Set X}

lemma touch_swap (h : Touch A B) : Touch B A :=
  ⟨by rw [Set.inter_comm]; exact h.1, h.2.2, h.2.1⟩

lemma touch_dom (h : LevelLaw C) (ha : A ∈ C) (hb : B ∈ C) (hd : D ∈ C)
    (ht : Touch A B) (x : X) (hx : x ∈ A) (hx' : x ∉ B) (hxd : x ∈ D)
    (hna : ¬D ⊆ A) : A ⊆ D := by
  by_contra hn
  have htd : Touch A D := ⟨⟨x, hx, hxd⟩, hn, hna⟩
  have hmem : x ∈ A ∩ B := (h A ha B hb D hd ht htd).symm ▸ (show x ∈ A ∩ D from ⟨hx,hxd⟩)
  exact hx' hmem.2

theorem overlap_fork {X : Type} (C : Set (Set X)) (h : LevelLaw C)
    (U A B : Set X) (ha : A ∈ C) (hb : B ∈ C) (ha' : A ⊂ U) (hb' : B ⊂ U)
    (ht : Touch A B) (a b : X) (haa : a ∈ A) (hbb : b ∈ B)
    (hu : ClusterJoin C a b U) : Fork C U A B := by
  refine ⟨ha,hb,ha',hb',?_⟩
  intro P Q D hp hq hd
  have hp' := side_low hp
  have hq' := side_high hq
  obtain ⟨x,hxp,hxb⟩ := Set.not_subset.mp hp'.2
  obtain ⟨y,hyq,hya⟩ := Set.not_subset.mp hq'.2
  have hxd : x ∈ D := hd.2.1 hxp
  have hyd : y ∈ D := hd.2.2.1 hyq
  have had := touch_dom h ha hb hd.1 ht x (hp'.1 hxp) hxb hxd (fun h' => hya (h' hyd))
  have hbd := touch_dom h hb ha hd.1 (touch_swap ht) y (hq'.1 hyq) hya hyd (fun h' => hxb (h' hxd))
  exact le_antisymm (hd.2.2.2 U hu.1 (hp'.1.trans ha'.1) (hq'.1.trans hb'.1))
    (hu.2.2.2 D hd.1 (Set.singleton_subset_iff.mpr (had haa))
      (Set.singleton_subset_iff.mpr (hbd hbb)))

theorem third_side {X : Type} (C : Set (Set X)) (h : LevelLaw C)
    (U A B S : Set X) (fork : Fork C U A B) (hs : S ∈ C) (ht : Touch A B)
    (has : Touch A S)
    (x y : X) (P : Set X) (hx : x ∈ A) (hy : y ∈ B)
    (hp : ClusterJoin C x y P) (hpu : P ⊂ U)
    (Z : Set X) (hz : Z ⊆ P) (hne : ∀ z ∈ Z, z ∉ S) :
    ∃ d : Bool, ∀ z ∈ Z, Side A B ({z} : Set X) d := by
  have hk : A ∩ B ⊆ S := by rw [h _ fork.1 _ fork.2.1 _ hs ht has]; exact Set.inter_subset_right
  by_cases hxb : x ∈ B
  · have hpb := hp.2.2.2 B fork.2.1 (Set.singleton_subset_iff.mpr hxb)
      (Set.singleton_subset_iff.mpr hy)
    refine ⟨true, fun z hzz => ⟨Set.singleton_subset_iff.mpr (hpb (hz hzz)), ?_⟩⟩
    intro hza
    exact hne z hzz (hk ⟨Set.singleton_subset_iff.mp hza, hpb (hz hzz)⟩)
  have hya : y ∈ A := by
    by_contra hn
    have he := fork.2.2.2.2 {x} {y} P
      ⟨Set.singleton_subset_iff.mpr hx, fun h => hxb (Set.singleton_subset_iff.mp h)⟩
      ⟨Set.singleton_subset_iff.mpr hy, fun h => hn (Set.singleton_subset_iff.mp h)⟩ hp
    exact hpu.ne he
  have hpa := hp.2.2.2 A fork.1 (Set.singleton_subset_iff.mpr hx)
    (Set.singleton_subset_iff.mpr hya)
  refine ⟨false, fun z hzz => ⟨Set.singleton_subset_iff.mpr (hpa (hz hzz)), ?_⟩⟩
  intro hzb
  exact hne z hzz (hk ⟨hpa (hz hzz), Set.singleton_subset_iff.mp hzb⟩)

theorem gall_cover {X : Type} [Finite X] (C : Set (Set X)) (h : LevelLaw C)
    (hg : GallLaw C) (U P Q : Set X) (a b t : X) (hu : ClusterJoin C a b U)
    (hp : ClusterJoin C a t P) (hq : ClusterJoin C b t Q) (hp' : P ⊂ U) (hq' : Q ⊂ U) :
    ∃ A B, Fork C U A B ∧ Side A B {a} false ∧ Side A B {b} true ∧
      ∀ D ∈ C, D ⊂ U → t ∈ D → D ⊆ A ∨ D ⊆ B := by
  obtain ⟨A, ha, ha', hpa, ma⟩ := upper_cluster C U P hp.1 hp'
  obtain ⟨B, hb, hb', hqb, mb⟩ := upper_cluster C U Q hq.1 hq'
  have haa : a ∈ A := hpa (Set.singleton_subset_iff.mp hp.2.1)
  have hbb : b ∈ B := hqb (Set.singleton_subset_iff.mp hq.2.1)
  have hta : t ∈ A := hpa (Set.singleton_subset_iff.mp hp.2.2.1)
  have htb : t ∈ B := hqb (Set.singleton_subset_iff.mp hq.2.2.1)
  have hba : b ∉ A := fun h => ha'.2 (hu.2.2.2 A ha (Set.singleton_subset_iff.mpr haa)
    (Set.singleton_subset_iff.mpr h))
  have hab : a ∉ B := fun h => hb'.2 (hu.2.2.2 B hb (Set.singleton_subset_iff.mpr h)
    (Set.singleton_subset_iff.mpr hbb))
  have ht : Touch A B := ⟨⟨t,hta,htb⟩, fun e => hab (e haa), fun e => hba (e hbb)⟩
  refine ⟨A,B,overlap_fork C h U A B ha hb ha' hb' ht a b haa hbb hu,
    ⟨Set.singleton_subset_iff.mpr haa, fun e => hab (Set.singleton_subset_iff.mp e)⟩,
    ⟨Set.singleton_subset_iff.mpr hbb, fun e => hba (Set.singleton_subset_iff.mp e)⟩,?_⟩
  intro D hd hd' htd
  by_contra! hn
  obtain ⟨hna,hnb⟩ := hn
  exact hg A ha B hb D hd ht ⟨⟨t,hta,htd⟩,fun e => hna (ma D hd hd' e),hna⟩
    ⟨⟨t,htb,htd⟩,fun e => hnb (mb D hd hd' e),hnb⟩

theorem gall_anchored {X : Type} (C : Set (Set X)) (U A B : Set X) (t : X)
    (hf : Fork C U A B) (cover : ∀ D ∈ C, D ⊂ U → t ∈ D → D ⊆ A ∨ D ⊆ B)
    (x y z : X)
    (hpair : ∀ w ∈ ({x,y,z} : Set X), ∃ D, ClusterJoin C w t D ∧ D ⊂ U)
    (hxz : ClusterJoin C x z U) (hyz : ClusterJoin C y z U) :
    ∃ d : Bool, Side A B {x} d ∧ Side A B {y} d ∧ Side A B {z} (!d) := by
  have hh (w : X) (hw : w ∈ ({x,y,z} : Set X)) : {w} ⊆ A ∨ {w} ⊆ B := by
    obtain ⟨D, hd, hd'⟩ := hpair w hw
    exact (cover D hd.1 hd' (Set.singleton_subset_iff.mp hd.2.2.1)).imp
      (Set.Subset.trans hd.2.1) (Set.Subset.trans hd.2.1)
  have ht := hh x (by simp)
  have hu := hh y (by simp)
  have ha := hf.2.2.1.not_ge
  have hb := hf.2.2.2.1.not_ge
  have h1 := hxz.2.2.2 A hf.1
  have h2 := hxz.2.2.2 B hf.2.1
  have h3 := hyz.2.2.2 A hf.1
  have h4 := hyz.2.2.2 B hf.2.1
  rcases hh z (by simp) with h | h
  · exact ⟨true, by simp only [Side]; grind⟩
  · exact ⟨false, by simp only [Side]; grind⟩

theorem intersection_join {X : Type} (C : Set (Set X)) (x y : X) (U : Set X)
    (h : ClusterJoin C x y U) : ClusterJoin (Intersections C) x y U := by
  refine ⟨Or.inl h.1,h.2.1,h.2.2.1,?_⟩
  rintro V (hv | ⟨A,ha,B,hb,_,rfl⟩) hx hy
  · exact h.2.2.2 V hv hx hy
  · exact Set.subset_inter (h.2.2.2 A ha (Set.Subset.trans hx Set.inter_subset_left)
        (Set.Subset.trans hy Set.inter_subset_left))
      (h.2.2.2 B hb (Set.Subset.trans hx Set.inter_subset_right)
        (Set.Subset.trans hy Set.inter_subset_right))

end RestrictedLCAProof
