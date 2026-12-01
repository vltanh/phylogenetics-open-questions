module
public import LinearQuartets.WitnessEmbeddings

@[expose] public section
namespace LinearQuartets
open Finset
set_option autoImplicit false

/-- A free witness chart agrees with every clean chart containing its hole.
The other chart need not have a globally free witness. -/
theorem witness_chart_coherent {n : ℕ} (P : PartialSystem n) (hl : LocalThree P)
    (c : Cell n) (hp : P c = none) (x : Fin n) (hw : FreeWitness P c x)
    (e : Scope 5 n) (he : taxa e = insert x (taxa c))
    (f : Scope 5 n) (hf : CleanScope P f) (hcf : taxa c ⊆ taxa f)
    (A B : System 5) (hA : TreeLike A ∧ Extends A (partialPull P e))
    (hB : TreeLike B ∧ Extends B (partialPull P f))
    (ca cb : Cell 5) (hca : ca.trans e = c) (hcb : cb.trans f = c) :
    A ca = B cb := by
  have hce : taxa c ⊆ taxa e := by rw [he]; exact subset_insert _ _
  have hxe : x ∈ taxa e := by rw [he]; exact mem_insert_self _ _
  have hclean := witness_scope_clean P c x hw e hce hxe
  by_cases hxf : x ∈ taxa f
  · have hef : e = f := taxa_inj
      (he.trans (scope_eq_add_point c x hw.1 f hcf hxf).symm)
    subst f
    have hab := local_five_unique (partialPull P e) hclean A B hA.1 hB.1 hA.2 hB.2
    have habc : ca = cb := trans_scope_injective e (hca.trans hcb.symm)
    simpa only [habc] using congrFun hab cb
  · obtain ⟨g,hg⟩ := add_point_scope f x hxf
    have hfg : taxa f ⊆ taxa g := by rw [hg]; exact subset_insert _ _
    have hcg : taxa c ⊆ taxa g := hcf.trans hfg
    have heg : taxa e ⊆ taxa g := by rw [he,hg]; exact insert_subset_insert x hcf
    have holes : ∀ d : Cell n, taxa d ⊆ taxa g → P d = none → d = c := by
      intro d hd hpd
      have hxd := hw.2 d hpd (four_inter_ge_two g (by decide) c d hcg hd)
      have hdf : taxa d ⊆ taxa f := by
        intro z hz
        have hh := hd hz
        rw [hg] at hh
        rcases mem_insert.mp hh with rfl | hh
        · exact (hxd hz).elim
        · exact hh
      exact clean_support_unique P f hf d c hdf hcf hpd hp
    obtain ⟨cg,hcgEq⟩ := factor_embedding c g hcg
    have hu : ∀ a b : Cell 6, partialPull P g a = none →
        partialPull P g b = none → a = b := by
      intro a b ha hb
      apply trans_scope_injective g
      exact (holes _ (taxa_trans_subset a g) ha).trans
        (holes _ (taxa_trans_subset b g) hb).symm
    have hm : ∃ a, partialPull P g a = none := by
      refine ⟨cg,?_⟩
      simpa only [partialPull,hcgEq] using hp
    obtain ⟨W,hW,heW⟩ := local_six_exists (partialPull P g) (hl.2 g) hu hm
    obtain ⟨de,hde⟩ := factor_embedding e g heg
    obtain ⟨df,hdf⟩ := factor_embedding f g hfg
    have hAW := local_five_unique (partialPull P e) hclean A (pull W de)
      hA.1 (pull_treeLike W de hW) hA.2 (restrict_extension P g e de hde W heW)
    have hBW := local_five_unique (partialPull P f) hf B (pull W df)
      hB.1 (pull_treeLike W df hW) hB.2 (restrict_extension P g f df hdf W heW)
    have hcoords : ca.trans de = cb.trans df := by
      apply trans_scope_injective g
      change ca.trans (de.trans g) = cb.trans (df.trans g)
      rw [hde,hdf,hca,hcb]
    rw [hAW,hBW]
    exact congrArg W hcoords

/-- Independently filling holes from their free witnesses produces one table
that agrees with every compatible clean five-scope. -/
theorem witness_clean_fill {n : ℕ} (P : PartialSystem n)
    (hP : WitnessHoles P) (hl : LocalThree P) : ∃ Q : System n, CleanFill P Q := by
  classical
  have hex : ∀ c : Cell n, P c = none →
      ∃ x : Fin n, ∃ e : Scope 5 n, ∃ d : Cell 5, ∃ W : System 5,
        FreeWitness P c x ∧ taxa e = insert x (taxa c) ∧ d.trans e = c ∧
        TreeLike W ∧ Extends W (partialPull P e) := by
    intro c hp
    obtain ⟨x,hx⟩ := hP c hp
    obtain ⟨e,he⟩ := add_point_scope c x hx.1
    have hc : taxa c ⊆ taxa e := by rw [he]; exact subset_insert _ _
    have hxe : x ∈ taxa e := by rw [he]; exact mem_insert_self _ _
    obtain ⟨d,hd⟩ := factor_embedding c e hc
    obtain ⟨W,hW,heW⟩ := local_five_exists (partialPull P e) (hl.1 e)
      (witness_scope_clean P c x hx e hc hxe)
    exact ⟨x,e,d,W,hx,he,hd,hW,heW⟩
  choose x e d W hw he hd ht hext using hex
  let Q : System n := fun c => if hp : P c = none then W c hp (d c hp) else (P c).getD 0
  have hQP : Extends Q P := by
    intro c v hv
    simp [Q,hv]
  refine ⟨Q,hQP,?_⟩
  intro f hf B hB heB
  funext b
  let c := b.trans f
  change Q c = B b
  cases hp : P c with
  | some v =>
      have hb : B b = v := heB b v hp
      exact (hQP c v hp).trans hb.symm
  | none =>
      have hq : Q c = W c hp (d c hp) := by simp [Q,hp]
      rw [hq]
      exact witness_chart_coherent P hl c hp (x c hp) (hw c hp)
        (e c hp) (he c hp) f hf (taxa_trans_subset b f)
        (W c hp) B ⟨ht c hp,hext c hp⟩ ⟨hB,heB⟩ (d c hp) b (hd c hp) rfl

theorem clean_fill_star_agreement {n : ℕ} (P : PartialSystem n) (Q : System n)
    (hq : CleanFill P Q) (g : Scope 6 n) (x : Fin n) (hx : x ∈ taxa g)
    (havoid : ∀ c, taxa c ⊆ taxa g → P c = none → x ∉ taxa c)
    (V : System 6) (hV : TreeLike V) (heV : Extends V (partialPull P g)) :
    pull Q g = V := by
  funext c
  cases hp : P (c.trans g) with
  | some v => exact (hq.1 _ v hp).trans (heV c v hp).symm
  | none =>
      have hxc := havoid (c.trans g) (taxa_trans_subset c g) hp
      obtain ⟨f,hf⟩ := add_point_scope (c.trans g) x hxc
      have hfg : taxa f ⊆ taxa g := by
        rw [hf]
        exact insert_subset hx (taxa_trans_subset c g)
      have hxf : x ∈ taxa f := by rw [hf]; exact mem_insert_self _ _
      have hcf : taxa (c.trans g) ⊆ taxa f := by rw [hf]; exact subset_insert _ _
      obtain ⟨d,hd⟩ := factor_embedding f g hfg
      obtain ⟨b,hb⟩ := factor_embedding (c.trans g) f hcf
      have hh := hq.2 f (anchored_scope_clean P g x havoid f hfg hxf)
        (pull V d) (pull_treeLike V d hV) (restrict_extension P g f d hd V heV)
      have hbc : b.trans d = c := by
        apply trans_scope_injective g
        change b.trans (d.trans g) = c.trans g
        rw [hd,hb]
      have hv := congrFun hh b
      change Q (b.trans f) = V (b.trans d) at hv
      simpa only [pull,hb,hbc] using hv

theorem anchored_scope_extension {n : ℕ} (P : PartialSystem n) (hl : LocalThree P)
    (g : Scope 6 n) (x : Fin n) (hx : x ∈ taxa g)
    (havoid : ∀ c, taxa c ⊆ taxa g → P c = none → x ∉ taxa c) : LocalExtension P g := by
  obtain ⟨a,ha⟩ := (mem_taxa g x).mp hx
  apply local_six_anchor_exists (partialPull P g) (hl.2 g) a
  intro c hc hmem
  obtain ⟨i,hi⟩ := (mem_taxa c a).mp hmem
  apply havoid (c.trans g) (taxa_trans_subset c g) hc
  apply (mem_taxa _ _).mpr
  refine ⟨i,?_⟩
  change g (c i) = x
  rw [hi,ha]

/-- The general completion theorem uses only the missing-support witness
condition and triples inside five- or six-taxon restrictions. -/
theorem witness_local_completion {n : ℕ} (P : PartialSystem n)
    (hP : WitnessHoles P) (hl : LocalThree P) :
    ∃ Q : System n, TreeLike Q ∧ Extends Q P := by
  classical
  obtain ⟨Q,hQ⟩ := witness_clean_fill P hP hl
  refine ⟨Q,?_,hQ.1⟩
  intro f
  have ht : TreeLike (pull Q f) := by
    by_cases hf : CleanScope P f
    · obtain ⟨V,hV,heV⟩ := local_five_exists (partialPull P f) (hl.1 f) hf
      rw [hQ.2 f hf V hV heV]
      exact hV
    · have hm : ∃ c : Cell 5, partialPull P f c = none := by
        by_contra hm
        apply hf
        intro a b ha hb
        exact (hm ⟨a,ha⟩).elim
      obtain ⟨c,hc⟩ := hm
      obtain ⟨x,hw⟩ := hP (c.trans f) hc
      have hxf : x ∉ taxa f := by
        intro hxf
        exact hf (witness_scope_clean P (c.trans f) x hw f (taxa_trans_subset c f) hxf)
      obtain ⟨g,hg⟩ := add_point_scope f x hxf
      have hfg : taxa f ⊆ taxa g := by rw [hg]; exact subset_insert _ _
      have hxg : x ∈ taxa g := by rw [hg]; exact mem_insert_self _ _
      have havoid : ∀ d, taxa d ⊆ taxa g → P d = none → x ∉ taxa d := by
        intro d hd hpd
        exact hw.2 d hpd (four_inter_ge_two g (by decide) (c.trans f) d
          ((taxa_trans_subset c f).trans hfg) hd)
      obtain ⟨V,hV,heV⟩ := anchored_scope_extension P hl g x hxg havoid
      have hglue := clean_fill_star_agreement P Q hQ g x hxg havoid V hV heV
      obtain ⟨d,hd⟩ := factor_embedding f g hfg
      have heq : pull Q f = pull V d := by
        funext b
        have hh := congrFun hglue (b.trans d)
        change Q (b.trans (d.trans g)) = V (b.trans d) at hh
        simpa only [pull,hd] using hh
      rw [heq]
      exact pull_treeLike V d hV
  obtain ⟨r,hr⟩ := ht (OrderEmbedding.refl (Fin 5))
  exact ⟨r,by simpa only [row,pull] using hr⟩

theorem witness_completion_unique {n : ℕ} (P : PartialSystem n) (hP : WitnessHoles P)
    (Q R : System n) (hQ : TreeLike Q) (hR : TreeLike R)
    (heQ : Extends Q P) (heR : Extends R P) : Q = R := by
  funext c
  cases hp : P c with
  | some v => exact (heQ c v hp).trans (heR c v hp).symm
  | none =>
      obtain ⟨x,hw⟩ := hP c hp
      obtain ⟨e,he⟩ := add_point_scope c x hw.1
      have hc : taxa c ⊆ taxa e := by rw [he]; exact subset_insert _ _
      have hx : x ∈ taxa e := by rw [he]; exact mem_insert_self _ _
      obtain ⟨d,hd⟩ := factor_embedding c e hc
      have hh := local_five_unique (partialPull P e) (witness_scope_clean P c x hw e hc hx)
        (pull Q e) (pull R e) (pull_treeLike Q e hQ) (pull_treeLike R e hR)
        (pull_extends Q P e heQ) (pull_extends R P e heR)
      have hv := congrFun hh d
      simpa only [pull,hd] using hv

theorem witness_completion_iff_local_three {n : ℕ} (hn : 5 ≤ n) (P : PartialSystem n)
    (hP : WitnessHoles P) :
    (∃! Q : System n, TreeLike Q ∧ Extends Q P) ↔ LocalThree P := by
  constructor
  · rintro ⟨Q,hQ,_⟩
    exact threeCompatible_local P (extension_threeCompatible P Q hQ.1 hQ.2)
  · intro hl
    obtain ⟨Q,hQ⟩ := witness_local_completion P hP hl
    refine ⟨Q,hQ,?_⟩
    intro R hR
    exact witness_completion_unique P hP R Q hR.1 hQ.1 hR.2 hQ.2

theorem witness_completion_iff_three {n : ℕ} (hn : 5 ≤ n) (P : PartialSystem n)
    (hP : WitnessHoles P) :
    (∃! Q : System n, TreeLike Q ∧ Extends Q P) ↔ ThreeCompatible P := by
  constructor
  · rintro ⟨Q,hQ,_⟩
    exact extension_threeCompatible P Q hQ.1 hQ.2
  · intro ht
    exact (witness_completion_iff_local_three hn P hP).mpr (threeCompatible_local P ht)

end LinearQuartets
