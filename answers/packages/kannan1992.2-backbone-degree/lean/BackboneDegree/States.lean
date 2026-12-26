module
public import BackboneDegree.Defs
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

variable {a b : Fin r} {L : Finset (Finset (Fin n))} {D : Finset (Fin n)}

theorem mem_cross : a ∈ crosses c s ↔
    ∃ x ∈ s, ∃ y ∉ s, c x = a ∧ c y = a := by
  simp only [crosses,mem_inter,mem_image,mem_sdiff,mem_univ,true_and]
  constructor
  · rintro ⟨⟨x,hx,e⟩,y,hy,f⟩
    exact ⟨x,hx,y,hy,e,f⟩
  rintro ⟨x,hx,y,hy,e,f⟩
  exact ⟨⟨x,hx,e⟩,y,hy,f⟩

theorem one_cross (hr : 0 < r) : (crosses c s).card ≤ 1 ↔ ∃ a, crosses c s ⊆ {a} := by
  constructor
  · intro h
    by_cases hn : (crosses c s).Nonempty
    · obtain ⟨a,ha⟩ := hn
      exact ⟨a,fun x hx => mem_singleton.mpr (card_le_one.mp h _ hx _ ha)⟩
    exact ⟨⟨0,hr⟩,by rw [not_nonempty_iff_eq_empty.mp hn]; exact empty_subset _⟩
  rintro ⟨a,h⟩
  exact (card_le_card h).trans (by simp)

theorem same_side {x y : Fin n} (hs : s ∈ part L c a)
    (he : c x = c y) (hne : c x ≠ a) : x ∈ s ↔ y ∈ s := by
  have h := (mem_filter.mp hs).2
  constructor
  · exact fun hx => by
      by_contra hy
      exact hne (mem_singleton.mp (h (mem_cross.mpr ⟨x,hx,y,hy,rfl,he.symm⟩)))
  exact fun hy => by
    by_contra hx
    exact hne (mem_singleton.mp (h (mem_cross.mpr ⟨y,hy,x,hx,he.symm,rfl⟩)))

theorem drop_one (hd : spans L D) (hs : s ∈ L) (hc : 1 < (crosses c s).card)
    (a : Fin r) : ∃ E ⊆ D, E.card < D.card ∧ spans (part L c a) E := by
  have h : ¬crosses c s ⊆ {a} :=
    fun sub => Nat.not_le.mpr hc ((card_le_card sub).trans (by simp))
  obtain ⟨b,hb,ne⟩ := not_subset.mp h
  obtain ⟨x,hx,y,hy,ex,ey⟩ := mem_cross.mp hb
  obtain ⟨u,hu,hxu⟩ := hd x
  obtain ⟨v,hv,hyv⟩ := hd y
  have nv : v ≠ u := fun e => hy ((hyv s hs).mpr (e.symm ▸ (hxu s hs).mp hx))
  refine ⟨D.erase u,erase_subset _ _,card_erase_lt_of_mem hu,?_⟩
  intro z
  obtain ⟨w,hw,hzw⟩ := hd z
  by_cases he : w = u
  · subst w
    refine ⟨v,mem_erase.mpr ⟨nv,hv⟩,fun t ht => ?_⟩
    have ht' := (mem_filter.mp ht).1
    have eq := same_side ht (ex.trans ey.symm) (by rw [ex]; simpa using ne)
    exact (hzw _ ht').trans ((hxu _ ht').symm.trans (eq.trans (hyv _ ht')))
  exact ⟨w,mem_erase.mpr ⟨he,hw⟩,fun t ht => hzw t (mem_filter.mp ht).1⟩

theorem anchors (c : Fin n → Fin r) (hr : r ≤ D.card) :
    ∃ F ⊆ D, F.card = r ∧ ∀ x ∈ D, ∃ y ∈ F, c x = c y := by
  have h (a : ↥(D.image c)) := mem_image.mp a.property
  choose f hf using h
  let B := (D.image c).attach.image f
  have sub : B ⊆ D := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact (hf a).1
  have bound : B.card ≤ r := card_image_le.trans (by
    rw [card_attach]
    simpa using card_le_univ (D.image c))
  obtain ⟨F,hF,he,hc⟩ := exists_subsuperset_card_eq sub bound hr
  refine ⟨F,he,hc,fun x hx => ?_⟩
  let a : ↥(D.image c) := ⟨c x,mem_image_of_mem _ hx⟩
  exact ⟨f a,hF (mem_image_of_mem _ (mem_attach _ _)),(hf a).2.symm⟩

end BackboneDegree
