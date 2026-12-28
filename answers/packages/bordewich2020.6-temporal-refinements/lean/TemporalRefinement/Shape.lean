module

public import TemporalRefinement.Statements
public import TemporalRefinement.Switchings

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace TemporalRefinement

variable {X D C : Finset ℕ} {P Q : Profile} {m : Bool} {x y z k j : ℕ} {t u : Row}

variable {G H : Graph} {p q : ℕ → V} {s v w r : V} {A B : Finset Arc}


theorem incoming : v ∈ pre A w ↔ (v,w) ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    change b = w at h2
    subst b
    exact h1
  intro h
  exact mem_image.mpr ⟨(v,w),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem outgoing : w ∈ post A v ↔ (v,w) ∈ A := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    change a = v at h2
    subst a
    exact h1
  intro h
  exact mem_image.mpr ⟨(v,w),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem Base.ends (h : Base G) (he : (v,w) ∈ G.arcs) :
    v ∈ G.vertices ∧ w ∈ G.vertices := h.edges _ he

theorem Base.no_root (h : Base G) (he : (v,w) ∈ G.arcs) : w ≠ G.root := by
  intro heq
  have hi := incoming.mpr he
  rw [heq,h.zero] at hi
  exact notMem_empty _ hi

theorem Base.switch_parent (h : Base G) (hs : switching G A) (he : (v,w) ∈ A) :
    pre A w = {v} := by
  have hv := hs.1 he
  have hc := hs.2 w (h.ends hv).2 (h.no_root hv)
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (incoming.mpr he)) (by simp [hc]) |>.symm

theorem Base.kept (h : Base G) (hs : switching G A) (he : (v,w) ∈ G.arcs)
    (ho : (pre G.arcs w).card = 1) : (v,w) ∈ A := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (pre A w).card by
    rw [hs.2 w (h.ends he).2 (h.no_root he)];decide)
  have hu' := hs.1 (incoming.mp hu)
  have hv : v = u := card_le_one_iff.mp ho.le (incoming.mpr he) (incoming.mpr hu')
  exact hv.symm ▸ incoming.mp hu

theorem Base.comparable (h : Base G) (hs : switching G A) (hv : reaches A v w)
    (hu : reaches A s w) : reaches A v s ∨ reaches A s v := by
  induction hv with
  | refl => exact Or.inr hu
  | @tail b c _ he ih =>
    rcases Relation.ReflTransGen.cases_tail hu with heq | ⟨a,ha,he'⟩
    · exact Or.inl (heq ▸ Relation.ReflTransGen.tail ‹_› he)
    have hpre := h.switch_parent hs he
    have hp : a ∈ pre A c := incoming.mpr he'
    rw [hpre,mem_singleton] at hp
    exact ih (hp ▸ ha)

theorem trees_ok (h : Base G) (hs : switching G A) :
    RowOk X (trees G A X p) := by
  constructor
  · intro C hc
    obtain ⟨he,hr⟩ := mem_filter.mp hc
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    exact ⟨filter_subset _ _,hr⟩
  intro B hB C hc
  obtain ⟨b,_,rfl⟩ := mem_image.mp (mem_filter.mp hB).1
  obtain ⟨c,_,rfl⟩ := mem_image.mp (mem_filter.mp hc).1
  by_cases hd : Disjoint (beneath A X p b) (beneath A X p c)
  · exact Or.inl hd
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hd
  have sub (v w : V) (hh : reaches A v w) : beneath A X p w ⊆ beneath A X p v := by
    intro y hy
    obtain ⟨hy,hh'⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,Relation.ReflTransGen.trans hh hh'⟩
  rcases h.comparable hs (mem_filter.mp hi).2 (mem_filter.mp hj).2 with hv | hv
  · exact Or.inr (Or.inr (sub _ _ hv))
  exact Or.inr (Or.inl (sub _ _ hv))

theorem Fits.terminal (h : Fits m G X p) (hx : x ∈ X) :
    post G.arcs (p x) = ∅ := (h.tip _ (h.point _ hx)).mp (mem_image_of_mem _ hx)

theorem Fits.tip_low (h : Fits m G X p) (hx : x ∈ X) : (pre G.arcs (p x)).card ≤ 1 := by
  by_contra! hh
  have he := (h.high _ (h.point _ hx) hh).1
  rw [h.terminal hx] at he
  simp at he

theorem Fits.extinct (h : Fits m G X p) (hx : x ∈ X) (he : (p x,w) ∈ G.arcs) :
    False := by
  have hh := outgoing.mpr he
  rw [h.terminal hx] at hh
  exact notMem_empty _ hh

theorem Fits.internal (h : Fits m G X p) (hi : (post G.arcs v).Nonempty) :
    v ∉ X.image p := by
  intro hh
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
  obtain ⟨w,hw⟩ := hi
  exact h.extinct hx (outgoing.mp hw)

theorem Fits.root_inside (h : Fits m G X p) (hn : 2 ≤ X.card) :
    (post G.arcs G.root).Nonempty := by
  by_contra hh
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hn
  obtain ⟨u,hu⟩ := h.acyclic
  let S := G.vertices.erase G.root
  have hs : S.Nonempty := by
    by_cases he : p a = G.root
    · exact ⟨p b,mem_erase.mpr ⟨fun he' => hab (h.inj ha hb (he.trans he'.symm)),h.point _ hb⟩⟩
    exact ⟨p a,mem_erase.mpr ⟨he,h.point _ ha⟩⟩
  obtain ⟨w,hw,hmin⟩ := exists_min_image S u hs
  obtain ⟨hw',hwv⟩ := mem_erase.mp hw
  obtain ⟨v,hv⟩ := card_pos.mp (h.pos w hwv hw')
  have hv' := incoming.mp hv
  have hne : v ≠ G.root := fun he => hh ⟨w,he ▸ outgoing.mpr hv'⟩
  exact (not_le_of_gt (hu _ hv')) (hmin _ (mem_erase.mpr ⟨hne,(h.ends hv').1⟩))

theorem from_valid (h : valid m G X) : Fits m G X Sum.inl := by
  obtain ⟨⟨he,ht,hlabels,hr,ha,hd⟩,hc,hg⟩ := h
  have hv (v : V) (hin : v ∈ G.vertices) :
      (v = G.root → (pre G.arcs v).card = 0) ∧
      (v ≠ G.root → 1 ≤ (pre G.arcs v).card) ∧
      (v ∈ tips X ↔ (post G.arcs v).card = 0) ∧
      ((pre G.arcs v).card ≤ 1 → 0 < (post G.arcs v).card → (post G.arcs v).card = 2) ∧
      (2 ≤ (pre G.arcs v).card → (post G.arcs v).card = 1 ∧
        (m = true → (pre G.arcs v).card = 2)) := by
    have hi := hd v hin
    simp only [Prod.mk.injEq] at hi
    split_ifs at hi <;> grind
  exact ⟨⟨he,hr,card_eq_zero.mp ((hv _ hr).1 rfl),fun v hi => (hv v hi).2.1⟩,ha,hc,hg,
    fun x hx => ht (mem_image_of_mem _ hx),Sum.inl_injective.injOn,
    fun v hi => (hv v hi).2.2.1.trans card_eq_zero,fun v hi hle hn =>
      (hv v hi).2.2.2.1 hle (card_pos.mpr hn),fun v hi => (hv v hi).2.2.2.2⟩

theorem as_valid (h : Fits m G X Sum.inl)
    (hlabels : ∀ i, Sum.inl i ∈ G.vertices → i ∈ X)
    (hs : X.card = 1 → ∀ v ∈ G.vertices, v = G.root) :
    valid m G X := by
  refine ⟨⟨h.edges,?_,hlabels,h.root,h.acyclic,?_⟩,h.child,h.times⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact h.point x hx
  intro v hv
  dsimp only
  have hroot : (pre G.arcs G.root).card = 0 := by rw [h.zero,card_empty]
  by_cases hn : X.card = 1
  · rw [ite_eq_left hn,hs hn v hv]
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < X.card by omega)
    have hr := hs hn _ (h.point z hz)
    have hout := h.terminal hz
    rw [hr] at hout
    exact ⟨rfl,mem_image.mpr ⟨z,hz,hr⟩,Prod.ext hroot (card_eq_zero.mpr hout)⟩
  rw [ite_eq_right hn]
  by_cases he : v = G.root
  · rw [ite_eq_left he,he]
    have hm : 2 ≤ X.card := by
      by_contra! hh
      have hz := card_eq_zero.mp (show X.card = 0 by omega)
      have hi : ∀ i : V, i ∈ G.vertices → (post G.arcs i).Nonempty := by
        intro i hin
        rw [← ne_empty_iff_nonempty]
        exact fun hef => by simpa [hz] using (h.tip i hin).mpr hef
      obtain ⟨t,ht⟩ := h.acyclic
      obtain ⟨i,hin,hmax⟩ := exists_max_image G.vertices t ⟨_,h.root⟩
      obtain ⟨u,hu⟩ := hi i hin
      exact (not_le_of_gt (ht _ (outgoing.mp hu))) (hmax u (h.ends (outgoing.mp hu)).2)
    have hp := h.root_inside hm
    exact ⟨h.internal hp,Prod.ext hroot (h.low _ h.root (by omega) hp)⟩
  rw [ite_eq_right he]
  have hpos := h.pos v hv he
  by_cases hi : v ∈ tips X
  · rw [ite_eq_left hi]
    obtain ⟨i,hii,rfl⟩ := mem_image.mp hi
    exact Prod.ext (le_antisymm (h.tip_low hii) hpos) (card_eq_zero.mpr (h.terminal hii))
  rw [ite_eq_right hi]
  rcases le_or_gt (pre G.arcs v).card 1 with hle | hle
  · exact Or.inl (Prod.ext (le_antisymm hle hpos) (h.low _ hv hle
      (ne_empty_iff_nonempty.mp (fun he' => hi ((h.tip v hv).mpr he')))))
  exact Or.inr ⟨(h.high v hv hle).1,hle,(h.high v hv hle).2⟩

end TemporalRefinement
