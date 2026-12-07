module

public import ContactWindow.Defs

@[expose] public section

open Finset

namespace ContactWindow

private theorem increasing_mono {P Q : Finset EndpointMatch} (hP : Increasing P)
    (hQ : Q ⊆ P) : Increasing Q :=
  fun a ha b hb => hP a (hQ ha) b (hQ hb)

private theorem fst_inj_on {P : Finset EndpointMatch} (h : Increasing P) :
    Set.InjOn (Prod.fst : EndpointMatch → ℕ) ↑P :=
  fun _ ha _ hb he => Prod.ext he ((h _ ha _ hb).1.mp he)

private theorem snd_inj_on {P : Finset EndpointMatch} (h : Increasing P) :
    Set.InjOn (Prod.snd : EndpointMatch → ℕ) ↑P :=
  fun _ ha _ hb he => Prod.ext ((h _ ha _ hb).1.mpr he) he

private theorem matches_rank {P : Finset EndpointMatch} (hP : Increasing P)
    (p : EndpointMatch) (hp : p ∈ P) :
    ((P.image Prod.fst).filter (fun x => x < p.1)).card =
      ((P.image Prod.snd).filter (fun x => x < p.2)).card := by
  let low := P.filter (fun q => q.1 < p.1)
  have hlow : low ⊆ P := filter_subset _ _
  have hfst : low.image Prod.fst = (P.image Prod.fst).filter (fun x => x < p.1) := by
    ext x
    simp only [low, mem_image, mem_filter]
    constructor
    · rintro ⟨q, ⟨hq, hlt⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, hlt⟩
    · rintro ⟨⟨q, hq, rfl⟩, hlt⟩
      exact ⟨q, ⟨hq, hlt⟩, rfl⟩
  have hsnd : low.image Prod.snd = (P.image Prod.snd).filter (fun x => x < p.2) := by
    ext x
    simp only [low, mem_image, mem_filter]
    constructor
    · rintro ⟨q, ⟨hq, hlt⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, (hP q hq p hp).2.mp hlt⟩
    · rintro ⟨⟨q, hq, rfl⟩, hlt⟩
      exact ⟨q, ⟨hq, (hP q hq p hp).2.mpr hlt⟩, rfl⟩
  rw [← hfst, ← hsnd, card_image_of_injOn (fst_inj_on (increasing_mono hP hlow)),
    card_image_of_injOn (snd_inj_on (increasing_mono hP hlow))]

private theorem rank_gap {A : Finset ℕ} {i n : ℕ} (hi : i < n) :
    let rank := (A.filter (fun x => x < i)).card
    rank ≤ i ∧ i ≤ rank + ((range n) \ A).card := by
  have h₁ : A.filter (fun x => x < i) ⊆ range i :=
    fun _ hx => mem_range.mpr (mem_filter.mp hx).2
  have h₂ : range i ⊆ A.filter (fun x => x < i) ∪ (range n \ A) := by
    intro x hx
    have hxi := mem_range.mp hx
    by_cases ha : x ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, hxi⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_range.mpr (hxi.trans hi), ha⟩)
  exact ⟨by simpa using card_le_card h₁,
    by simpa using (card_le_card h₂).trans (card_union_le _ _)⟩

private theorem omitted_vertices {G : ContactMap} (hi : NoIsolates G)
    (Y : Finset Contact) (D : Finset ℕ) (hY : Y ⊆ G.contacts)
    (hD : ∀ e ∈ Y, e.1 ∈ D ∧ e.2 ∈ D) :
    (range G.numVertices \ D).card ≤ 2 * (G.contacts.card - Y.card) := by
  let excluded := G.contacts \ Y
  have hsub : range G.numVertices \ D ⊆ excluded.image Prod.fst ∪ excluded.image Prod.snd := by
    intro i hiD
    obtain ⟨hni, hniD⟩ := mem_sdiff.mp hiD
    obtain ⟨e, he, heq⟩ := hi i (mem_range.mp hni)
    have hne : e ∈ excluded := by
      refine mem_sdiff.mpr ⟨he, ?_⟩
      intro heY
      exact hniD (heq.elim (fun h => h ▸ (hD e heY).1) (fun h => h ▸ (hD e heY).2))
    exact heq.elim
      (fun h => mem_union_left _ (mem_image.mpr ⟨e, hne, h.symm⟩))
      (fun h => mem_union_right _ (mem_image.mpr ⟨e, hne, h.symm⟩))
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le (s := excluded) (f := Prod.fst))
      (card_image_le (s := excluded) (f := Prod.snd))))
  have he : excluded.card = G.contacts.card - Y.card := by
    rw [show excluded = G.contacts \ Y from rfl, card_sdiff, inter_eq_left.mpr hY]
  omega

private theorem match_bounds {G H : ContactMap} (hG : Valid G) (hH : Valid H)
    (c : ContactMatch) (hc : c.1 ∈ G.contacts) (hd : c.2 ∈ H.contacts)
    {p : EndpointMatch} (hp : p ∈ endpoints c) :
    p.1 < G.numVertices ∧ p.2 < H.numVertices := by
  have hG' := hG c.1 hc
  have hH' := hH c.2 hd
  simp only [endpoints, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨hG'.1.trans hG'.2, hH'.1.trans hH'.2⟩
  · exact ⟨hG'.2, hH'.2⟩

private theorem endpoints_increasing {G H : ContactMap} (hG : Valid G) (hH : Valid H)
    (c : ContactMatch) (hc : c.1 ∈ G.contacts) (hd : c.2 ∈ H.contacts) :
    Increasing (endpoints c) := by
  have hG' := (hG c.1 hc).1
  have hH' := (hH c.2 hd).1
  intro a ha b hb
  simp only [endpoints, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [hG', hH', hG'.ne, hH'.ne, hG'.ne', hH'.ne', hG'.not_gt, hH'.not_gt]

private theorem first_endpoints (c : ContactMatch) : (c.1.1, c.2.1) ∈ endpoints c := by
  simp [endpoints]

private theorem second_endpoints (c : ContactMatch) : (c.1.2, c.2.2) ∈ endpoints c := by
  simp [endpoints]

private theorem injective_contact_side {X : Finset ContactMatch} {P : Finset EndpointMatch}
    (hP : Increasing P) (hm : ∀ c ∈ X, endpoints c ⊆ P) :
    Set.InjOn (Prod.fst : ContactMatch → Contact) ↑X ∧ Set.InjOn (Prod.snd : ContactMatch → Contact) ↑X := by
  have h₁ (c : ContactMatch) (hc : c ∈ X) := hm c hc (first_endpoints c)
  have h₂ (c : ContactMatch) (hc : c ∈ X) := hm c hc (second_endpoints c)
  constructor
  · intro c hc d hd he
    have hlel : c.1.1 = d.1.1 := congrArg Prod.fst he
    have hler : c.1.2 = d.1.2 := congrArg Prod.snd he
    have htel := (hP _ (h₁ c hc) _ (h₁ d hd)).1.mp hlel
    have hter := (hP _ (h₂ c hc) _ (h₂ d hd)).1.mp hler
    exact Prod.ext he (Prod.ext htel hter)
  · intro c hc d hd he
    have htel : c.2.1 = d.2.1 := congrArg Prod.fst he
    have hter : c.2.2 = d.2.2 := congrArg Prod.snd he
    have hsel := (hP _ (h₁ c hc) _ (h₁ d hd)).1.mpr htel
    have hser := (hP _ (h₂ c hc) _ (h₂ d hd)).1.mpr hter
    exact Prod.ext (Prod.ext hsel hser) he

private theorem windows_of_preserved {G H : ContactMap} {M : ℕ}
    (hGi : NoIsolates G) (hHi : NoIsolates H) (X : Finset ContactMatch)
    (hXcard : X.card = M) {P : Finset EndpointMatch} (hP : Increasing P)
    (hpBound : ∀ p ∈ P, p.1 < G.numVertices ∧ p.2 < H.numVertices)
    (hm : ∀ c ∈ X, endpoints c ⊆ P)
    (hb : ∀ c ∈ X, c.1 ∈ G.contacts ∧ c.2 ∈ H.contacts) :
    ∀ c ∈ X, Candidate G H M c := by
  let P' : Finset EndpointMatch := X.biUnion endpoints
  have hPsub : P' ⊆ P := by
    intro p hp
    obtain ⟨c, hc, he⟩ := mem_biUnion.mp hp
    exact hm c hc he
  have hin := increasing_mono hP hPsub
  let A := X.image Prod.fst
  let B := X.image Prod.snd
  have hp' (c : ContactMatch) (hc : c ∈ X) : endpoints c ⊆ P' :=
    fun _ h => mem_biUnion.mpr ⟨c, hc, h⟩
  have inj := injective_contact_side hin hp'
  have hA : A.card = M := (card_image_of_injOn inj.1).trans hXcard
  have hB : B.card = M := (card_image_of_injOn inj.2).trans hXcard
  have hA' : A ⊆ G.contacts := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
    exact (hb c hc).1
  have hB' : B ⊆ H.contacts := by
    intro b hb'
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb'
    exact (hb c hc).2
  have h₁ := omitted_vertices hGi A (P'.image Prod.fst) hA' (by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
    exact ⟨mem_image.mpr ⟨(c.1.1, c.2.1), hp' c hc (first_endpoints c), rfl⟩,
      mem_image.mpr ⟨(c.1.2, c.2.2), hp' c hc (second_endpoints c), rfl⟩⟩)
  have h₂ := omitted_vertices hHi B (P'.image Prod.snd) hB' (by
    intro b hb'
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb'
    exact ⟨mem_image.mpr ⟨(c.1.1, c.2.1), hp' c hc (first_endpoints c), rfl⟩,
      mem_image.mpr ⟨(c.1.2, c.2.2), hp' c hc (second_endpoints c), rfl⟩⟩)
  rw [hA] at h₁
  rw [hB] at h₂
  have window (p : EndpointMatch) (hp : p ∈ P') :
      PositionWindow (G.contacts.card - M) (H.contacts.card - M) p.1 p.2 := by
    have hbound := hpBound p (hPsub hp)
    have hleft := rank_gap (A := P'.image Prod.fst) hbound.1
    have hright := rank_gap (A := P'.image Prod.snd) hbound.2
    have hrank := matches_rank hin p hp
    unfold PositionWindow
    dsimp only at hleft hright
    omega
  intro c hc
  exact ⟨(hb c hc).1, (hb c hc).2, window _ (hp' c hc (first_endpoints c)),
    window _ (hp' c hc (second_endpoints c))⟩

theorem overlap_iff_windows (G H : ContactMap) (M : ℕ)
    (hG : Valid G) (hH : Valid H) (hGi : NoIsolates G) (hHi : NoIsolates H)
    (_hMG : M ≤ G.contacts.card) (_hMH : M ≤ H.contacts.card) :
    OverlapAtLeast G H M ↔
      ∃ X : Finset ContactMatch, X.card = M ∧ PairwiseCompatible X ∧
        ∀ c ∈ X, Candidate G H M c := by
  classical
  constructor
  · rintro ⟨P, hi, hb, hscore⟩
    unfold score at hscore
    obtain ⟨Y, hy, hcard⟩ := exists_subset_card_eq hscore
    have selected (e : {e // e ∈ Y}) : ∃ f ∈ H.contacts, endpoints (e.val, f) ⊆ P :=
      (mem_filter.mp (hy e.property)).2
    let F (e : {e // e ∈ Y}) : ContactMatch := (e.val, (selected e).choose)
    let X := Y.attach.image F
    have hinj : Function.Injective F := by
      intro x y he
      have hval : (F x).1 = (F y).1 := congrArg Prod.fst he
      exact Subtype.ext hval
    have hxcard : X.card = M := by rw [show X = Y.attach.image F from rfl,
      card_image_of_injective _ hinj, card_attach, hcard]
    have hchoose {c : ContactMatch} (hc : c ∈ X) :
        c.1 ∈ G.contacts ∧ c.2 ∈ H.contacts ∧ endpoints c ⊆ P := by
      obtain ⟨e, _, rfl⟩ := mem_image.mp hc
      exact ⟨(mem_filter.mp (hy e.property)).1, (selected e).choose_spec⟩
    refine ⟨X, hxcard, ?_,
      windows_of_preserved hGi hHi X hxcard hi hb (fun _ hc => (hchoose hc).2.2)
        (fun _ hc => ⟨(hchoose hc).1, (hchoose hc).2.1⟩)⟩
    intro c hc d hd _
    exact increasing_mono hi (union_subset (hchoose hc).2.2 (hchoose hd).2.2)
  · rintro ⟨X, hxcard, hp, hc⟩
    let P : Finset EndpointMatch := X.biUnion endpoints
    have hend (c : ContactMatch) (h : c ∈ X) : endpoints c ⊆ P :=
      fun _ hq => mem_biUnion.mpr ⟨c, h, hq⟩
    have hin : Increasing P := by
      intro a ha b hb
      obtain ⟨c, hcx, hca⟩ := mem_biUnion.mp ha
      obtain ⟨d, hdx, hdb⟩ := mem_biUnion.mp hb
      by_cases h : c = d
      · subst d
        exact endpoints_increasing hG hH c (hc c hcx).1 (hc c hcx).2.1 a hca b hdb
      · exact (hp c hcx d hdx h) a (mem_union_left _ hca) b (mem_union_right _ hdb)
    refine ⟨P, hin, ?_, ?_⟩
    · intro p hp'
      obtain ⟨c, hcx, he⟩ := mem_biUnion.mp hp'
      exact match_bounds hG hH c (hc c hcx).1 (hc c hcx).2.1 he
    · have hi := card_image_of_injOn (injective_contact_side hin hend).1
      rw [hxcard] at hi
      rw [← hi]
      apply card_le_card
      intro e he
      obtain ⟨c, hcx, rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨(hc c hcx).1, c.2, (hc c hcx).2.1, hend c hcx⟩

theorem window_card_bound (G H : ContactMap) (M : ℕ) (e : Contact)
    (X : Finset ContactMatch) (h : ∀ c ∈ X, c.1 = e ∧ Candidate G H M c) :
    X.card ≤ (2 * ((G.contacts.card - M) + (H.contacts.card - M)) + 1) ^ 2 := by
  let a := G.contacts.card - M
  let b := H.contacts.card - M
  let I (i : ℕ) := Icc (i - 2 * a) (i + 2 * b)
  have hI (i : ℕ) : (I i).card ≤ 2 * (a + b) + 1 := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  have hsub : X.image Prod.snd ⊆ I e.1 ×ˢ I e.2 := by
    intro w hw
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hw
    obtain ⟨he, hw⟩ := h c hc
    have hwin (i p : ℕ) (hh : PositionWindow a b i p) : p ∈ I i := by
      obtain ⟨h₁, h₂⟩ := hh
      exact mem_Icc.mpr ⟨by omega, h₂⟩
    exact mem_product.mpr ⟨hwin _ _ (he ▸ hw.2.2.1), hwin _ _ (he ▸ hw.2.2.2)⟩
  have hi : Set.InjOn (Prod.snd : ContactMatch → Contact) ↑X := fun c hc d hd he =>
    Prod.ext ((h c hc).1.trans (h d hd).1.symm) he
  have hc := card_le_card hsub
  rw [card_image_of_injOn hi, card_product] at hc
  exact hc.trans (by simpa [pow_two] using Nat.mul_le_mul (hI e.1) (hI e.2))

end ContactWindow
