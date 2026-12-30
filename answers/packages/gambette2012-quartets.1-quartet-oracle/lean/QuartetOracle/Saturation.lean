module

public import QuartetOracle.CubicDefs

@[expose] public section

namespace QuartetOracle

open Finset

variable {V : Type} [DecidableEq V] (G : Marked V) {S : Finset V} {x y : V}

private theorem shore_iff : (x, y) ∈ shoreEdges G S ↔ x ∈ S ∧ y ∈ G.adj x ∧ y ∉ S := by
  simp [shoreEdges]

private theorem step_border (hx : x ∈ S) (he : y ∈ G.adj x)
    (ht : G.step x y ∉ S.image Sum.inl) : G.step x y ∈ border G S := by
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨y, he, rfl⟩⟩, ht⟩

private theorem external (e : V × V) (h : e ∈ shoreEdges G S) :
    G.step e.1 e.2 ∈ border G S := by
  rcases e with ⟨x, y⟩
  obtain ⟨hx, he, hy⟩ := (shore_iff G).mp h
  apply step_border G hx he
  rcases G.edge x y he with ⟨h, _⟩ | ⟨i, h⟩ <;> simp [h, hy]

private theorem grows {y : V} (hy : Sum.inl y ∈ border G S)
    (hdeg : 2 ≤ (neighbors G y ∩ S.image Sum.inl).card) :
    (border G (insert y S)).card ≤ (border G S).card := by
  let U := neighbors G y \ S.image Sum.inl
  have s : border G (insert y S) ⊆ (border G S).erase (.inl y) ∪ U := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hz
    rw [image_insert, mem_insert] at h₂
    obtain ⟨x, hx, e⟩ := mem_biUnion.mp h₁
    rcases mem_insert.mp hx with rfl | hs
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨e, fun h => h₂ (.inr h)⟩))
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨fun h => h₂ (.inl h),
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x, hs, e⟩, fun h => h₂ (.inr h)⟩⟩))
  have hcard : (neighbors G y).card ≤ 3 :=
    card_image_le.trans (G.cubic y).le
  have hU : U.card ≤ 1 := by
    have t := card_sdiff_add_card_inter (neighbors G y) (S.image Sum.inl)
    unfold U
    omega
  have d := card_erase_lt_of_mem hy
  exact (card_le_card s).trans ((card_union_le _ _).trans (by omega))

private theorem collide_step {x y u v : V} (h : (x,y) ∈ shoreEdges G S)
    (k : (u,v) ∈ shoreEdges G S) (same : G.step x y = G.step u v)
    (ne : (x,y) ≠ (u,v)) :
    (border G (insert y S)).card ≤ (border G S).card := by
  obtain ⟨hx, he, hy⟩ := (shore_iff G).mp h
  obtain ⟨hu, hf, hv⟩ := (shore_iff G).mp k
  rcases G.edge x y he with ⟨s, t⟩ | ⟨i, p⟩
  · rcases G.edge u v hf with ⟨s', t'⟩ | ⟨j, r⟩
    · have yv : y = v := Sum.inl.inj (s.symm.trans (same.trans s'))
      subst v
      have xu : x ≠ u := fun h => ne (h ▸ rfl)
      have hpair : ({.inl x, .inl u} : Finset (Sum V (Fin 4))) ⊆
          neighbors G y ∩ S.image Sum.inl := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨mem_image.mpr ⟨x, G.reverse _ _ he, t⟩,
            mem_image_of_mem _ hx⟩
        · exact mem_inter.mpr ⟨mem_image.mpr ⟨u, G.reverse _ _ hf, t'⟩,
            mem_image_of_mem _ hu⟩
      have e : Sum.inl y ∈ border G S := by
        rw [← s]
        exact external G _ h
      exact grows G e (by simpa [xu] using card_le_card hpair)
    · simp [s, r] at same
  · rcases G.unique x y u v i he hf p (same.symm.trans p) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (ne rfl).elim
    · exact (hy hu).elim

theorem saturation [Fintype V] (X : Finset V) (hX : (border G X).card ≤ 3) :
    ∃ S : Finset V, X ⊆ S ∧ (border G S).card ≤ 3 ∧
      Set.InjOn (fun e : V × V => G.step e.1 e.2) ↑(shoreEdges G S) := by
  let A := (univ : Finset V).powerset.filter
    (fun s => X ⊆ s ∧ (border G s).card ≤ 3)
  have mem (s : Finset V) : s ∈ A ↔ X ⊆ s ∧ (border G s).card ≤ 3 := by simp [A]
  obtain ⟨S, hS, bound⟩ := exists_max_image A card ⟨X, (mem X).mpr ⟨by rfl, hX⟩⟩
  obtain ⟨hs, b⟩ := (mem S).mp hS
  refine ⟨S, hs, b, ?_⟩
  rintro ⟨x,y⟩ h ⟨u,v⟩ k eq
  by_contra ne
  have hle := collide_step G h k eq ne
  have hy := ((shore_iff G).mp h).2.2
  have t := bound (insert y S)
    ((mem _).mpr ⟨hs.trans (subset_insert _ _), hle.trans b⟩)
  rw [card_insert_of_notMem hy] at t
  omega


private theorem images_distinct (hint : internalMark G S) :
    ∃ z ∈ border G S, z ∉ (shoreEdges G S).image (fun e => G.step e.1 e.2) := by
  obtain ⟨x, hx, y, hy, he, i, h⟩ := hint
  refine ⟨G.step x y, step_border G hx he (by simp [h]), ?_⟩
  intro hp
  obtain ⟨⟨u,v⟩, hs, hstep⟩ := mem_image.mp hp
  obtain ⟨_, hf, hv⟩ := (shore_iff G).mp hs
  rcases G.unique x y u v i he hf h (hstep.trans h) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hv hy
  · exact hv hx

variable [Fintype V]

theorem full_border : 4 ≤ (border G Finset.univ).card := by
  let f : Fin 4 → Sum V (Fin 4) := Sum.inr
  have sub : (univ : Finset (Fin 4)).image f ⊆ border G univ := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    obtain ⟨x,y,e,p⟩ := G.visible i
    change Sum.inr i ∈ _
    rw [← p]
    exact step_border G (mem_univ x) e (by simp [p])
  have h := card_le_card sub
  rw [card_image_of_injective _ (show Function.Injective f from Sum.inr_injective)] at h
  simpa using h

theorem no_fan_guard (cuts : protectedCuts G) (fan : ¬∃ v, commonVertex G v) :
    guarded G := by
  intro S hs ne deg
  by_cases large : 2 ≤ (univ \ S).card
  · exact cuts S hs large deg
  by_contra emp
  obtain ⟨v, hv⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr ne)
  apply fan
  have out : ∀ u, u ∉ S → u = v := by
    intro u hu
    exact card_le_one.mp (show (univ \ S).card ≤ 1 by omega)
      u (mem_sdiff.mpr ⟨mem_univ _, hu⟩) v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
  refine ⟨v, ?_⟩
  intro x y i he hp
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · exact (emp ⟨x, hx, y, hy, he, i, hp⟩).elim
    exact .inr (out _ hy)
  exact .inl (out _ hx)

theorem small_pockets (conn : threeConnected G) (guard : guarded G) :
    thinPockets G := by
  intro X hX
  by_contra! large
  obtain ⟨S, sub, small, inj⟩ := saturation G X hX
  have hs : 2 ≤ S.card := le_trans large (card_le_card sub)
  have ne : S ≠ univ := by
    intro eq
    subst S
    have := full_border G
    omega
  have lo := conn S (card_pos.mp (by omega)) ne
  let f : V × V → Sum V (Fin 4) := fun e => G.step e.1 e.2
  have sub' : (shoreEdges G S).image f ⊆ border G S :=
    image_subset_iff.mpr (fun e he => external G e he)
  have c : ((shoreEdges G S).image f).card = (shoreEdges G S).card :=
    card_image_of_injOn inj
  have bound := card_le_card sub'
  have all := eq_of_subset_of_card_le sub' (by omega)
  obtain ⟨z, hz, out⟩ := images_distinct G (guard S hs ne (by omega))
  exact out (all.symm ▸ hz : z ∈ (shoreEdges G S).image f)


theorem thin_iff_guarded (conn : threeConnected G) :
    thinPockets G ↔ guarded G := by
  refine ⟨?_, small_pockets G conn⟩
  intro thin S big _ size
  by_contra lost
  let f : V × V → Sum V (Fin 4) := fun e => G.step e.1 e.2
  have sub : border G S ⊆ (shoreEdges G S).image f := by
    intro z hz
    obtain ⟨near, out⟩ := mem_sdiff.mp hz
    obtain ⟨x, hx, he⟩ := mem_biUnion.mp near
    obtain ⟨y, e, rfl⟩ := mem_image.mp he
    refine mem_image.mpr ⟨(x,y), (shore_iff G).mpr ⟨hx,e,?_⟩, rfl⟩
    intro hy
    rcases G.edge x y e with ⟨h,_⟩ | ⟨i,h⟩
    · exact out (mem_image.mpr ⟨y, hy, h.symm⟩)
    · exact lost ⟨x,hx,y,hy,e,i,h⟩
  have small := thin S ((card_le_card sub).trans (card_image_le.trans size.le))
  omega

end QuartetOracle
