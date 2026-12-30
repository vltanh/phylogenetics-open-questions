module

public import OutgroupRestriction.WordDefs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset

private lemma first_above {L : Type*} (cuts : Finset (Finset L)) (C S : Finset L)
    (lam : ∀ D ∈ cuts, ∀ E ∈ cuts, ∀ u ∈ D, u ∈ E → D ⊆ E ∨ E ⊆ D)
    (u : L) (uc : u ∈ C) (lt : C ⊂ S) : ∃ v ∈ S, v ∉ C ∧ ∀ E ∈ cuts, C ⊂ E → E ⊆ S → v ∈ E := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases smaller : ∃ E ∈ cuts, C ⊂ E ∧ E ⊂ S
    · obtain ⟨D,dc,cd,ds⟩ := smaller
      obtain ⟨v,vd,vc,hv⟩ := ih D ds cd
      refine ⟨v,ds.1 vd,vc,?_⟩
      intro E ec ce es
      rcases lam D dc E ec u (cd.1 uc) (ce.1 uc) with de|ed
      · exact de vd
      exact hv E ec ce ed
    obtain ⟨v,vs,vc⟩ := exists_of_ssubset lt
    refine ⟨v,vs,vc,?_⟩
    intro E ec ce es
    by_contra ve
    exact smaller ⟨E,ec,ce,es,fun h => ve (h vs)⟩

private lemma fill_congr {L B : Type*} (W Z : Finset L → List B) (p : Slots L B)
    (h : ∀ C, Sum.inr C ∈ p → W C = Z C) : fillSlots W p = fillSlots Z p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih (fun C hc => h C (List.mem_cons_of_mem _ hc))
    cases t with
    | inl b => exact congrArg (List.cons b) tail
    | inr C =>
      change W C ++ fillSlots W ts = Z C ++ fillSlots Z ts
      rw [h C (by simp),tail]

/-- `lem:words`. The words of redundant blocks are determined by the
reduced view and the branches of its decorated two-leaf restrictions. -/
theorem words_unique {L B : Type*} (S : Finset L) (cuts : Finset (Finset L))
    (path : L → L → Slots L B) (W Z : Finset L → List B)
    (layout : Layout S cuts path) (hw : Supported cuts W) (hz : Supported cuts Z)
    (read : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → fillSlots W (path u v) = fillSlots Z (path u v)) :
    W = Z := by
  obtain ⟨legal,lam,slot⟩ := layout
  funext C
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hc : C ∈ cuts
    · obtain ⟨⟨u,uc⟩,cs⟩ := legal C hc
      obtain ⟨v,vs,vc,hv⟩ := first_above cuts C S lam u uc cs
      have uv : u ≠ v := fun h => vc (h ▸ uc)
      obtain ⟨valid,found⟩ := slot u (cs.1 uc) v vs uv
      obtain ⟨a,b,split,ha,hb⟩ := found C hc uc vc
      have proper (D : Finset L) (mem : Sum.inr D ∈ path u v) (ne : D ≠ C) :
          W D = Z D := by
        obtain ⟨hd,ud,vd⟩ := valid D mem
        rcases lam C hc D hd u uc ud with cd|dc
        · exact (vd (hv D hd (Finset.ssubset_iff_subset_ne.mpr ⟨cd,Ne.symm ne⟩)
            (legal D hd).2.1)).elim
        exact ih D (Finset.ssubset_iff_subset_ne.mpr ⟨dc,ne⟩)
      have left := fill_congr W Z a (fun D h => proper D (by rw [split]; simp [h])
        (fun eq => ha (eq ▸ h)))
      have right := fill_congr W Z b (fun D h => proper D (by rw [split]; simp [h])
        (fun eq => hb (eq ▸ h)))
      have full := read u (cs.1 uc) v vs uv
      rw [split] at full
      simp only [fillSlots, List.flatMap_append, List.flatMap_cons, Sum.elim_inr] at full
      change fillSlots W a ++ (W C ++ fillSlots W b) =
        fillSlots Z a ++ (Z C ++ fillSlots Z b) at full
      rw [left,right] at full
      exact List.append_cancel_right (List.append_cancel_left full)
    rw [hw C hc,hz C hc]

/-- `lem:charges`. Counting charged reticulations bounds the deletions
that do not preserve the full rank. Any hidden block saves a further probe. -/
theorem charge_bound {L B : Type*} [DecidableEq L] (S : Finset L) (k r : ℕ)
    (visible : L → ℕ) (W : L → Finset L → List B) (law : Charges S k r visible W) :
    ∃ bad ⊆ S, bad.card ≤ k ∧
    (∀ x ∈ S, visible x ≤ r ∧ (visible x = r ↔ x ∉ bad) ∧
       (visible x = r → ∀ C, W x C = [])) ∧
    (∀ x ∈ S, ∀ C, W x C ≠ [] → bad.card < k) := by
  obtain ⟨rk,bad,bs,H,hr,hit,into,inj,good,gap⟩ := law
  have sub : bad.image hit ⊆ H := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact into x hx
  have eq := card_image_of_injOn inj
  have le := card_le_card sub
  refine ⟨bad,bs,by omega,good,?_⟩
  intro x xs C hc
  obtain ⟨a,ha,b,hb,_,avoid⟩ := gap x xs C hc
  by_contra! h
  have same := eq_of_subset_of_card_le sub (by omega)
  rw [← same] at ha hb
  obtain ⟨y,yb,hy⟩ := mem_image.mp ha
  obtain ⟨z,zb,hz⟩ := mem_image.mp hb
  exact avoid ⟨y,yb,z,zb,hy,hz⟩

private lemma reaches_rank {L B : Type*} [DecidableEq L] (S : Finset L) (k r : ℕ)
    (visible : L → ℕ) (W : L → Finset L → List B) (size : k + 2 ≤ S.card)
    (law : Charges S k r visible W) :
    (∃ x ∈ S, visible x = r) ∧ (∀ x ∈ S, visible x ≤ r) := by
  obtain ⟨bad,bs,small,good,_⟩ := charge_bound S k r visible W law
  obtain ⟨x,xx⟩ := card_pos.mp (show 0 < (S \ bad).card by
    rw [card_sdiff_of_subset bs]
    omega)
  obtain ⟨xs,xb⟩ := mem_sdiff.mp xx
  exact ⟨⟨x,xs,(good x xs).2.1.mpr xb⟩,fun y ys => (good y ys).1⟩

private lemma recover_branched {L V B : Type*} [DecidableEq L]
    (S : Finset L) (k r : ℕ) (count : V → ℕ)
    (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (D E : L → Decorated L V B) (f g : L → L → List B)
    (size : k + 2 ≤ S.card)
    (hd : DeckLaws S k r count cuts path D f) (he : DeckLaws S k r count cuts path E g)
    (eq : ∀ x ∈ S, (D x).view = (E x).view)
    (x : L) (xs : x ∈ S) (C : Finset L) (some : (D x).word C ≠ []) :
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u v = g u v := by
  obtain ⟨bad,bs,_,good,gap⟩ := charge_bound _ _ _ _ _ hd.1
  obtain ⟨_,_,_,also,_⟩ := charge_bound _ _ _ _ _ he.1
  have strict := gap x xs C some
  intro u us v vs uv
  have sub : insert u (insert v bad) ⊆ S := insert_subset us (insert_subset vs bs)
  have lt : insert u (insert v bad) ⊂ S := by
    have := card_insert_le v bad
    have := card_insert_le u (insert v bad)
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨sub,fun e => by have := congrArg Finset.card e; omega⟩
  obtain ⟨z,zs,avoid⟩ := exists_of_ssubset lt
  simp only [mem_insert,not_or] at avoid
  have uz := mem_erase.mpr ⟨Ne.symm avoid.1,us⟩
  have vz := mem_erase.mpr ⟨Ne.symm avoid.2.1,vs⟩
  have dz : count (D z).view = r := (good z zs).2.1.mpr avoid.2.2
  have ez : count (E z).view = r := eq z zs ▸ dz
  have same : (D z).word = (E z).word := by
    funext A
    exact ((good z zs).2.2 dz A).trans ((also z zs).2.2 ez A).symm
  rw [← (hd.2 z zs).2.2 u uz v vz uv,← (he.2 z zs).2.2 u uz v vz uv,eq z zs,same]

/-- `thm:decks`. The visible deletion family determines every decorated
ordinary card at arbitrary level, given the path and charge laws. -/
theorem deck_unique {L V B : Type*} [DecidableEq L]
    (S : Finset L) (k r s : ℕ) (count : V → ℕ)
    (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (D E : L → Decorated L V B) (f g : L → L → List B)
    (size : k + 2 ≤ S.card)
    (hd : DeckLaws S k r count cuts path D f) (he : DeckLaws S k s count cuts path E g)
    (eq : ∀ x ∈ S, (D x).view = (E x).view) :
    ∀ x ∈ S, D x = E x := by
  obtain ⟨⟨a,as',ar⟩,dr⟩ := reaches_rank _ _ _ _ _ size hd.1
  obtain ⟨⟨b,bs,br⟩,er⟩ := reaches_rank _ _ _ _ _ size he.1
  change count (D a).view = r at ar
  change count (E b).view = s at br
  rw [eq a as'] at ar
  rw [← eq b bs] at br
  have same : r = s := le_antisymm (ar ▸ er a as') (br ▸ dr b bs)
  rw [← same] at he
  intro x hx
  have vx := eq x hx
  have wx : (D x).word = (E x).word := by
    by_contra ne
    obtain ⟨C,neq⟩ := Function.ne_iff.mp ne
    have bins : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u v = g u v := by
      by_cases h : (D x).word C = []
      · have t : (E x).word C ≠ [] := fun e => neq (h.trans e.symm)
        have q := recover_branched _ _ _ _ _ _ _ _ _ _ size he hd
          (fun y hy => (eq y hy).symm) x hx C t
        exact fun u hu v hv uv => (q u hu v hv uv).symm
      exact recover_branched _ _ _ _ _ _ _ _ _ _ size hd he eq x hx C h
    apply ne
    apply words_unique _ _ _ _ _ (hd.2 x hx).1 (hd.2 x hx).2.1
    · rw [vx]
      exact (he.2 x hx).2.1
    intro u hu v hv uv
    rw [(hd.2 x hx).2.2 u hu v hv uv,vx,(he.2 x hx).2.2 u hu v hv uv]
    exact bins u (mem_of_mem_erase hu) v (mem_of_mem_erase hv) uv
  exact (show ∀ A B : Decorated L V B, A.view = B.view → A.word = B.word → A = B by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ vx wx

end OutgroupRestrictionProof
