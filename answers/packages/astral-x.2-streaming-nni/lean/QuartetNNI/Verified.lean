module

public import QuartetNNI.Model
import all QuartetNNI.Model

public section

open scoped BigOperators Matrix
open Matrix QuartetNNI

namespace QuartetNNIDraft

variable {X : Type*} [DecidableEq X]

private def optionalTips (t : Option (Rooted X)) : Finset X :=
  t.elim ∅ tips

private theorem tips_prune (q : Finset X) (t : Rooted X) :
    optionalTips (prune q t) = q ∩ tips t := by
  induction t with
  | leaf a =>
    by_cases ha : a ∈ q
    · simp [prune, tips, ha, optionalTips]
    · simp [prune, tips, ha, optionalTips, Finset.inter_singleton_of_notMem]
  | fork a b ha hb =>
    cases h₁ : prune q a <;> cases h₂ : prune q b <;>
      simp only [prune,h₁,h₂,tips,Finset.inter_union_distrib_left, ← ha, ← hb] <;>
      simp [optionalTips,tips]

private theorem distinct_prune (q : Finset X) (t u : Rooted X)
    (hd : distinctTips t) (hp : prune q t = some u) : distinctTips u := by
  induction t generalizing u with
  | leaf a =>
    by_cases ha : a ∈ q
    · simp only [prune,ha,ite_true,Option.some.injEq] at hp
      subst u
      trivial
    · simp [prune,ha] at hp
  | fork a b ha hb =>
    obtain ⟨hda,hdb,hdab⟩ := hd
    cases h₁ : prune q a <;> cases h₂ : prune q b
    · simp [prune,h₁,h₂] at hp
    · simp only [prune,h₁,h₂,Option.some.injEq] at hp
      subst u
      exact hb _ hdb h₂
    · simp only [prune,h₁,h₂,Option.some.injEq] at hp
      subst u
      exact ha _ hda h₁
    · rename_i l r
      simp only [prune,h₁,h₂,Option.some.injEq] at hp
      subst u
      have hl := tips_prune q a
      have hr := tips_prune q b
      rw [h₁] at hl
      rw [h₂] at hr
      simp only [optionalTips, Option.elim] at hl hr
      exact ⟨ha _ hda h₁, hb _ hdb h₂,
        hl ▸ hr ▸ hdab.mono Finset.inter_subset_right Finset.inter_subset_right⟩

private theorem tips_nonempty (t : Rooted X) : (tips t).Nonempty := by
  induction t with
  | leaf a => simp [tips]
  | fork a b ha _ => exact ha.mono Finset.subset_union_left

private theorem pruned_tips_card_pos (t : Rooted X) : 0 < (tips t).card :=
  Finset.card_pos.mpr (tips_nonempty t)

private theorem singleton_shape (t : Rooted X) (hd : distinctTips t) (ht : (tips t).card = 1) :
    ∃ x, t = .leaf x := by
  cases t with
  | leaf x => exact ⟨x,rfl⟩
  | fork a b =>
    have hdis : Disjoint (tips a) (tips b) := hd.2.2
    rw [tips, Finset.card_union_of_disjoint hdis] at ht
    have hpa := pruned_tips_card_pos a
    have hpb := pruned_tips_card_pos b
    omega

private theorem singleton_prune_same (q : Finset X) (a b : Rooted X)
    (ha : distinctTips a) (hb : distinctTips b)
    (heq : tips a = tips b) (hs : (q ∩ tips a).card = 1) :
    prune q a = prune q b := by
  have h₁ := tips_prune q a
  have h₂ := tips_prune q b
  rw [← heq] at h₂
  cases hpa : prune q a <;> cases hpb : prune q b
  · rfl
  · simp [hpa, optionalTips, ← h₁] at hs
  · simp [hpb, optionalTips, ← h₂] at hs
  · rename_i x y
    rw [hpa] at h₁
    rw [hpb] at h₂
    have hx := singleton_shape x (distinct_prune q a x ha hpa) ((congrArg Finset.card h₁).trans hs)
    have hy := singleton_shape y (distinct_prune q b y hb hpb) ((congrArg Finset.card h₂).trans hs)
    obtain ⟨c,rfl⟩ := hx
    obtain ⟨d,rfl⟩ := hy
    have he : ({c} : Finset X) = {d} := h₁.trans h₂.symm
    have e : c = d := by simpa using he
    simp [e]

private theorem cherries_fork (a b : Rooted X) :
    cherries a ∪ cherries b ⊆ cherries (.fork a b) := by
  cases a <;> cases b <;> simp [cherries]

private theorem cherry_inheritance {t : Rooted X} (hd : distinctTips t) {c : Finset X}
    (hc : c ∈ cherries t) : c ⊆ tips t ∧ c.card = 2 := by
  induction t with
  | leaf x => simp [cherries] at hc
  | fork a b ia ib =>
    obtain ⟨ha,hb,hab⟩ := hd
    cases a <;> cases b
    · rename_i x y
      have xy : x ≠ y := by simpa [tips] using hab
      simp only [cherries,Finset.mem_singleton] at hc
      subst c
      simp [tips,Finset.singleton_union,xy]
    all_goals
      simp only [cherries, Finset.mem_union] at hc
      rcases hc with h | h
      · exact ⟨(ia ha h).1.trans Finset.subset_union_left, (ia ha h).2⟩
      · exact ⟨(ib hb h).1.trans Finset.subset_union_right, (ib hb h).2⟩

private theorem cherries_disjoint_or_equal {t : Rooted X} (hd : distinctTips t) {c e : Finset X}
    (hc : c ∈ cherries t) (he : e ∈ cherries t) : c = e ∨ Disjoint c e := by
  induction t with
  | leaf x => simp [cherries] at hc
  | fork a b ia ib =>
    obtain ⟨ha,hb,hab⟩ := hd
    cases a <;> cases b
    · simp only [cherries,Finset.mem_singleton] at hc he
      exact Or.inl (hc.trans he.symm)
    all_goals
      simp only [cherries,Finset.mem_union] at hc he
      rcases hc with hc | hc <;> rcases he with he | he
      · exact ia ha hc he
      · exact Or.inr (hab.mono (cherry_inheritance ha hc).1 (cherry_inheritance hb he).1)
      · exact Or.inr (hab.symm.mono (cherry_inheritance hb hc).1 (cherry_inheritance ha he).1)
      · exact ib hb hc he

private theorem leaf_or_cherry (t : Rooted X) :
    (∃ x, t = .leaf x) ∨ (cherries t).Nonempty := by
  induction t with
  | leaf x => exact Or.inl ⟨x,rfl⟩
  | fork a b ha hb =>
    right
    rcases ha with ⟨x,rfl⟩ | ha
    · rcases hb with ⟨y,rfl⟩ | hb
      · simp [cherries]
      · exact hb.mono (Finset.subset_union_right.trans (cherries_fork _ _))
    · exact ha.mono (Finset.subset_union_left.trans (cherries_fork _ _))

private theorem has_cherry (t : Rooted X) (h : 2 ≤ (tips t).card) : (cherries t).Nonempty := by
  rcases leaf_or_cherry t with ⟨x,rfl⟩ | found
  · simp [tips] at h
  · exact found

private def optionalCherries (t : Option (Rooted X)) : Finset (Finset X) :=
  t.elim ∅ cherries

private theorem prune_cherries_left (q : Finset X) (a b : Rooted X) :
    optionalCherries (prune q a) ⊆ optionalCherries (prune q (.fork a b)) := by
  cases ha : prune q a <;> cases hb : prune q b <;> simp [prune,ha,hb,optionalCherries]
  exact Finset.subset_union_left.trans (cherries_fork _ _)

private theorem prune_cherries_right (q : Finset X) (a b : Rooted X) :
    optionalCherries (prune q b) ⊆ optionalCherries (prune q (.fork a b)) := by
  cases ha : prune q a <;> cases hb : prune q b <;> simp [prune,ha,hb,optionalCherries]
  exact Finset.subset_union_right.trans (cherries_fork _ _)

private theorem prune_has_cherry (q : Finset X) (t : Rooted X)
    (h : 2 ≤ (optionalTips (prune q t)).card) : (optionalCherries (prune q t)).Nonempty := by
  cases hp : prune q t with
  | none => simp [hp,optionalTips] at h
  | some u => exact has_cherry u (by simpa [hp,optionalTips] using h)

private theorem complement_cherries {t : Rooted X} {q c e : Finset X}
    (hd : distinctTips t) (ht : tips t = q) (hq : q.card = 4)
    (hc : c ∈ cherries t) (he : e ∈ cherries t) : e = c ∨ e = q \ c := by
  rcases cherries_disjoint_or_equal hd hc he with h | h
  · exact Or.inl h.symm
  · have ⟨hcs,hcc⟩ := cherry_inheritance hd hc
    have ⟨hes,hec⟩ := cherry_inheritance hd he
    rw [ht] at hcs hes
    have hsub : e ⊆ q \ c := (Finset.subset_sdiff).mpr ⟨hes,h.symm⟩
    have heq : e.card = (q \ c).card := by rw [Finset.card_sdiff_of_subset hcs,hq,hcc,hec]
    exact Or.inr (Finset.eq_of_subset_of_card_le hsub heq.ge)

private theorem resolution_from_cherry (q : Finset X) (t : Rooted X) (c : Finset X)
    (hd : distinctTips t) (hq : q.card = 4) (hsub : q ⊆ tips t)
    (hc : c ∈ optionalCherries (prune q t)) :
    resolution q t = {c, q \ c} := by
  cases hp : prune q t with
  | none => simp [hp,optionalCherries] at hc
  | some u =>
    have hdu := distinct_prune q t u hd hp
    have ht : tips u = q := by
      simpa [hp,optionalTips,Finset.inter_eq_left.mpr hsub] using tips_prune q t
    simp only [hp,optionalCherries,Option.elim] at hc
    unfold resolution
    rw [hp]
    ext e
    simp only [Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨d,hd',rfl | rfl⟩
      · exact complement_cherries hdu ht hq hc hd'
      · rcases complement_cherries hdu ht hq hc hd' with rfl | rfl
        · exact Or.inr rfl
        · have hcs : c ⊆ q := ht ▸ (cherry_inheritance hdu hc).1
          exact Or.inl (Finset.sdiff_sdiff_eq_self hcs)
    · intro he
      exact ⟨c,hc,he⟩

theorem unchanged_outside_four_components (f : Frame X) (q : Finset X)
    (hq : q.card = 4) (hsub : q ⊆ tips (current f))
    (hd : distinctTips (current f)) (hmiss : ¬ rainbow f q)
    (j : Bool) :
    resolution q (current f) = resolution q (alternate f j) := by
  let a := optionalTips (prune q f.a)
  let b := optionalTips (prune q f.b)
  let c := optionalTips (prune q f.c)
  let d := optionalTips (prune q f.d)
  have hu : (a ∪ b) ∪ (c ∪ d) = q := by
    simp only [a,b,c,d,tips_prune,← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr hsub
  have hsize : 4 ≤ a.card + b.card + c.card + d.card := by
    have h₁ := Finset.card_union_le a b
    have h₂ := Finset.card_union_le c d
    have h₃ := Finset.card_union_le (a ∪ b) (c ∪ d)
    rw [hu,hq] at h₃
    omega
  have hr : ¬ (a.card = 1 ∧ b.card = 1 ∧ c.card = 1 ∧ d.card = 1) := by
    simpa only [a,b,c,d,tips_prune,rainbow] using hmiss
  have hsome : 2 ≤ a.card ∨ 2 ≤ b.card ∨ 2 ≤ c.card ∨ 2 ≤ d.card := by
    by_contra! hzero
    exact hr ⟨by omega,by omega,by omega,by omega⟩
  have hcherry : ∃ e, e ∈ optionalCherries (prune q f.a) ∨
      e ∈ optionalCherries (prune q f.b) ∨
      e ∈ optionalCherries (prune q f.c) ∨ e ∈ optionalCherries (prune q f.d) := by
    rcases hsome with ha | hb | hc | hdd
    · obtain ⟨e,he⟩ := prune_has_cherry q f.a ha
      exact ⟨e,Or.inl he⟩
    · obtain ⟨e,he⟩ := prune_has_cherry q f.b hb
      exact ⟨e,Or.inr (Or.inl he)⟩
    · obtain ⟨e,he⟩ := prune_has_cherry q f.c hc
      exact ⟨e,Or.inr (Or.inr (Or.inl he))⟩
    · obtain ⟨e,he⟩ := prune_has_cherry q f.d hdd
      exact ⟨e,Or.inr (Or.inr (Or.inr he))⟩
  have hsame_tip : tips (alternate f j) = tips (current f) := by
    cases j <;> simp [alternate,current,tips,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm]
  have hdistinct_alt : distinctTips (alternate f j) := by
    cases j <;>
      simp only [current, alternate, Bool.false_eq_true, ite_false, ite_true, distinctTips,tips,
        Finset.disjoint_union_left, Finset.disjoint_union_right, disjoint_comm] at hd ⊢ <;> tauto
  obtain ⟨e,he⟩ := hcherry
  have hleft : e ∈ optionalCherries (prune q (current f)) := by
    unfold current
    rcases he with ha | hb | hc | hdd
    · exact prune_cherries_left q _ _ (prune_cherries_left q _ _ ha)
    · exact prune_cherries_left q _ _ (prune_cherries_right q _ _ hb)
    · exact prune_cherries_right q _ _ (prune_cherries_left q _ _ hc)
    · exact prune_cherries_right q _ _ (prune_cherries_right q _ _ hdd)
  have hright : e ∈ optionalCherries (prune q (alternate f j)) := by
    cases j <;> simp only [alternate, Bool.false_eq_true, ite_false, ite_true]
    all_goals
      rcases he with he | he | he | he
      all_goals
        first
        | exact prune_cherries_left q _ _ (prune_cherries_left q _ _ he)
        | exact prune_cherries_left q _ _ (prune_cherries_right q _ _ he)
        | exact prune_cherries_right q _ _ (prune_cherries_left q _ _ he)
        | exact prune_cherries_right q _ _ (prune_cherries_right q _ _ he)
  rw [resolution_from_cherry q _ e hd hq hsub hleft,
    resolution_from_cherry q _ e hdistinct_alt hq (hsame_tip.symm ▸ hsub) hright]

theorem exact_nni_gain (f : Frame X) (g : List (Rooted X))
    (qs : Finset (Finset X)) (hsub : ∀ q ∈ qs, q ⊆ tips (current f))
    (hd : distinctTips (current f)) (j : Bool) :
    support g qs (alternate f j) - support g qs (current f) =
      localSupport g qs f (alternate f j) - localSupport g qs f (current f) := by
  classical
  let term (gene : Rooted X) (t : Rooted X) (q : Finset X) : ℤ :=
    if q.card = 4 ∧ q ⊆ tips gene ∧ resolution q gene = resolution q t then 1 else 0
  have hterm (gene : Rooted X) :
      (∑ q ∈ qs, term gene (alternate f j) q) - (∑ q ∈ qs, term gene (current f) q) =
      (∑ q ∈ qs.filter (rainbow f), term gene (alternate f j) q) -
        (∑ q ∈ qs.filter (rainbow f), term gene (current f) q) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hn
    have hmiss : ¬ rainbow f q := fun h => hn (Finset.mem_filter.mpr ⟨hq,h⟩)
    by_cases hcard : q.card = 4
    · have he := unchanged_outside_four_components f q hcard (hsub q hq) hd hmiss j
      simp [term,he]
    · simp [term,hcard]
  induction g with
  | nil => simp [localSupport,support]
  | cons gene tail ih =>
    unfold localSupport support at ih ⊢
    simp only [List.map_cons,List.sum_cons]
    have ht := hterm gene
    change _ at ht
    linear_combination ht + ih

theorem same_components_preserve_tallies (f h : Frame X) (g : List (Rooted X))
    (qs : Finset (Finset X))
    (ha : tips f.a = tips h.a) (hb : tips f.b = tips h.b)
    (hc : tips f.c = tips h.c) (hd : tips f.d = tips h.d)
    (hf : distinctTips (current f)) (hh : distinctTips (current h)) (j : Bool) :
    localSupport g qs f (alternate f j) = localSupport g qs h (alternate h j) := by
  classical
  have hfilter : qs.filter (rainbow f) = qs.filter (rainbow h) := by
    ext q
    simp only [Finset.mem_filter, rainbow, ha,hb,hc,hd]
  unfold localSupport
  rw [← hfilter]
  unfold support
  congr 1
  apply List.map_congr_left
  intro gene _
  apply Finset.sum_congr rfl
  intro q hq
  have ⟨hqa,hqb,hqc,hqd⟩ := (Finset.mem_filter.mp hq).2
  have ea := singleton_prune_same q f.a h.a hf.1.1 hh.1.1 ha hqa
  have eb := singleton_prune_same q f.b h.b hf.1.2.1 hh.1.2.1 hb hqb
  have ec := singleton_prune_same q f.c h.c hf.2.1.1 hh.2.1.1 hc hqc
  have ed := singleton_prune_same q f.d h.d hf.2.1.2.1 hh.2.1.2.1 hd hqd
  have he : prune q (alternate f j) = prune q (alternate h j) := by
    cases j <;> simp [alternate,prune,ea,eb,ec,ed]
  simp only [resolution, he]
  rfl

theorem small_side_doubling (sizes : ℕ → ℕ) (k : ℕ)
    (h : heightVertex sizes k) (hpos : 0 < sizes 0) :
    2^k ≤ sizes k := by
  induction k with
  | zero => simpa using (Nat.succ_le_of_lt hpos)
  | succ k ih =>
    have hprev : heightVertex sizes k := fun i hi => h i (by omega)
    have hstep := h k (by omega)
    rw [pow_succ]
    have := ih hprev
    omega

theorem child_attachment_is_linear {A : Type*} [Fintype A] [DecidableEq A]
    (join : A → A → Option A) (l r : A → ℕ) :
    combine join l r = mateMatrix join r *ᵥ l := by
  ext out
  unfold combine mateMatrix Matrix.mulVec dotProduct
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp [Nat.mul_comm]

theorem heavy_path_composition {A : Type*} [Fintype A] [DecidableEq A]
    (join : A → A → Option A) (l s t : A → ℕ) :
    combine join (combine join l s) t =
      (mateMatrix join t * mateMatrix join s) *ᵥ l := by
  rw [child_attachment_is_linear, child_attachment_is_linear, Matrix.mulVec_mulVec]

theorem termination_by_integral_gain (scoreSeq : ℕ → ℕ) (bound : ℕ)
    (hbound : ∀ i, scoreSeq i ≤ bound) (hinc : ∀ i, scoreSeq i < scoreSeq (i+1)) :
    False := by
  have h (i : ℕ) : i ≤ scoreSeq i := by
    induction i with
    | zero => omega
    | succ i ih => have hi := hinc i; omega
  have hbad := h (bound+1)
  have hb := hbound (bound+1)
  omega

end QuartetNNIDraft
