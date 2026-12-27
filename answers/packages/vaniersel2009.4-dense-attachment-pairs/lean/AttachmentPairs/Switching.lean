module
public import AttachmentPairs.Defs
public section

namespace AttachmentPairs

private theorem mem_parents {F : Arcs} {u v : Nat} :
    u ∈ parents F v ↔ (u, v) ∈ F := by
  simp [parents, Finset.mem_image]

private def branch (F : Arcs) (s h x : Nat) : Arcs :=
  insert (s, h) (insert (h, x) F)

private theorem fresh_arc {N : Network} {a b : Nat}
    (ends : ∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices)
    (h : b ∉ N.vertices) : (a, b) ∉ N.arcs :=
  fun hm => h (ends _ hm).2

private theorem parents_old (F : Arcs) (s h x v : Nat) (hh : v ≠ h) (hx : v ≠ x) :
    parents (branch F s h x) v = parents F v := by
  ext u
  simp [mem_parents, branch, Prod.mk.injEq, hh, hx]

private theorem branch_switch {N : Network} {p q h x s : Nat} {F : Arcs}
    (ends : ∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices)
    (hh : h ∉ N.vertices) (hx : x ∉ N.vertices)
    (hd : h ≠ x) (hs : s = p ∨ s = q) (hf : N.switch F) :
    (linkProbes N p q h x).switch (branch F s h x) := by
  constructor
  · intro e he
    simp only [branch, Finset.mem_insert] at he
    rcases he with rfl | rfl | he
    · rcases hs with rfl | rfl <;> simp [linkProbes]
    · simp [linkProbes]
    · exact Finset.mem_union_left _ (hf.1 he)
  · intro v hv hvr
    simp only [linkProbes, Finset.mem_insert] at hv
    rcases hv with he | he | hv
    · subst v
      have absent (u : Nat) : (u, h) ∉ F := fun hu => fresh_arc ends hh (hf.1 hu)
      have hp : parents (branch F s h x) h = {s} := by
        ext u
        simp [mem_parents, branch, Prod.mk.injEq, hd, absent]
      simp [hp]
    · subst v
      have absent (u : Nat) : (u, x) ∉ F := fun hu => fresh_arc ends hx (hf.1 hu)
      have hp : parents (branch F s h x) x = {h} := by
        ext u
        simp [mem_parents, branch, Prod.mk.injEq, hd.symm, absent]
      simp [hp]
    · rw [parents_old F s h x v (fun h => hh (h ▸ hv)) (fun h => hx (h ▸ hv))]
      exact hf.2 v hv hvr

private theorem split_switch {N : Network} {p q h x : Nat} {G : Arcs}
    (ends : ∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices)
    (root : N.root ∈ N.vertices) (hh : h ∉ N.vertices) (hx : x ∉ N.vertices)
    (hd : h ≠ x) (hg : (linkProbes N p q h x).switch G) :
    ∃ F s, N.switch F ∧ (s = p ∨ s = q) ∧ G = branch F s h x := by
  have classes {e : Nat × Nat} (he : e ∈ G) :
      e ∈ N.arcs ∨ e = (p, h) ∨ e = (q, h) ∨ e = (h, x) := by
    simpa [linkProbes, or_left_comm, or_comm, or_assoc] using hg.1 he
  have oneH : (parents G h).card = 1 :=
    hg.2 h (by simp [linkProbes]) (fun eq => hh (eq ▸ root))
  have oneX : (parents G x).card = 1 :=
    hg.2 x (by simp [linkProbes]) (fun eq => hx (eq ▸ root))
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp oneH
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp oneX
  have sh : (s, h) ∈ G := mem_parents.mp (by simp [hs])
  have ax : (a, x) ∈ G := mem_parents.mp (by simp [ha])
  have hsChoice : s = p ∨ s = q := by
    rcases classes sh with hm | hp | hq | hbad
    · exact (fresh_arc ends hh hm).elim
    · exact Or.inl (congrArg Prod.fst hp)
    · exact Or.inr (congrArg Prod.fst hq)
    · exact (hd (congrArg Prod.snd hbad)).elim
  have hxArc : (h, x) ∈ G := by
    rcases classes ax with hm | hp | hq | good
    · exact (fresh_arc ends hx hm).elim
    · exact (hd (congrArg Prod.snd hp).symm).elim
    · exact (hd (congrArg Prod.snd hq).symm).elim
    · rwa [← good]
  let F := G ∩ N.arcs
  refine ⟨F, s, ⟨Finset.inter_subset_right, ?_⟩, hsChoice, ?_⟩
  · intro v hv hvr
    have same : parents F v = parents G v := by
      ext u
      simp only [mem_parents, F, Finset.mem_inter, and_iff_left_iff_imp]
      intro hum
      rcases classes hum with hm | hp | hq | hh'
      · exact hm
      · exact (hh (by simpa only [(Prod.mk.inj hp).2] using hv)).elim
      · exact (hh (by simpa only [(Prod.mk.inj hq).2] using hv)).elim
      · exact (hx (by simpa only [(Prod.mk.inj hh').2] using hv)).elim
    rw [same]
    exact hg.2 v (by simp [linkProbes, hv]) hvr
  · ext ⟨u, v⟩
    simp only [branch, Finset.mem_insert, F, Finset.mem_inter]
    constructor
    · intro he
      rcases classes he with hm | hp | hq | hlast
      · exact Or.inr (Or.inr ⟨he, hm⟩)
      · have eq : v = h := (Prod.mk.inj hp).2
        have hu : u ∈ parents G h := mem_parents.mpr (by simpa only [eq] using he)
        exact Or.inl (Prod.ext (by simpa [hs] using hu) eq)
      · have eq : v = h := (Prod.mk.inj hq).2
        have hu : u ∈ parents G h := mem_parents.mpr (by simpa only [eq] using he)
        exact Or.inl (Prod.ext (by simpa [hs] using hu) eq)
      · exact Or.inr (Or.inl hlast)
    · rintro (hs' | hx' | ⟨he, _⟩)
      · rwa [hs']
      · rwa [hx']
      · exact he

private theorem reach_old {V : Taxa} {F : Arcs} {s h x a b : Nat}
    (ends : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V)
    (hh : h ∉ V) (hx : x ∉ V) (hb : b ∈ V) :
    reachable (branch F s h x) a b ↔ a ∈ V ∧ reachable F a b := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨hb, .refl⟩
    | @tail c d _ edge ih =>
        have inF : (c, d) ∈ F := by
          change (c, d) ∈ branch F s h x at edge
          simp only [branch, Finset.mem_insert, Prod.mk.injEq] at edge
          rcases edge with ⟨_, rfl⟩ | ⟨_, rfl⟩ | edge
          · exact (hh hb).elim
          · exact (hx hb).elim
          · exact edge
        obtain ⟨ha, path⟩ := ih (ends _ inF).1
        exact ⟨ha, path.tail inF⟩
  · intro ha
    exact Relation.ReflTransGen.mono (fun _ _ he =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) a b ha.2

private theorem reach_new {V : Taxa} {F : Arcs} {s h x a : Nat}
    (ends : ∀ e ∈ F, e.1 ∈ V ∧ e.2 ∈ V)
    (hh : h ∉ V) (hx : x ∉ V) (hd : h ≠ x) (hs : s ∈ V) (ha : a ∈ V) :
    reachable (branch F s h x) a x ↔ reachable F a s := by
  constructor
  · intro path
    rcases Relation.ReflTransGen.cases_tail path with eq | ⟨u, hp, edge⟩
    · exact (hx (eq ▸ ha)).elim
    · change (u, x) ∈ branch F s h x at edge
      simp only [branch, Finset.mem_insert, Prod.mk.injEq] at edge
      rcases edge with ⟨_, he⟩ | ⟨he, _⟩ | he
      · exact (hd he.symm).elim
      · subst u
        rcases Relation.ReflTransGen.cases_tail hp with eq | ⟨v, hp', he'⟩
        · exact (hh (eq ▸ ha)).elim
        · change (v, h) ∈ branch F s h x at he'
          simp only [branch, Finset.mem_insert, Prod.mk.injEq] at he'
          rcases he' with ⟨rfl, _⟩ | ⟨_, eq⟩ | hf
          · exact ((reach_old ends hh hx hs).mp hp').2
          · exact (hd eq).elim
          · exact (hh (ends _ hf).2).elim
      · exact (hx (ends _ he).2).elim
  · intro hp
    have hr : reachable (branch F s h x) a s := (reach_old ends hh hx hs).mpr ⟨ha, hp⟩
    exact (hr.tail (Finset.mem_insert_self _ _)).tail
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

private theorem update_reach {N : Network} {F : Arcs} {s h x a : Nat}
    {i : Fin 3} {f : Fin 3 → Nat}
    (ends : ∀ e ∈ F, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices)
    (hh : h ∉ N.vertices) (hx : x ∉ N.vertices) (hd : h ≠ x)
    (hs : s ∈ N.vertices) (ha : a ∈ N.vertices)
    (ho : ∀ j, j ≠ i → f j ∈ N.vertices) (j : Fin 3) :
    reachable (branch F s h x) a (Function.update f i x j) ↔
      reachable F a (Function.update f i s j) := by
  by_cases eq : j = i
  · subst j
    simpa using reach_new ends hh hx hd hs ha
  · simp only [Function.update_of_ne eq]
    exact (reach_old ends hh hx (ho j eq)).trans ⟨And.right, fun hp => ⟨ha, hp⟩⟩

theorem attachment_union (N : Network) (p q h x : Nat) (i : Fin 3) (f : Fin 3 → Nat)
    (root : N.root ∈ N.vertices)
    (ends : ∀ e ∈ N.arcs, e.1 ∈ N.vertices ∧ e.2 ∈ N.vertices)
    (hp : p ∈ N.vertices) (hq : q ∈ N.vertices)
    (hh : h ∉ N.vertices) (hx : x ∉ N.vertices) (hd : h ≠ x)
    (ho : ∀ j, j ≠ i → f j ∈ N.vertices) :
    displayAt (linkProbes N p q h x) (Function.update f i x) ↔
      displayAt N (Function.update f i p) ∨ displayAt N (Function.update f i q) := by
  have hOld {F : Arcs} {s a : Nat} (hf : N.switch F)
      (r₀ : reachable (branch F s h x) a (Function.update f i x 0))
      (r₁ : reachable (branch F s h x) a (Function.update f i x 1)) :
      a ∈ N.vertices := by
    by_cases hi : (0 : Fin 3) = i
    · have neq : (1 : Fin 3) ≠ i := by rw [← hi]; decide
      rw [Function.update_of_ne neq] at r₁
      exact ((reach_old (fun e he => ends e (hf.1 he)) hh hx (ho 1 neq)).mp r₁).1
    · rw [Function.update_of_ne hi] at r₀
      exact ((reach_old (fun e he => ends e (hf.1 he)) hh hx (ho 0 hi)).mp r₀).1
  constructor
  · rintro ⟨G, hg, a, _, r₀, r₁, r₂⟩
    obtain ⟨F, s, hf, hs, rfl⟩ := split_switch ends root hh hx hd hg
    have ha := hOld hf r₀ r₁
    have hsOld := hs.elim (fun he => he ▸ hp) (fun he => he ▸ hq)
    have he := update_reach (fun e hm => ends e (hf.1 hm)) hh hx hd hsOld ha ho
    have hdisp : displayAt N (Function.update f i s) :=
      ⟨F, hf, a, ha, (he 0).mp r₀, (he 1).mp r₁, fun hm => r₂ ((he 2).mpr hm)⟩
    rcases hs with rfl | rfl
    · exact Or.inl hdisp
    · exact Or.inr hdisp
  · have transport {s : Nat} (hso : s ∈ N.vertices) (hs : s = p ∨ s = q)
        (hdsp : displayAt N (Function.update f i s)) :
        displayAt (linkProbes N p q h x) (Function.update f i x) := by
      obtain ⟨F, hf, a, ha, r₀, r₁, r₂⟩ := hdsp
      have he := update_reach (fun e hm => ends e (hf.1 hm)) hh hx hd hso ha ho
      exact ⟨branch F s h x, branch_switch ends hh hx hd hs hf, a,
        by simp [linkProbes, ha], (he 0).mpr r₀, (he 1).mpr r₁, fun hm => r₂ ((he 2).mp hm)⟩
    exact fun hm => hm.elim (transport hp (Or.inl rfl)) (transport hq (Or.inr rfl))

end AttachmentPairs
