module

public import MarkovSwitching.Defs

public section

set_option autoImplicit false

open scoped BigOperators

namespace MarkovSwitching

private theorem mem_parents {n : ℕ} (A : Finset (Fin n × Fin n)) {u v : Fin n} :
    u ∈ Parents A v ↔ (u, v) ∈ A := by simp [Parents]

private theorem path_snoc {n : ℕ} {A : Finset (Fin n × Fin n)} {u v : Fin n}
    (trail : List (Fin n)) :
    Path A u (trail ++ [v]) ↔
      Path A u trail ∧ ((u :: trail).getLast (by simp), v) ∈ A := by
  induction trail generalizing u with
  | nil => simp [Path]
  | cons start trail ih =>
    rw [List.cons_append]
    simp only [Path, ih, List.getLast_cons_cons, and_assoc]

private theorem trail_last_map {n : ℕ} (f : Fin n → Fin n) (u : Fin n)
    (trail : List (Fin n)) :
    (f u :: trail.map f).getLast (by simp) = f ((u :: trail).getLast (by simp)) := by
  induction trail generalizing u with
  | nil => rfl
  | cons v trail ih => simpa using ih v

private theorem path_map {n : ℕ} {A B : Finset (Fin n × Fin n)} (f : Fin n → Fin n)
    (hArc : ∀ u v, (u, v) ∈ A → (f u, f v) ∈ B) {u : Fin n}
    {trail : List (Fin n)} (hpath : Path A u trail) :
    Path B (f u) (trail.map f) := by
  induction trail generalizing u with
  | nil => trivial
  | cons v trail ih => exact ⟨hArc _ _ hpath.1, ih hpath.2⟩

private theorem path_start_unique {n : ℕ} {A : Finset (Fin n × Fin n)}
    (hparent : ∀ z, (Parents A z).card ≤ 1)
    (trail tail : List (Fin n)) {u v : Fin n}
    (hLen : trail.length = tail.length) (htrail : Path A u trail) (htail : Path A v tail)
    (hend : (u :: trail).getLast (by simp) = (v :: tail).getLast (by simp)) : u = v := by
  induction trail using List.reverseRecOn generalizing u v tail with
  | nil =>
    have : tail = [] := List.length_eq_zero_iff.mp hLen.symm
    subst tail
    exact hend
  | append_singleton trail z ih =>
    cases tail using List.reverseRecOn with
    | nil => simp at hLen
    | append_singleton tail w =>
      have hzw : z = w := by simpa only [← List.cons_append, List.getLast_append_singleton] using hend
      subst w
      obtain ⟨hp, hp_last⟩ := (path_snoc trail).mp htrail
      obtain ⟨hq, hq_last⟩ := (path_snoc tail).mp htail
      have equalLast := Finset.card_le_one_iff.mp (hparent z)
        ((mem_parents A).mpr hp_last) ((mem_parents A).mpr hq_last)
      apply ih tail (by simpa using hLen) hp hq equalLast

private theorem switch_parent_bound {m n : ℕ} {N : Network m n}
    {A B : Finset (Fin n × Fin n)} (hA : IsSwitch N A) (hsub : B ⊆ A) (v : Fin n) :
    (Parents B v).card ≤ 1 := by
  have hs : Parents B v ⊆ Parents A v := fun _ hu =>
    (mem_parents A).mpr (hsub ((mem_parents B).mp hu))
  apply (Finset.card_le_card hs).trans
  by_cases hv : v = N.root
  · subst v
    simp [hA.2.1]
  · rw [hA.2.2 _ hv]

private theorem normal_path_in_subgraph {m n : ℕ} {N : Network m n}
    {A : Finset (Fin n × Fin n)} {u : Fin n} {trail : List (Fin n)}
    (hpath : Path N.arc u trail) (hunique : ∀ v ∈ trail, (Parents N.arc v).card = 1)
    (hkeep : ∀ v ∈ trail, ∃ w, (w, v) ∈ A) (hsub : A ⊆ N.arc) :
    Path A u trail := by
  induction trail generalizing u with
  | nil => trivial
  | cons v trail ih =>
    obtain ⟨w, hw⟩ := hkeep v (by simp)
    have hbound : (Parents N.arc v).card ≤ 1 := (hunique v (by simp)).le
    have heq := Finset.card_le_one_iff.mp hbound
      ((mem_parents N.arc).mpr hpath.1) ((mem_parents N.arc).mpr (hsub hw))
    refine ⟨heq.symm ▸ hw, ih hpath.2 ?_ ?_⟩
    · exact fun x hx => hunique x (List.mem_cons_of_mem _ hx)
    · exact fun x hx => hkeep x (List.mem_cons_of_mem _ hx)

private theorem has_switch_parent {m n : ℕ} {N : Network m n}
    {A : Finset (Fin n × Fin n)} (hA : IsSwitch N A) {v : Fin n} (hv : v ≠ N.root) :
    ∃ w, (w, v) ∈ A := by
  have hp : (Parents A v).Nonempty := Finset.card_pos.mp (by rw [hA.2.2 v hv]; decide)
  obtain ⟨w, hw⟩ := hp
  exact ⟨w, (mem_parents A).mp hw⟩

private theorem normal_trail_avoids_root {m n : ℕ} {N : Network m n}
    (hN : BaseNormal N) {u : Fin n} {trail : List (Fin n)} (hp : Path N.arc u trail)
    {v : Fin n} (hv : v ∈ trail) : v ≠ N.root := by
  induction trail generalizing u with
  | nil => simp at hv
  | cons w rest ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · rintro rfl
      exact hN.2.1 u N.root hp.1 (hN.1 u)
    · exact ih hp.2 hv

private theorem rigid_sample_trails {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {A B : Finset (Fin n × Fin n)} (f : Fin n ≃ Fin n) (hf : ArcIso N N A B f)
    (hparent : ∀ z, (Parents B z).card ≤ 1)
    (hkeep : ∀ {u} {trail : List (Fin n)}, Path N.arc u trail →
      (∀ z ∈ trail, (Parents N.arc z).card = 1) → Path A u trail ∧ Path B u trail) :
    ∀ u, f u = u := by
  intro u
  obtain ⟨trail, hp, ha, hnormal⟩ := hN.2.2.2.2 u
  obtain ⟨hA, hB⟩ := hkeep hp hnormal
  have ffix : f ((u :: trail).getLast (by simp)) = (u :: trail).getLast (by simp) := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    rw [← hi, hf.2.1 i]
  refine path_start_unique hparent (trail.map f) trail (by simp) ?_ hB ?_
  · exact path_map f (fun a b => (hf.2.2 a b).mp) hA
  · exact (trail_last_map f u trail).trans ffix

theorem distinct_switches {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {A B : Finset (Fin n × Fin n)} (hA : IsSwitch N A) (hB : IsSwitch N B)
    (f : Fin n ≃ Fin n) (hf : ArcIso N N A B f) : A = B := by
  have identity : ∀ u, f u = u := by
    apply rigid_sample_trails N hN f hf (switch_parent_bound hB (by rfl))
    intro u trail hp hn
    have keep (C : Finset (Fin n × Fin n)) (hC : IsSwitch N C) : Path C u trail :=
      normal_path_in_subgraph hp hn (fun _ hz =>
        has_switch_parent hC (normal_trail_avoids_root hN hp hz)) hC.1
    exact ⟨keep A hA, keep B hB⟩
  ext ⟨u, v⟩
  simpa [identity] using hf.2.2 u v

theorem unique_cut_alignment {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {A B : Finset (Fin n × Fin n)} {p q v : Fin n}
    (move : Reattached N A B p q v) (f : Fin n ≃ Fin n) (_hv : f v = v)
    (hf : ArcIso N N (A.erase (p, v)) (B.erase (q, v)) f) :
    ∀ u, f u = u := by
  obtain ⟨hA, hB, hpq, hp, hq, _⟩ := move
  have notNormal : (Parents N.arc v).card ≠ 1 := by
    intro h
    exact hpq (Finset.card_le_one_iff.mp h.le
      ((mem_parents N.arc).mpr (hA.1 hp)) ((mem_parents N.arc).mpr (hB.1 hq)))
  apply rigid_sample_trails N hN f hf (switch_parent_bound hB (Finset.erase_subset _ _))
  intro u trail htrail hn
  have keep (C : Finset (Fin n × Fin n)) (c : Fin n) (hC : IsSwitch N C) :
      Path (C.erase (c, v)) u trail := by
    apply normal_path_in_subgraph htrail hn _ ((Finset.erase_subset _ _).trans hC.1)
    intro x hx
    have hxv : x ≠ v := fun h => notNormal (h ▸ hn x hx)
    obtain ⟨w, hw⟩ := has_switch_parent hC (normal_trail_avoids_root hN htrail hx)
    exact ⟨w, Finset.mem_erase.mpr ⟨fun eq => hxv (congrArg Prod.snd eq), hw⟩⟩
  exact ⟨keep A p hA, keep B q hB⟩

private theorem last_has_parent {n : ℕ} {A : Finset (Fin n × Fin n)}
    {u : Fin n} (trail : List (Fin n)) (hnt : trail ≠ []) (hp : Path A u trail) :
    ∃ w, (w, (u :: trail).getLast (by simp)) ∈ A := by
  cases trail using List.reverseRecOn with
  | nil => exact (hnt rfl).elim
  | append_singleton trail z =>
    obtain ⟨_, hlast⟩ := (path_snoc trail).mp hp
    exact ⟨_, by simpa only [← List.cons_append, List.getLast_append_singleton] using hlast⟩

private theorem no_loop {m n : ℕ} {N : Network m n} (hN : BaseNormal N) (u : Fin n) :
    (u, u) ∉ N.arc := fun he => hN.2.1 u u he ⟨[], trivial, rfl⟩

theorem parents_incomparable {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {p q v : Fin n} (hp : (p, v) ∈ N.arc) (hq : (q, v) ∈ N.arc) (hpq : p ≠ q) :
    ¬ Reaches N.arc p q ∧ ¬ Reaches N.arc q p := by
  have hpv : p ≠ v := by rintro rfl; exact no_loop hN _ hp
  have hqv : q ≠ v := by rintro rfl; exact no_loop hN _ hq
  refine ⟨?_, ?_⟩
  · intro h
    exact hN.2.2.1 p v hp q hpq.symm hqv h ⟨[v], ⟨hq, trivial⟩, rfl⟩
  · intro h
    exact hN.2.2.1 q v hq p hpq hpv h ⟨[v], ⟨hp, trivial⟩, rfl⟩

private theorem extend_switch {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    (required : Finset (Fin n × Fin n)) (hsub : required ⊆ N.arc)
    (unique : ∀ a b w, (a, w) ∈ required → (b, w) ∈ required → a = b) :
    ∃ A : Finset (Fin n × Fin n), IsSwitch N A ∧ required ⊆ A := by
  classical
  have reachParent (w : Fin n) (hw : w ≠ N.root) : ∃ a, (a, w) ∈ N.arc := by
    obtain ⟨trail, hp, hlast⟩ := hN.1 w
    have hnt : trail ≠ [] := by
      intro he
      subst trail
      exact hw hlast.symm
    obtain ⟨a, ha⟩ := last_has_parent trail hnt hp
    exact ⟨a, hlast ▸ ha⟩
  have no_root (a : Fin n) : (a, N.root) ∉ N.arc := fun h =>
    hN.2.1 a _ h (hN.1 a)
  let pick (w : Fin n) := if hw : w = N.root then N.root
    else if hr : ∃ a, (a, w) ∈ required then Classical.choose hr
    else Classical.choose (reachParent w hw)
  have valid (w : Fin n) (hw : w ≠ N.root) : (pick w, w) ∈ N.arc := by
    by_cases hr : ∃ a, (a, w) ∈ required
    · simpa [pick, hw, hr] using hsub (Classical.choose_spec hr)
    · simpa [pick, hw, hr] using Classical.choose_spec (reachParent w hw)
  let s := (Finset.univ.erase N.root).image (fun w => (pick w, w))
  have parents (w : Fin n) :
      Parents s w = if w = N.root then ∅ else {pick w} := by
    ext x
    rw [mem_parents s]
    change _ ∈ Finset.image _ _ ↔ _
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Prod.mk.injEq]
    by_cases hw : w = N.root
    · subst w
      simp
    · simp [hw, eq_comm (a := x)]
  have hs : IsSwitch N s := by
    refine ⟨?_, by simp [parents], fun w hw => by simp [parents, hw]⟩
    intro edge he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    exact valid w (Finset.mem_erase.mp hw).1
  refine ⟨s, hs, ?_⟩
  rintro ⟨a, w⟩ h
  have hw : w ≠ N.root := by rintro rfl; exact no_root a (hsub h)
  have hr : ∃ b, (b, w) ∈ required := ⟨a, h⟩
  have eq : Classical.choose hr = a := unique _ _ w (Classical.choose_spec hr) h
  exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩,
    by simp [pick, hw, hr, eq]⟩

theorem choose_all_arcs {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    (u v : Fin n) : (u, v) ∈ N.arc ↔ ∃ s : Switch N, (u, v) ∈ s.val := by
  classical
  constructor
  · intro e
    have single : ({(u, v)} : Finset (Fin n × Fin n)) ⊆ N.arc :=
      (Finset.singleton_subset_iff.mpr e)
    obtain ⟨s, hs, keep⟩ := extend_switch N hN {(u, v)} single (by
      intro a b w ha hb
      simp only [Finset.mem_singleton, Prod.mk.injEq] at ha hb
      exact ha.1.trans hb.1.symm)
    exact ⟨⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs.1, hs⟩⟩,
      keep (Finset.mem_singleton_self _)⟩
  · rintro ⟨s, e⟩
    exact (Finset.mem_powerset.mp (Finset.mem_filter.mp s.property).1) e

theorem expose_arc {m n : ℕ} (N : Network m n) (hN : BaseNormal N)
    {u v : Fin n} (e : (u, v) ∈ N.arc) :
    ∃ A : Finset (Fin n × Fin n), IsSwitch N A ∧ (u, v) ∈ A ∧
      (u ∈ N.X ∨ 2 ≤ (Children A u).card) ∧
      (v ∈ N.X ∨ 2 ≤ (Children A v).card) := by
  let required := N.arc.filter (fun edge => edge.1 = u ∨ edge.1 = v)
  obtain ⟨A, hA, keep⟩ := extend_switch N hN required (Finset.filter_subset _ _) (by
    intro a b w ha hb
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
    change a = u ∨ a = v at ha'
    change b = u ∨ b = v at hb'
    have uv : u ≠ v := by
      rintro rfl
      exact no_loop hN _ e
    rcases ha' with hau | hav <;> rcases hb' with hbu | hbv
    · exact hau.trans hbu.symm
    · subst a
      subst b
      exact False.elim ((parents_incomparable N hN ha hb uv).1 ⟨[v], ⟨e, trivial⟩, rfl⟩)
    · subst a
      subst b
      exact False.elim ((parents_incomparable N hN hb ha uv).1 ⟨[v], ⟨e, trivial⟩, rfl⟩)
    · exact hav.trans hbv.symm)
  have same (x : Fin n) (hx : x = u ∨ x = v) : Children A x = Children N.arc x := by
    ext y
    simp only [Children, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hA.1 h, fun h => keep (Finset.mem_filter.mpr ⟨h, hx⟩)⟩
  have survives (x : Fin n) (hx : x = u ∨ x = v) : x ∈ N.X ∨ 2 ≤ (Children A x).card := by
    rw [same x hx]
    by_cases h : (Children N.arc x).card ≤ 1
    · exact Or.inl (hN.2.2.2.1 x h)
    · exact Or.inr (by omega)
  exact ⟨A, hA, keep (Finset.mem_filter.mpr ⟨e, Or.inl rfl⟩),
    survives u (Or.inl rfl), survives v (Or.inr rfl)⟩

theorem transition_support {m n : ℕ} (N : Network m n) (eps : ℝ)
    (hzero : 0 < eps) (hone : eps < 1) (hhybrid : (Hybrids N).Nonempty) (s t : Switch N) :
    0 < transition N eps s t ↔ s = t ∨
      ∃ v ∈ Hybrids N, ∀ w ∈ Hybrids N, w ≠ v → Parents s.val w = Parents t.val w := by
  classical
  let agrees (v : Fin n) :=
    ∀ w ∈ Hybrids N, w ≠ v → Parents s.val w = Parents t.val w
  let term (v : Fin n) := if agrees v then (1 : ℝ) / (Parents N.arc v).card else 0
  have hn : 0 < (Hybrids N).card := Finset.card_pos.mpr hhybrid
  have hr : 0 < ((Hybrids N).card : ℝ) := by exact_mod_cast hn
  have nonneg (v : Fin n) : 0 ≤ term v := by unfold term; split <;> positivity
  have some_pos (v : Fin n) (hv : v ∈ Hybrids N) (ha : agrees v) : 0 < term v := by
    have hc : 0 < (Parents N.arc v).card := by
      have hh : 2 ≤ (Parents N.arc v).card := (Finset.mem_filter.mp hv).2
      omega
    simpa only [term, ite_eq_left ha] using
      one_div_pos.mpr (by exact_mod_cast hc : 0 < ((Parents N.arc v).card : ℝ))
  change 0 < transition N eps s t ↔ s = t ∨ ∃ v ∈ Hybrids N, agrees v
  unfold transition
  rw [ite_eq_right hn.ne']
  change (0 < (if s = t then 1 - eps else 0) + eps / (Hybrids N).card *
      (∑ v ∈ Hybrids N, term v)) ↔ _
  by_cases hs : s = t
  · rw [ite_eq_left hs]
    refine ⟨fun _ => Or.inl hs, fun _ => add_pos_of_pos_of_nonneg (sub_pos.mpr hone) ?_⟩
    exact mul_nonneg (div_pos hzero hr).le (Finset.sum_nonneg fun i _ => nonneg i)
  · rw [ite_eq_right hs, zero_add, show (s = t) = False from propext ⟨hs, False.elim⟩, false_or, mul_pos_iff_of_pos_left (div_pos hzero hr)]
    constructor
    · intro h
      by_contra hnone
      have sumzero : ∑ v ∈ Hybrids N, term v = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        exact ite_eq_right (fun hav => hnone ⟨v, hv, hav⟩)
      exact (ne_of_gt h) sumzero
    · rintro ⟨v, hv, ha⟩
      exact Finset.sum_pos' (fun i _ => nonneg i) ⟨v, hv, some_pos v hv ha⟩

end MarkovSwitching
