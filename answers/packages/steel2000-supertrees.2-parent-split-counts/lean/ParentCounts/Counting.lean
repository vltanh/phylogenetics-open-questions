module
public import ParentCounts.Hierarchy

/-! The inside and outside recurrences and the strict and majority thresholds. -/

public noncomputable section
namespace ParentCounts
open Finset
attribute [local instance] Classical.propDecidable

theorem terminal_count (x s : Side) (gs : List Source) (mode : Bool) (k : ℕ)
    (h : s.card = 1) : inside x gs mode k s = 1 := by
  cases k <;> simp [inside, h]

theorem inside_step (x s : Side) (gs : List Source) (mode : Bool) (k : ℕ)
    (h : s.card ≠ 1) :
    inside x gs mode (k+1) s =
      ∑ c ∈ arcs x gs mode s, ∏ a ∈ c, inside x gs mode k a := by
  simp [inside, h]

private def localFamily (x : Side) (o : ℕ) (gs : List Source) (mode : Bool) (s : Side) :
    Finset Hierarchy :=
  s.powerset.powerset.filter fun h =>
    topology (insert o s) o h ∧ (mode = true → binary h) ∧
      ∀ t ∈ h, 1 < t.card → allowed gs (atVertex x t h)

private theorem localFamily_mem {x : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    {s : Side} {h : Hierarchy} (ho : o ∉ s) :
    h ∈ localFamily x o gs mode s ↔
      topology (insert o s) o h ∧ (mode = true → binary h) ∧
        ∀ t ∈ h, 1 < t.card → allowed gs (atVertex x t h) := by
  constructor
  · exact fun hm => (Finset.mem_filter.mp hm).2
  · intro hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hm⟩
    intro a ha
    exact Finset.mem_powerset.mpr (by simpa only [erase_fresh_insert ho] using (hm.1.2.2.1 a ha).2)

private theorem localFamily_atClade {x s a : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    {h : Hierarchy} (ho : o ∉ s) (hh : h ∈ localFamily x o gs mode s) (ha : a ∈ h) :
    atClade h a ∈ localFamily x o gs mode a := by
  obtain ⟨ht, hb, hloc⟩ := (localFamily_mem ho).mp hh
  have hoa : o ∉ a := fun hm => Finset.notMem_erase _ _ ((ht.2.2.1 a ha).2 hm)
  apply (localFamily_mem hoa).mpr
  refine ⟨topology_atClade ht ha, fun hm => binary_atClade (hb hm), ?_⟩
  intro t ht' hsize
  obtain ⟨hth, hts⟩ := Finset.mem_filter.mp ht'
  unfold atVertex
  rw [parts_atClade hts]
  exact hloc t hth hsize

private theorem arc_child_lt {x s : Side} {gs : List Source} {mode : Bool}
    {c : Hierarchy} (hc : c ∈ arcs x gs mode s) (a : c) : a.val.card < s.card :=
  Finset.card_lt_card (partition_member (Finset.mem_filter.mp hc).2.1 a.property).2

private theorem localFamily_glue {x s : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    {c : Hierarchy} (ho : o ∉ s) (hc : c ∈ arcs x gs mode s) {children : c → Hierarchy}
    (hchildren : ∀ a : c, children a ∈ localFamily x o gs mode a.val) :
    glue s c children ∈ localFamily x o gs mode s := by
  obtain ⟨_, hp, hb, ha⟩ := Finset.mem_filter.mp hc
  have noAnchor (a : c) : o ∉ a.val := fun hm =>
    ho ((Finset.ssubset_iff_subset_ne.mp (partition_member hp a.property).2).1 hm)
  have htop (a : c) := ((localFamily_mem (noAnchor a)).mp (hchildren a)).1
  have hparts := parts_glue ho hp htop
  apply (localFamily_mem ho).mpr
  refine ⟨glue_topology ho hp htop, ?_, ?_⟩
  · intro hm t ht hsize
    rcases mem_glue.mp ht with rfl | ⟨a, hta⟩
    · rw [hparts]
      exact hb hm
    · have hbSub := ((localFamily_mem (noAnchor a)).mp (hchildren a)).2.1 hm
      have hsub : t ⊆ a.val := by
        simpa only [erase_fresh_insert (noAnchor a)] using ((htop a).2.2.1 t hta).2
      rw [← parts_atClade hsub, atClade_glue ho hp htop a]
      exact hbSub t hta hsize
  · intro t ht hsize
    rcases mem_glue.mp ht with rfl | ⟨a, hta⟩
    · unfold atVertex
      rwa [hparts]
    · have hloc := ((localFamily_mem (noAnchor a)).mp (hchildren a)).2.2 t hta hsize
      have hsub : t ⊆ a.val := by
        simpa only [erase_fresh_insert (noAnchor a)] using ((htop a).2.2.1 t hta).2
      unfold atVertex at hloc ⊢
      rw [← parts_atClade hsub, atClade_glue ho hp htop a]
      exact hloc

private theorem localFamily_leaf {x s : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    (ho : o ∉ s) (hs : s.card = 1) : localFamily x o gs mode s = { {s} } := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hs
  ext h
  constructor
  · intro hh
    have htop := ((localFamily_mem ho).mp hh).1
    apply Finset.mem_singleton.mpr
    ext a
    constructor
    · intro ha
      obtain ⟨hane, hsub⟩ := htop.2.2.1 a ha
      rw [erase_fresh_insert ho, ht] at hsub
      obtain ⟨u, hu⟩ := hane
      have hEq : u = t := Finset.mem_singleton.mp (hsub hu)
      have hst : s ⊆ a := by rw [ht]; exact Finset.singleton_subset_iff.mpr (hEq ▸ hu)
      rw [← ht] at hsub
      exact Finset.mem_singleton.mpr (Finset.Subset.antisymm hsub hst)
    · intro ha
      rw [Finset.mem_singleton.mp ha, ← erase_fresh_insert ho]
      exact htop.2.1
  · intro hh
    rw [Finset.mem_singleton.mp hh]
    have hspos : s.Nonempty := Finset.card_pos.mp (by omega)
    apply (localFamily_mem ho).mpr
    refine ⟨topology_core (Finset.mem_insert_self _ _) (by simp [erase_fresh_insert ho])
      ?_ ?_ ?_, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_singleton.mp ha, erase_fresh_insert ho]
      exact ⟨hspos, subset_rfl⟩
    · intro a ha
      rw [erase_fresh_insert ho, ht] at ha
      rw [Finset.mem_singleton.mp ha, ← ht]
      exact Finset.mem_singleton_self _
    · intro a ha b hb
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact Or.inr (Or.inl subset_rfl)
    · intro _ a ha hsize
      rw [Finset.mem_singleton.mp ha, hs] at hsize
      omega
    · intro a ha hsize
      rw [Finset.mem_singleton.mp ha, hs] at hsize
      omega

private theorem localFamily_card_step {x s : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    (ho : o ∉ s) (hsize : 1 < s.card) :
    (localFamily x o gs mode s).card =
      ∑ c ∈ arcs x gs mode s, ∏ a ∈ c, (localFamily x o gs mode a).card := by
  classical
  let Choice := Σ c : arcs x gs mode s, (a : c.val) → localFamily x o gs mode a.val
  let Tree := localFamily x o gs mode s
  let build (p : Choice) : Tree := ⟨glue s p.1.val (fun a => (p.2 a).val),
    localFamily_glue ho p.1.property (fun a => (p.2 a).property)⟩
  have root_choice (p : Choice) : parts s (build p).val = p.1.val := by
    have hp := (Finset.mem_filter.mp p.1.property).2.1
    exact parts_glue ho hp fun a =>
      ((localFamily_mem (fun hm => ho ((Finset.ssubset_iff_subset_ne.mp
        (partition_member hp a.property).2).1 hm))).mp (p.2 a).property).1
  have inject : Function.Injective build := by
    rintro ⟨a, h₁⟩ ⟨b, h₂⟩ he
    have heq : a = b := Subtype.ext ((root_choice ⟨a,h₁⟩).symm.trans
      ((congrArg (fun p : Tree => parts s p.val) he).trans (root_choice ⟨b,h₂⟩)))
    subst b
    congr 1
    funext j
    apply Subtype.ext
    have hp := (Finset.mem_filter.mp a.property).2.1
    have noAnchor (j : a.val) : o ∉ j.val := fun hm =>
      ho ((Finset.ssubset_iff_subset_ne.mp (partition_member hp j.property).2).1 hm)
    have htop₁ (j : a.val) := ((localFamily_mem (noAnchor j)).mp (h₁ j).property).1
    have htop₂ (j : a.val) := ((localFamily_mem (noAnchor j)).mp (h₂ j).property).1
    have hsame := congrArg (fun r : Tree => atClade r.val j.val) he
    exact (atClade_glue ho hp htop₁ j).symm.trans (hsame.trans (atClade_glue ho hp htop₂ j))
  have surject : Function.Surjective build := by
    intro h
    obtain ⟨ht, hb, hl⟩ := (localFamily_mem ho).mp h.property
    have hroot : s ∈ h.val := by simpa only [erase_fresh_insert ho] using ht.2.1
    let c := parts s h.val
    have hpart : partitions s c := ht.2.2.2.2.2 s hroot hsize
    have hmem : c ∈ arcs x gs mode s := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (fun a ha => Finset.mem_powerset.mpr
        (Finset.ssubset_iff_subset_ne.mp (partition_member hpart ha).2).1),
        hpart, fun hm => hb hm s hroot hsize, hl s hroot hsize⟩
    refine ⟨⟨⟨c, hmem⟩, fun a => ⟨atClade h.val a.val,
      localFamily_atClade ho h.property (Finset.mem_filter.mp a.property).1⟩⟩, ?_⟩
    apply Subtype.ext
    have hdecomp := root_decomposition ht
    rw [erase_fresh_insert ho] at hdecomp
    have he : glue s c (fun a => atClade h.val a.val) = insert s (c.biUnion (atClade h.val)) := by
      ext t
      rw [mem_glue, Finset.mem_insert, Finset.mem_biUnion]
      exact or_congr_right ⟨fun ⟨a,ha⟩ => ⟨a.val,a.property,ha⟩,
        fun ⟨a,ha,htar⟩ => ⟨⟨a,ha⟩,htar⟩⟩
    exact he.trans hdecomp.symm
  calc
    (localFamily x o gs mode s).card = Fintype.card Tree := (Fintype.card_coe _).symm
    _ = Fintype.card Choice := Fintype.card_congr (Equiv.ofBijective build ⟨inject, surject⟩).symm
    _ = _ := by
      unfold Choice
      simp only [Fintype.card_sigma, Fintype.card_pi, Fintype.card_coe, Finset.univ_eq_attach]
      have hprod (c : Hierarchy) :
          ∏ a ∈ c.attach, (localFamily x o gs mode a.val).card =
            ∏ a ∈ c, (localFamily x o gs mode a).card :=
        Finset.prod_attach c (fun a => (localFamily x o gs mode a).card)
      simp_rw [hprod]
      exact Finset.sum_attach (arcs x gs mode s)
        (fun c : Hierarchy => ∏ a ∈ c, (localFamily x o gs mode a).card)

private theorem inside_localFamily {x s : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    (k : ℕ) (ho : o ∉ s) (hs : s.Nonempty) (hsize : s.card ≤ k+1) :
    inside x gs mode k s = (localFamily x o gs mode s).card := by
  induction k generalizing s with
  | zero =>
    have hcard : s.card = 1 := by have := hs.card_pos; omega
    simp [inside, hcard, localFamily_leaf (x := x) (gs := gs) (mode := mode) ho hcard]
  | succ k ih =>
    by_cases hcard : s.card = 1
    · simp [inside, hcard, localFamily_leaf (x := x) (gs := gs) (mode := mode) ho hcard]
    · have large : 1 < s.card := by have := hs.card_pos; omega
      rw [inside, ite_eq_right hcard, localFamily_card_step ho large]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.prod_congr rfl
      intro a ha
      have hparts := (Finset.mem_filter.mp hc).2.1
      obtain ⟨hn, hlt⟩ := partition_member hparts ha
      have hca := Finset.card_lt_card hlt
      exact ih (fun h => ho ((Finset.ssubset_iff_subset_ne.mp hlt).1 h)) hn (by omega)

private theorem parents_localFamily (x : Side) (o : ℕ) (gs : List Source) (mode : Bool)
    (hx : 3 ≤ x.card) (ho : o ∈ x) (hv : validInput x gs) :
    parents x o gs mode = localFamily x o gs mode (x.erase o) := by
  have haf : o ∉ x.erase o := Finset.notMem_erase _ _
  ext h
  rw [localFamily_mem haf, Finset.insert_erase ho]
  constructor
  · intro hm
    obtain ⟨ht, hb, hd⟩ := (Finset.mem_filter.mp hm).2
    exact ⟨ht, hb, (local_test x o gs h hx ht hv).mp hd⟩
  · rintro ⟨ht, hb, hl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, ht, hb, (local_test x o gs h hx ht hv).mpr hl⟩
    intro s hs
    exact Finset.mem_powerset.mpr ((ht.2.2.1 s hs).2.trans (Finset.erase_subset _ _))

theorem parent_count (x : Side) (o : ℕ) (gs : List Source) (mode : Bool)
    (hx : 3 ≤ x.card) (ho : o ∈ x) (hv : validInput x gs) :
    (parents x o gs mode).card = ways x gs mode (x.erase o) := by
  have haf : o ∉ x.erase o := Finset.notMem_erase _ _
  rw [parents_localFamily x o gs mode hx ho hv]
  have hroot : (x.erase o).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem ho]
    omega
  exact (inside_localFamily x.card haf hroot
    ((Finset.card_le_card (Finset.erase_subset _ _)).trans (Nat.le_succ _))).symm

private def strictAncestors (x : Side) (o : ℕ) (s : Side) : Finset Side :=
  (x.erase o).powerset.filter (s ⊂ ·)

private def containingArcs (x s v : Side) (gs : List Source) (mode : Bool) : Finset Hierarchy :=
  (arcs x gs mode v).filter (s ∈ ·)

private def Context (x : Side) (o : ℕ) (gs : List Source) (mode : Bool) : ℕ → Side → Type
  | 0, s => if s = x.erase o then Unit else Empty
  | k+1, s => if s = x.erase o then Unit else
      (v : strictAncestors x o s) × (c : containingArcs x s v.val gs mode) ×
        (Context x o gs mode k v.val × ((a : c.val.erase s) → localFamily x o gs mode a.val))

private noncomputable def contextFintype (x : Side) (o : ℕ) (gs : List Source) (mode : Bool) :
    (k : ℕ) → (s : Side) → Fintype (Context x o gs mode k s)
  | 0, s => by
    unfold Context
    split <;> infer_instance
  | k+1, s => by
    unfold Context
    split
    · infer_instance
    · letI : ∀ v : strictAncestors x o s, Fintype (Context x o gs mode k v.val) :=
        fun v => contextFintype x o gs mode k v.val
      infer_instance

private theorem context_card (x : Side) (o : ℕ) (gs : List Source) (mode : Bool)
    (k : ℕ) (s : Side) :
    @Fintype.card (Context x o gs mode k s) (contextFintype x o gs mode k s) =
      outside x o gs mode k s := by
  classical
  induction k generalizing s with
  | zero =>
    by_cases hroot : s = x.erase o
    · letI : Fintype (Context x o gs mode 0 s) := contextFintype x o gs mode 0 s
      have eq : Context x o gs mode 0 s = Unit := by simp [Context, hroot]
      have count := Fintype.card_congr (Equiv.cast eq)
      simpa [outside, hroot] using count
    · letI : Fintype (Context x o gs mode 0 s) := contextFintype x o gs mode 0 s
      have eq : Context x o gs mode 0 s = Empty := by simp [Context, hroot]
      have count := Fintype.card_congr (Equiv.cast eq)
      simpa [outside, hroot] using count
  | succ k ih =>
    letI : Fintype (Context x o gs mode (k+1) s) := contextFintype x o gs mode (k+1) s
    by_cases hroot : s = x.erase o
    · have eq : Context x o gs mode (k+1) s = Unit := by simp [Context, hroot]
      have count := Fintype.card_congr (Equiv.cast eq)
      simpa [outside, hroot] using count
    · let Ancestors := strictAncestors x o s
      letI (v : Ancestors) : Fintype (Context x o gs mode k v.val) := contextFintype x o gs mode k v.val
      let Branch := (v : Ancestors) × (c : containingArcs x s v.val gs mode) ×
        (Context x o gs mode k v.val × ((a : c.val.erase s) → localFamily x o gs mode a.val))
      have eq : Context x o gs mode (k+1) s = Branch := by simp [Branch, Ancestors, Context, hroot]
      have count := Fintype.card_congr (Equiv.cast eq)
      rw [count, outside, ite_eq_right hroot]
      unfold Branch Ancestors
      simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_pi, Fintype.card_coe, Finset.univ_eq_attach]
      have fact (a : Side) (ha : a ∈ (x.erase o).powerset) (hn : a.Nonempty) :
          ways x gs mode a = (localFamily x o gs mode a).card := by
        have hsub := Finset.mem_powerset.mp ha
        have no_anchor : o ∉ a := fun hm => Finset.notMem_erase _ _ (hsub hm)
        have hd := (Finset.card_le_card (hsub.trans (Finset.erase_subset _ _))).trans (Nat.le_succ _)
        exact inside_localFamily x.card no_anchor hn hd
      calc
        _ = ∑ v ∈ (strictAncestors x o s).attach, ∑ c ∈ (containingArcs x s v.val gs mode).attach,
            outside x o gs mode k v.val * ∏ a ∈ c.val.erase s, ways x gs mode a := by
          apply Finset.sum_congr rfl
          intro v _
          apply Finset.sum_congr rfl
          intro c _
          rw [ih]
          congr 1
          have hexpand := Finset.prod_attach (c.val.erase s) (fun a => (localFamily x o gs mode a).card)
          rw [hexpand]
          apply Finset.prod_congr rfl
          intro a ha
          have ha' : a ∈ c.val := Finset.mem_of_mem_erase ha
          have hc := (Finset.mem_filter.mp c.property).1
          have hpart := (Finset.mem_filter.mp hc).2.1
          have hs := (Finset.ssubset_iff_subset_ne.mp (partition_member hpart ha').2).1
          have hv := Finset.mem_powerset.mp (Finset.mem_filter.mp v.property).1
          exact (fact a (Finset.mem_powerset.mpr (hs.trans hv)) (partition_member hpart ha').1).symm
        _ = _ := by
          have hsum (v : Side) :
              (∑ c ∈ (containingArcs x s v gs mode).attach,
                outside x o gs mode k v * ∏ a ∈ c.val.erase s, ways x gs mode a) =
              ∑ c ∈ containingArcs x s v gs mode,
                outside x o gs mode k v * ∏ a ∈ c.erase s, ways x gs mode a :=
            Finset.sum_attach (containingArcs x s v gs mode)
              (fun c => outside x o gs mode k v * ∏ a ∈ c.erase s, ways x gs mode a)
          simp_rw [hsum]
          exact Finset.sum_attach (strictAncestors x o s)
            (fun v => ∑ c ∈ containingArcs x s v gs mode,
              outside x o gs mode k v * ∏ a ∈ c.erase s, ways x gs mode a)

private def replaceChild {x s : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    {c : Hierarchy} (tree : localFamily x o gs mode s)
    (siblings : (a : c.erase s) → localFamily x o gs mode a.val)
    (a : c) : localFamily x o gs mode a.val :=
  if he : a.val = s then he.symm ▸ tree
  else siblings ⟨a.val, Finset.mem_erase.mpr ⟨he, a.property⟩⟩

private theorem replaceChild_self {x s : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    {c : Hierarchy} (tree : localFamily x o gs mode s)
    (siblings : (a : c.erase s) → localFamily x o gs mode a.val) (hs : s ∈ c) :
    replaceChild tree siblings ⟨s,hs⟩ = tree := by simp [replaceChild]

private theorem ancestor_no_anchor {x s : Side} {o : ℕ}
    (v : strictAncestors x o s) : o ∉ v.val := fun hm =>
  Finset.notMem_erase o x (Finset.mem_powerset.mp (Finset.mem_filter.mp v.property).1 hm)

private def growContext {x s : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    {v : strictAncestors x o s} (c : containingArcs x s v.val gs mode)
    (tree : localFamily x o gs mode s)
    (siblings : (a : c.val.erase s) → localFamily x o gs mode a.val) :
    localFamily x o gs mode v.val :=
  ⟨glue v.val c.val (fun a => (replaceChild tree siblings a).val),
    localFamily_glue (ancestor_no_anchor v) (Finset.mem_filter.mp c.property).1
      (fun a => (replaceChild tree siblings a).property)⟩

private theorem atClade_self {x s : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    (tree : localFamily x o gs mode s) : atClade tree.val s = tree.val := by
  unfold atClade
  rw [Finset.filter_true_of_mem]
  intro a ha
  exact Finset.mem_powerset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp tree.property).1 ha)

private theorem atClade_idem {h : Hierarchy} {s t : Side} (hst : s ⊆ t) :
    atClade (atClade h t) s = atClade h s := by
  ext a
  simp only [atClade, Finset.mem_filter]
  exact ⟨fun ⟨⟨ha, _⟩, hs⟩ => ⟨ha, hs⟩, fun ⟨ha, hs⟩ => ⟨⟨ha, hs.trans hst⟩, hs⟩⟩

private theorem grow_atClade {x s : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    {v : strictAncestors x o s} (c : containingArcs x s v.val gs mode)
    (tree : localFamily x o gs mode s)
    (siblings : (a : c.val.erase s) → localFamily x o gs mode a.val) :
    atClade (growContext c tree siblings).val s = tree.val := by
  obtain ⟨hc, hs⟩ := Finset.mem_filter.mp c.property
  have hp := (Finset.mem_filter.mp hc).2.1
  have htop (a : c.val) : topology (insert o a.val) o (replaceChild tree siblings a).val :=
    ((localFamily_mem (fun hm => ancestor_no_anchor v
      ((Finset.ssubset_iff_subset_ne.mp (partition_member hp a.property).2).1 hm))).mp
        (replaceChild tree siblings a).property).1
  have h := atClade_glue (ancestor_no_anchor v) hp htop ⟨s,hs⟩
  exact h.trans (congrArg Subtype.val (replaceChild_self tree siblings hs))

private noncomputable def fillContext (x : Side) (o : ℕ) (gs : List Source) (mode : Bool) :
    (k : ℕ) → (s : Side) → Context x o gs mode k s → localFamily x o gs mode s →
      localFamily x o gs mode (x.erase o)
  | 0, s, ctx, tree => by
    by_cases he : s = x.erase o
    · exact he ▸ tree
    · have empty : Empty := (if_neg he : Context x o gs mode 0 s = Empty) ▸ ctx
      exact Empty.elim empty
  | k+1, s, ctx, tree => by
    by_cases he : s = x.erase o
    · exact he ▸ tree
    · let branch : (v : strictAncestors x o s) × (c : containingArcs x s v.val gs mode) ×
          (Context x o gs mode k v.val × ((a : c.val.erase s) → localFamily x o gs mode a.val)) :=
          cast (ite_eq_right he : Context x o gs mode (k+1) s = _) ctx
      exact fillContext x o gs mode k branch.1.val branch.2.2.1
        (growContext branch.2.1 tree branch.2.2.2)

private theorem context_first_step {x s : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    (k : ℕ) (hroot : s ≠ x.erase o) (v : strictAncestors x o s)
    (c : containingArcs x s v.val gs mode) (ctx : Context x o gs mode k v.val)
    (siblings : (a : c.val.erase s) → localFamily x o gs mode a.val)
    (tree : localFamily x o gs mode s) :
    fillContext x o gs mode (k+1) s
      (cast (ite_eq_right hroot : Context x o gs mode (k+1) s = _).symm ⟨v,c,ctx,siblings⟩) tree =
      fillContext x o gs mode k v.val ctx (growContext c tree siblings) := by
  let Branch := (v : strictAncestors x o s) × (ch : containingArcs x s v.val gs mode) ×
    (Context x o gs mode k v.val × ((a : ch.val.erase s) → localFamily x o gs mode a.val))
  let branch : Branch := ⟨v,c,ctx,siblings⟩
  let hcast : Context x o gs mode (k+1) s = Branch := ite_eq_right hroot
  let fromBranch (p : Branch) :=
    fillContext x o gs mode k p.1.val p.2.2.1 (growContext p.2.1 tree p.2.2.2)
  have eq : cast hcast (cast hcast.symm branch) = branch := by simp
  change fillContext x o gs mode (k+1) s (cast hcast.symm branch) tree = fromBranch branch
  have unfold_fill : fillContext x o gs mode (k+1) s (cast hcast.symm branch) tree =
      fromBranch (cast hcast (cast hcast.symm branch)) := by
    simp only [fillContext, dite_eq_right hroot]
    rfl
  exact unfold_fill.trans (congrArg fromBranch eq)

private theorem fill_atClade (x : Side) (o : ℕ) (gs : List Source) (mode : Bool)
    (k : ℕ) (s : Side) (ctx : Context x o gs mode k s) (tree : localFamily x o gs mode s) :
    atClade (fillContext x o gs mode k s ctx tree).val s = tree.val := by
  induction k generalizing s with
  | zero =>
    by_cases he : s = x.erase o
    · subst s
      simpa [fillContext] using atClade_self tree
    · have empty : Empty := (if_neg he : Context x o gs mode 0 s = Empty) ▸ ctx
      exact Empty.elim empty
  | succ k ih =>
    by_cases he : s = x.erase o
    · subst s
      simpa [fillContext] using atClade_self tree
    · let c : (v : strictAncestors x o s) × (ch : containingArcs x s v.val gs mode) ×
          (Context x o gs mode k v.val × ((a : ch.val.erase s) → localFamily x o gs mode a.val)) :=
          (ite_eq_right he : Context x o gs mode (k+1) s = _) ▸ ctx
      have hsub := (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp c.1.property).2).1
      have hres : fillContext x o gs mode (k+1) s ctx tree =
          fillContext x o gs mode k c.1.val c.2.2.1 (growContext c.2.1 tree c.2.2.2) := by
        simp only [fillContext, dite_eq_right he, c]
        rfl
      rw [hres, ← atClade_idem hsub, ih]
      exact grow_atClade c.2.1 tree c.2.2.2

private theorem immediate_ancestor {x s : Side} {o : ℕ} {h : Hierarchy}
    (ht : topology x o h) (hs : s ∈ h) (hne : s ≠ x.erase o) :
    ∃ v ∈ h, v ∈ strictAncestors x o s ∧ s ∈ parts v h := by
  let supers := h.filter (s ⊂ ·)
  have hstart : supers.Nonempty := ⟨x.erase o, Finset.mem_filter.mpr
    ⟨ht.2.1, Finset.ssubset_iff_subset_ne.mpr ⟨(ht.2.2.1 s hs).2, hne⟩⟩⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image supers Finset.card hstart
  obtain ⟨hvh, hvstrict⟩ := Finset.mem_filter.mp hv
  refine ⟨v, hvh, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (ht.2.2.1 v hvh).2, hvstrict⟩,
    Finset.mem_filter.mpr ⟨hs, hvstrict, ?_⟩⟩
  rintro ⟨w, hwh, hsw, hwv⟩
  exact (not_lt_of_ge (hmin w (Finset.mem_filter.mpr ⟨hwh, hsw⟩))) (Finset.card_lt_card hwv)

private theorem root_family_topology {x : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    (ho : o ∈ x) (tree : localFamily x o gs mode (x.erase o)) : topology x o tree.val := by
  simpa only [Finset.insert_erase ho] using
    ((localFamily_mem (Finset.notMem_erase o x)).mp tree.property).1

private theorem fillContext_surjective {x : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    (ho : o ∈ x) (k : ℕ) (s : Side) (tree : localFamily x o gs mode (x.erase o))
    (hs : s ∈ tree.val) (budget : (x.erase o).card ≤ s.card + k) :
    ∃ ctx : Context x o gs mode k s,
      fillContext x o gs mode k s ctx
        ⟨atClade tree.val s, localFamily_atClade (Finset.notMem_erase o x) tree.property hs⟩ = tree := by
  by_cases hroot : s = x.erase o
  · subst s
    cases k with
    | zero =>
      refine ⟨cast (ite_eq_left rfl : Context x o gs mode 0 (x.erase o) = Unit).symm (), ?_⟩
      simpa only [fillContext, dif_pos rfl] using Subtype.ext (atClade_self tree)
    | succ k =>
      refine ⟨cast (ite_eq_left rfl : Context x o gs mode (k+1) (x.erase o) = Unit).symm (), ?_⟩
      simpa only [fillContext, dif_pos rfl] using Subtype.ext (atClade_self tree)
  · cases k with
    | zero =>
      have hl := root_family_topology ho tree
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨(hl.2.2.1 s hs).2, hroot⟩)
      omega
    | succ k =>
      have htop := root_family_topology ho tree
      obtain ⟨v, hv, hvAnc, hsChild⟩ := immediate_ancestor htop hs hroot
      have hvbig : 1 < v.card := by
        have hlt := Finset.card_lt_card (Finset.mem_filter.mp hsChild).2.1
        have hpos := (htop.2.2.1 s hs).1.card_pos
        omega
      have budget' : (x.erase o).card ≤ v.card + k := by
        have hlt := Finset.card_lt_card (Finset.mem_filter.mp hsChild).2.1
        omega
      obtain ⟨ctx, hctx⟩ := fillContext_surjective ho k v tree hv budget'
      let parent : strictAncestors x o s := ⟨v, hvAnc⟩
      let treeAt : localFamily x o gs mode v :=
        ⟨atClade tree.val v, localFamily_atClade (Finset.notMem_erase o x) tree.property hv⟩
      let childTree : localFamily x o gs mode s :=
        ⟨atClade tree.val s, localFamily_atClade (Finset.notMem_erase o x) tree.property hs⟩
      let c := parts v tree.val
      have hac : c ∈ arcs x gs mode v := by
        have hp := htop.2.2.2.2.2 v hv hvbig
        obtain ⟨_, hb, hloc⟩ := (localFamily_mem (Finset.notMem_erase o x)).mp tree.property
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (fun a ha =>
          Finset.mem_powerset.mpr (Finset.ssubset_iff_subset_ne.mp (partition_member hp ha).2).1),
          hp, fun hm => hb hm v hv hvbig, hloc v hv hvbig⟩
      let branch : containingArcs x s parent.val gs mode :=
        ⟨c, Finset.mem_filter.mpr ⟨hac, hsChild⟩⟩
      let siblings (a : c.erase s) : localFamily x o gs mode a.val :=
        ⟨atClade tree.val a.val, localFamily_atClade (Finset.notMem_erase o x) tree.property
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase a.property)).1⟩
      have step : growContext branch childTree siblings = treeAt := by
        apply Subtype.ext
        have hfunc (a : c) : (replaceChild childTree siblings a).val = atClade tree.val a.val := by
          unfold replaceChild
          split
          · rename_i he
            obtain ⟨a, ha⟩ := a
            change a = s at he
            subst a
            rfl
          · rfl
        have hvTop := topology_atClade htop hv
        have hParts : parts v (atClade tree.val v) = c := parts_atClade subset_rfl
        change glue v c (fun a => (replaceChild childTree siblings a).val) = treeAt.val
        simp_rw [hfunc]
        have eqfun : (fun a : c => atClade tree.val a.val) =
            (fun a : c => atClade (atClade tree.val v) a.val) := by
          funext a
          exact (atClade_idem (Finset.ssubset_iff_subset_ne.mp (Finset.mem_filter.mp a.property).2.1).1).symm
        rw [eqfun]
        exact hParts ▸ local_glue_root (ancestor_no_anchor parent) hvTop
      let ctx' : Context x o gs mode (k+1) s :=
        cast (ite_eq_right hroot : Context x o gs mode (k+1) s = _).symm
          ⟨parent, branch, ctx, siblings⟩
      refine ⟨ctx', ?_⟩
      change fillContext x o gs mode (k+1) s ctx' childTree = tree
      dsimp [ctx']
      rw [context_first_step k hroot, step]
      exact hctx
termination_by k

private theorem grow_extract {x s : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    {v : strictAncestors x o s} (c : containingArcs x s v.val gs mode)
    (tree : localFamily x o gs mode s)
    (siblings : (a : c.val.erase s) → localFamily x o gs mode a.val) :
    parts v.val (growContext c tree siblings).val = c.val ∧
      ∀ a : c.val, atClade (growContext c tree siblings).val a.val =
        (replaceChild tree siblings a).val := by
  have hpart := (Finset.mem_filter.mp (Finset.mem_filter.mp c.property).1).2.1
  have htop (a : c.val) :=
    ((localFamily_mem (fun hm => ancestor_no_anchor v
      ((Finset.ssubset_iff_subset_ne.mp (partition_member hpart a.property).2).1 hm))).mp
        (replaceChild tree siblings a).property).1
  exact ⟨parts_glue (ancestor_no_anchor v) hpart htop,
    fun a => atClade_glue (ancestor_no_anchor v) hpart htop a⟩

private theorem unique_ancestor_step {x s v w : Side} {o : ℕ} {h : Hierarchy}
    (ht : topology x o h) (hv : v ∈ h) (hw : w ∈ h)
    (hsv : s ∈ parts v h) (hsw : s ∈ parts w h) : v = w := by
  obtain ⟨hs, hsubv, hmaxv⟩ := Finset.mem_filter.mp hsv
  obtain ⟨_, hsubw, hmaxw⟩ := Finset.mem_filter.mp hsw
  obtain ⟨t, ht'⟩ := (ht.2.2.1 s hs).1
  rcases ht.2.2.2.2.1 v hv w hw with hdis | hsub | hsub
  · exact False.elim (Finset.disjoint_left.mp hdis
      ((Finset.ssubset_iff_subset_ne.mp hsubv).1 ht') ((Finset.ssubset_iff_subset_ne.mp hsubw).1 ht'))
  · by_contra he
    exact hmaxw ⟨v, hv, hsubv, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, he⟩⟩
  · by_contra he
    exact hmaxv ⟨w, hw, hsubw, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => he h.symm⟩⟩

private theorem fillContext_injective {x : Side} {o : ℕ} {gs : List Source} {mode : Bool}
    (ho : o ∈ x) (k : ℕ) (s : Side) :
    Function.Injective (fun p : Context x o gs mode k s × localFamily x o gs mode s =>
      fillContext x o gs mode k s p.1 p.2) := by
  induction k generalizing s with
  | zero =>
    rintro ⟨c, a⟩ ⟨d, b⟩ eq
    by_cases hroot : s = x.erase o
    · subst s
      have hcd : c = d := by
        letI : Subsingleton (Context x o gs mode 0 (x.erase o)) := by
          rw [Context, ite_eq_left rfl]
          infer_instance
        exact Subsingleton.elim _ _
      have hab : a = b := by simpa [fillContext] using eq
      exact Prod.ext hcd hab
    · exact Empty.elim ((if_neg hroot : Context x o gs mode 0 s = Empty) ▸ c)
  | succ k ih =>
    rintro ⟨p, a⟩ ⟨q, b⟩ eq
    by_cases hroot : s = x.erase o
    · subst s
      have hpq : p = q := by
        letI : Subsingleton (Context x o gs mode (k+1) (x.erase o)) := by
          rw [Context, ite_eq_left rfl]
          infer_instance
        exact Subsingleton.elim _ _
      have hab : a = b := by simpa [fillContext] using eq
      exact Prod.ext hpq hab
    · have hab : a = b := Subtype.ext ((fill_atClade x o gs mode (k+1) s p a).symm.trans
        ((congrArg (fun t : localFamily x o gs mode (x.erase o) => atClade t.val s) eq).trans
          (fill_atClade x o gs mode (k+1) s q b)))
      subst b
      let order := (v : strictAncestors x o s) × (c : containingArcs x s v.val gs mode) ×
        (Context x o gs mode k v.val × ((a : c.val.erase s) → localFamily x o gs mode a.val))
      let e : Context x o gs mode (k+1) s ≃ order :=
        Equiv.cast (if_neg hroot : Context x o gs mode (k+1) s = order)
      generalize ep : e p = left
      generalize eqp : e q = right
      obtain ⟨v, c, ctx, sis⟩ := left
      obtain ⟨w, d, ctx', sis'⟩ := right
      have he₁ : p = e.symm ⟨v,c,ctx,sis⟩ := by simpa only [Equiv.symm_apply_apply] using congrArg e.symm ep
      have he₂ : q = e.symm ⟨w,d,ctx',sis'⟩ := by simpa only [Equiv.symm_apply_apply] using congrArg e.symm eqp
      rw [he₁, he₂] at eq ⊢
      change fillContext x o gs mode (k+1) s
          (cast (ite_eq_right hroot : Context x o gs mode (k+1) s = order).symm ⟨v,c,ctx,sis⟩) a =
        fillContext x o gs mode (k+1) s
          (cast (ite_eq_right hroot : Context x o gs mode (k+1) s = order).symm ⟨w,d,ctx',sis'⟩) a at eq
      rw [context_first_step k hroot, context_first_step k hroot] at eq
      let h := fillContext x o gs mode k v.val ctx (growContext c a sis)
      have left_clip : atClade h.val v.val = (growContext c a sis).val :=
        fill_atClade x o gs mode k v.val ctx (growContext c a sis)
      have right_clip : atClade h.val w.val = (growContext d a sis').val := by
        change atClade (fillContext x o gs mode k v.val ctx (growContext c a sis)).val w.val = _
        rw [eq]
        exact fill_atClade x o gs mode k w.val ctx' (growContext d a sis')
      have hv : v.val ∈ h.val := by
        have root := (localFamily_mem (ancestor_no_anchor v)).mp (growContext c a sis).property |>.1.2.1
        rw [erase_fresh_insert (ancestor_no_anchor v)] at root
        rw [← left_clip] at root
        exact (Finset.mem_filter.mp root).1
      have hw : w.val ∈ h.val := by
        have root := (localFamily_mem (ancestor_no_anchor w)).mp (growContext d a sis').property |>.1.2.1
        rw [erase_fresh_insert (ancestor_no_anchor w)] at root
        rw [← right_clip] at root
        exact (Finset.mem_filter.mp root).1
      have ancestor_left : s ∈ parts v.val h.val := by
        rw [← parts_atClade (s := v.val) (t := v.val) subset_rfl, left_clip, (grow_extract c a sis).1]
        exact (Finset.mem_filter.mp c.property).2
      have ancestor_right : s ∈ parts w.val h.val := by
        rw [← parts_atClade (s := w.val) (t := w.val) subset_rfl, right_clip, (grow_extract d a sis').1]
        exact (Finset.mem_filter.mp d.property).2
      have hvw : v = w := Subtype.ext
        (unique_ancestor_step (root_family_topology ho h) hv hw ancestor_left ancestor_right)
      subst w
      have htrees : (growContext c a sis).val = (growContext d a sis').val := left_clip.symm.trans right_clip
      have hcd : c = d := Subtype.ext ((grow_extract c a sis).1.symm.trans
        ((congrArg (parts v.val) htrees).trans (grow_extract d a sis').1))
      subst d
      have hchild : sis = sis' := by
        funext b
        apply Subtype.ext
        let j : c.val := ⟨b.val, Finset.mem_of_mem_erase b.property⟩
        have hb : j.val ≠ s := (Finset.mem_erase.mp b.property).1
        have l := (grow_extract c a sis).2 j
        have r := (grow_extract c a sis').2 j
        have hm := l.symm.trans ((congrArg (fun t => atClade t b.val) htrees).trans r)
        simpa only [replaceChild, dif_neg hb, j] using hm
      subst sis'
      have eqctx : (ctx, growContext c a sis) = (ctx', growContext c a sis) := ih v.val eq
      have hcc : ctx = ctx' := congrArg Prod.fst eqctx
      subst ctx'
      rfl

theorem split_count (x s : Side) (o : ℕ) (gs : List Source) (mode : Bool)
    (hx : 3 ≤ x.card) (ho : o ∈ x) (hv : validInput x gs)
    (hs : s.Nonempty) (hsub : s ⊆ x.erase o) :
    support (parents x o gs mode) s =
      ways x gs mode s * outside x o gs mode x.card s := by
  classical
  have hoS : o ∉ s := fun hm => Finset.notMem_erase _ _ (hsub hm)
  have hc : s.card ≤ x.card := Finset.card_le_card (hsub.trans (Finset.erase_subset _ _))
  letI : Fintype (Context x o gs mode x.card s) := contextFintype x o gs mode x.card s
  let Pieces := Context x o gs mode x.card s × localFamily x o gs mode s
  let Completed := (localFamily x o gs mode (x.erase o)).filter (s ∈ ·)
  let build (p : Pieces) : Completed := by
    let h := fillContext x o gs mode x.card s p.1 p.2
    have hs' : s ∈ p.2.val := by
      simpa only [erase_fresh_insert hoS] using ((localFamily_mem hoS).mp p.2.property).1.2.1
    have hclip := fill_atClade x o gs mode x.card s p.1 p.2
    have hsm : s ∈ atClade h.val s := hclip.symm ▸ hs'
    exact ⟨h.val, Finset.mem_filter.mpr ⟨h.property, (Finset.mem_filter.mp hsm).1⟩⟩
  have hij : Function.Injective build := by
    intro a b he
    have he' : fillContext x o gs mode x.card s a.1 a.2 =
        fillContext x o gs mode x.card s b.1 b.2 :=
      Subtype.ext (congrArg (fun h : Completed => h.val) he)
    exact fillContext_injective ho x.card s he'
  have hsurj : Function.Surjective build := by
    intro h
    obtain ⟨hlocal, hs'⟩ := Finset.mem_filter.mp h.property
    let tree : localFamily x o gs mode (x.erase o) := ⟨h.val, hlocal⟩
    have bound := Finset.card_le_card (Finset.erase_subset o x)
    obtain ⟨ctx, hc⟩ := fillContext_surjective ho x.card s tree hs' (by omega)
    refine ⟨⟨ctx, ⟨atClade h.val s,
      localFamily_atClade (Finset.notMem_erase o x) hlocal hs'⟩⟩, ?_⟩
    exact Subtype.ext (congrArg (fun h : localFamily x o gs mode (x.erase o) => h.val) hc)
  rw [parents_localFamily x o gs mode hx ho hv]
  change Completed.card = _
  calc
    Completed.card = Fintype.card Completed := (Fintype.card_coe _).symm
    _ = Fintype.card Pieces := Fintype.card_congr (Equiv.ofBijective build ⟨hij, hsurj⟩).symm
    _ = ways x gs mode s * outside x o gs mode x.card s := by
      unfold Pieces
      rw [Fintype.card_prod, Fintype.card_coe, context_card,
        ← inside_localFamily x.card hoS hs (hc.trans (Nat.le_succ _))]
      exact Nat.mul_comm _ _

theorem threshold_counts (x s : Side) (o : ℕ) (gs : List Source) (mode : Bool)
    (hx : 3 ≤ x.card) (ho : o ∈ x) (hv : validInput x gs)
    (hs : s.Nonempty) (hsub : s ⊆ x.erase o) :
    let p := parents x o gs mode
    let n := ways x gs mode (x.erase o)
    let v := ways x gs mode s * outside x o gs mode x.card s
    (0 < p.card ∧ support p s = p.card ↔ 0 < n ∧ v = n) ∧
    (2 * support p s > p.card ↔ 2 * v > n) := by
  dsimp
  rw [parent_count x o gs mode hx ho hv, split_count x s o gs mode hx ho hv hs hsub]
  simp

end ParentCounts
