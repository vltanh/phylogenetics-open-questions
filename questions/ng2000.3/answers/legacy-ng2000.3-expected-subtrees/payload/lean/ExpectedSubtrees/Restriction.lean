import ExpectedSubtrees.Trees

namespace ExpectedSubtrees.BTree

variable {α : Type}

/-- Joining pruned children suppresses a vertex with only one surviving child. -/
def pruneJoin : Option (BTree α) → Option (BTree α) → Option (BTree α)
  | none, r => r
  | l, none => l
  | some l, some r => some (.fork l r)

/-- Literal leaf deletion followed by suppression of every unary vertex. -/
def prune (keep : α → Bool) : BTree α → Option (BTree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .fork l r => pruneJoin (prune keep l) (prune keep r)

def OptionMem (a : α) : Option (BTree α) → Prop
  | none => False
  | some t => t.Mem a

def OptionClade (a b c : α) : Option (BTree α) → Prop
  | none => False
  | some t => t.Clade a b c

def OptionTrip (a b c : α) : Option (BTree α) → Prop
  | none => False
  | some t => t.Trip a b c

@[simp] theorem optionMem_join (l r : Option (BTree α)) (a : α) :
    OptionMem a (pruneJoin l r) ↔ OptionMem a l ∨ OptionMem a r := by
  cases l <;> cases r <;> simp [pruneJoin, OptionMem, Mem]

/-- Pruning retains exactly the selected leaves, including their labels. -/
theorem mem_prune (T : BTree α) (keep : α → Bool) (a : α) :
    OptionMem a (prune keep T) ↔ T.Mem a ∧ keep a = true := by
  induction T with
  | leaf b =>
    cases hk : keep b <;> simp [prune, hk, OptionMem, Mem]
    · intro hab; subst a; simp [hk]
    · intro hab; subst a; exact hk
  | fork l r il ir =>
    simp only [prune, optionMem_join, il, ir, Mem]
    constructor
    · rintro (⟨h,k⟩ | ⟨h,k⟩)
      · exact ⟨Or.inl h,k⟩
      · exact ⟨Or.inr h,k⟩
    · rintro ⟨h,k⟩
      exact h.elim (fun h => Or.inl ⟨h,k⟩) (fun h => Or.inr ⟨h,k⟩)

theorem optionClade_join (l r : Option (BTree α)) (a b c : α) :
    OptionClade a b c (pruneJoin l r) ↔
      ((OptionMem a l ∨ OptionMem a r) ∧ (OptionMem b l ∨ OptionMem b r) ∧
        ¬ (OptionMem c l ∨ OptionMem c r)) ∨
      OptionClade a b c l ∨ OptionClade a b c r := by
  cases l with
  | none =>
    cases r with
    | none => simp [pruneJoin,OptionClade,OptionMem]
    | some t =>
      simp only [pruneJoin,OptionClade,OptionMem,false_or]
      constructor
      · exact Or.inr
      · rintro (⟨ha,hb,hc⟩ | h)
        · exact root_clade t ha hb hc
        · exact h
  | some t =>
    cases r with
    | none =>
      simp only [pruneJoin,OptionClade,OptionMem,or_false]
      constructor
      · exact Or.inr
      · rintro (⟨ha,hb,hc⟩ | h)
        · exact root_clade t ha hb hc
        · exact h
    | some u => rfl

/-- Clade separation on retained labels is unchanged by literal restriction. -/
theorem clade_prune (T : BTree α) (keep : α → Bool) (a b c : α)
    (ha : keep a = true) (hb : keep b = true) (hc : keep c = true) :
    OptionClade a b c (prune keep T) ↔ T.Clade a b c := by
  induction T with
  | leaf v =>
    cases hk : keep v <;> simp [prune,hk,OptionClade,Clade]
    intro hav
    subst a
    simp [hk] at ha
  | fork l r il ir =>
    simp only [prune,optionClade_join,mem_prune,ha,hb,hc,and_true,il,ir,Clade]

theorem optionTrip_characterization (T : Option (BTree α)) (a b c : α) :
    OptionTrip a b c T ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      OptionMem a T ∧ OptionMem b T ∧ OptionMem c T ∧ OptionClade a b c T := by
  cases T <;> simp [OptionTrip,OptionMem,OptionClade,Trip]

/-- Literal deletion/suppression preserves every rooted triple of retained taxa. -/
theorem trip_prune (T : BTree α) (keep : α → Bool) (a b c : α)
    (ha : keep a = true) (hb : keep b = true) (hc : keep c = true) :
    OptionTrip a b c (prune keep T) ↔ T.Trip a b c := by
  rw [optionTrip_characterization,mem_prune,mem_prune,mem_prune,
    clade_prune T keep a b c ha hb hc]
  simp only [ha,hb,hc,and_true,Trip]

theorem prune_unique (T : BTree α) (keep : α → Bool) (hu : T.Unique)
    {U : BTree α} (h : prune keep T = some U) : U.Unique := by
  induction T generalizing U with
  | leaf a =>
    cases hk : keep a <;> simp [prune,hk] at h
    subst U
    trivial
  | fork l r il ir =>
    cases hl : prune keep l with
    | none =>
      have hr : prune keep r = some U := by simpa [prune,hl,pruneJoin] using h
      exact ir hu.2.1 hr
    | some L =>
      cases hr : prune keep r with
      | none =>
        have he : L = U := by simpa [prune,hl,hr,pruneJoin] using h
        subst U
        exact il hu.1 hl
      | some R =>
        have he : BTree.fork L R = U := by simpa [prune,hl,hr,pruneJoin] using h
        subst U
        refine ⟨il hu.1 hl,ir hu.2.1 hr,?_⟩
        intro a ha hb
        have hla := (mem_prune l keep a).mp (by simpa [hl,OptionMem] using ha)
        have hra := (mem_prune r keep a).mp (by simpa [hr,OptionMem] using hb)
        exact hu.2.2 a hla.1 hra.1

theorem displays_prune_iff (T U S : BTree α) (keep : α → Bool)
    (hp : prune keep T = some U) (hs : S.Unique)
    (hk : ∀ a, S.Mem a → keep a = true) :
    U.Displays S ↔ T.Displays S := by
  rw [displays_iff_triples U S hs,displays_iff_triples T S hs]
  constructor
  · rintro ⟨hm,ht⟩
    refine ⟨?_,?_⟩
    · intro a ha
      exact ((mem_prune T keep a).mp (by simpa [hp,OptionMem] using hm a ha)).1
    · intro a b c habc
      have ha := hk a habc.2.2.2.1
      have hb := hk b habc.2.2.2.2.1
      have hc := hk c habc.2.2.2.2.2.1
      apply (trip_prune T keep a b c ha hb hc).mp
      simpa [hp,OptionTrip] using ht a b c habc
  · rintro ⟨hm,ht⟩
    refine ⟨?_,?_⟩
    · intro a ha
      have h := (mem_prune T keep a).mpr ⟨hm a ha,hk a ha⟩
      simpa [hp,OptionMem] using h
    · intro a b c habc
      have ha := hk a habc.2.2.2.1
      have hb := hk b habc.2.2.2.2.1
      have hc := hk c habc.2.2.2.2.2.1
      have h := (trip_prune T keep a b c ha hb hc).mpr (ht a b c habc)
      simpa [hp,OptionTrip] using h

/-- Rooted-tree equality up to independent interchanges of the two children. -/
inductive Same : BTree α → BTree α → Prop where
  | leaf (a : α) : Same (.leaf a) (.leaf a)
  | fork {l r l' r'} : Same l l' → Same r r' → Same (.fork l r) (.fork l' r')
  | swap {l r l' r'} : Same l r' → Same r l' → Same (.fork l r) (.fork l' r')

theorem Same.refl (T : BTree α) : Same T T := by
  induction T with
  | leaf a => exact .leaf a
  | fork l r il ir => exact .fork il ir

theorem Same.mem {T S : BTree α} (h : Same T S) (a : α) : T.Mem a ↔ S.Mem a := by
  induction h with
  | leaf a => rfl
  | fork _ _ il ir => simp only [Mem,il,ir]
  | swap _ _ il ir => simp only [Mem,il,ir,or_comm]

theorem Same.clade {T S : BTree α} (h : Same T S) (a b c : α) :
    T.Clade a b c ↔ S.Clade a b c := by
  induction h with
  | leaf a => rfl
  | fork hl hr il ir =>
    simp only [Clade,hl.mem,hr.mem,il,ir]
  | swap hl hr il ir =>
    simp only [Clade,hl.mem,hr.mem,il,ir,or_comm]

theorem Same.trip {T S : BTree α} (h : Same T S) (a b c : α) :
    T.Trip a b c ↔ S.Trip a b c := by
  simp only [Trip,h.mem,h.clade]

theorem Same.displays {T S : BTree α} (h : Same T S) (hs : S.Unique) : T.Displays S := by
  apply (displays_iff_triples T S hs).mpr
  exact ⟨fun a ha => (h.mem a).mpr ha,fun a b c ht => (h.trip a b c).mpr ht⟩

theorem exists_mem (T : BTree α) : ∃ a, T.Mem a := by
  induction T with
  | leaf a => exact ⟨a,rfl⟩
  | fork l r il _ => obtain ⟨a,ha⟩ := il; exact ⟨a,Or.inl ha⟩

private theorem eq_leaf_of_singleton (T : BTree α) (hu : T.Unique) (a : α)
    (hm : ∀ x, T.Mem x → x = a) : T = .leaf a := by
  cases T with
  | leaf b => exact congrArg BTree.leaf (hm b rfl)
  | fork l r =>
    obtain ⟨x,hx⟩ := exists_mem l
    obtain ⟨y,hy⟩ := exists_mem r
    have he : x = y := (hm x (Or.inl hx)).trans (hm y (Or.inr hy)).symm
    exact False.elim (hu.2.2 x hx (he ▸ hy))

/-- A displayed cherry pair cannot straddle the root split. -/
theorem not_trip_split (l r : BTree α) (hu : (fork l r).Unique)
    (a b c : α) (ha : l.Mem a) (hb : r.Mem b) : ¬ (fork l r).Trip a b c := by
  intro ht
  rcases ht.2.2.2.2.2.2 with hroot | hl | hr
  · exact hroot.2.2 ht.2.2.2.2.2.1
  · exact hu.2.2 b (clade_mem_right l hl) hb
  · exact hu.2.2 a ha (clade_mem_left r hr)

theorem trip_inside_left (l r : BTree α) (hu : (fork l r).Unique)
    (a b c : α) (ha : l.Mem a) (_hb : l.Mem b) (hc : l.Mem c) :
    (fork l r).Trip a b c ↔ l.Trip a b c := by
  constructor
  · intro ht
    rcases (trip_fork_iff l r hu a b c).mp ht with ht | ht | ht | ht
    · exact ht
    · exact False.elim (hu.2.2 a ha ht.2.2.2.1)
    · exact False.elim (hu.2.2 c hc ht.2.2.2)
    · exact False.elim (hu.2.2 a ha ht.2.1)
  · exact trip_fork_left l r

theorem displays_inside_left (l r S : BTree α) (hu : (fork l r).Unique)
    (hs : S.Unique) (hm : ∀ a, S.Mem a → l.Mem a) :
    (fork l r).Displays S ↔ l.Displays S := by
  rw [displays_iff_triples _ S hs,displays_iff_triples _ S hs]
  constructor
  · intro ht
    refine ⟨hm,?_⟩
    intro a b c h
    exact (trip_inside_left l r hu a b c (hm a h.2.2.2.1)
      (hm b h.2.2.2.2.1) (hm c h.2.2.2.2.2.1)).mp (ht.2 a b c h)
  · rintro ⟨_,ht⟩
    exact ⟨fun a ha => Or.inl (hm a ha),fun a b c h => trip_fork_left l r (ht a b c h)⟩

private theorem unique_swap (l r : BTree α) (hu : (fork l r).Unique) :
    (fork r l).Unique := by
  exact ⟨hu.2.1,hu.1,fun a ha hb => hu.2.2 a hb ha⟩

private theorem displays_swap (l r S : BTree α) (hs : S.Unique) :
    (fork l r).Displays S ↔ (fork r l).Displays S := by
  have he : Same (fork l r) (fork r l) := .swap (.refl _) (.refl _)
  simp only [displays_iff_triples _ S hs,he.mem,he.trip]

theorem displays_inside_right (l r S : BTree α) (hu : (fork l r).Unique)
    (hs : S.Unique) (hm : ∀ a, S.Mem a → r.Mem a) :
    (fork l r).Displays S ↔ r.Displays S := by
  rw [displays_swap l r S hs]
  exact displays_inside_left r l S (unique_swap l r hu) hs hm

private theorem split_alignment_left (L R l r : BTree α)
    (hu : (fork L R).Unique) (hd : (fork L R).Displays (fork l r))
    (hm : ∀ a, (fork L R).Mem a ↔ (fork l r).Mem a)
    (x : α) (hx : l.Mem x) (hxL : L.Mem x) :
    (∀ a, l.Mem a ↔ L.Mem a) ∧ (∀ a, r.Mem a ↔ R.Mem a) := by
  have hne (a b : α) (ha : L.Mem a) (hb : R.Mem b) : a ≠ b := by
    intro h
    subst b
    exact hu.2.2 a ha hb
  have hr (y : α) (hy : r.Mem y) : R.Mem y := by
    rcases (hm y).mpr (Or.inr hy) with hyL | hyR
    · obtain ⟨z,hzR⟩ := exists_mem R
      rcases (hm z).mp (Or.inr hzR) with hzl | hzr
      · exact False.elim (not_trip_split L R hu x z y hxL hzR
          (hd.2.2.1 x z y hx hzl hy (hne x z hxL hzR)))
      · exact False.elim (not_trip_split L R hu y z x hyL hzR
          (hd.2.2.2 y z x hy hzr hx (hne y z hyL hzR)))
    · exact hyR
  have hl (z : α) (hz : l.Mem z) : L.Mem z := by
    rcases (hm z).mpr (Or.inl hz) with hzL | hzR
    · exact hzL
    · obtain ⟨y,hy⟩ := exists_mem r
      exact False.elim (not_trip_split L R hu x z y hxL hzR
        (hd.2.2.1 x z y hx hz hy (hne x z hxL hzR)))
  constructor
  · intro a
    constructor
    · exact hl a
    · intro ha
      rcases (hm a).mp (Or.inl ha) with hal | har
      · exact hal
      · exact False.elim (hu.2.2 a ha (hr a har))
  · intro a
    constructor
    · exact hr a
    · intro ha
      rcases (hm a).mp (Or.inr ha) with hal | har
      · exact False.elim (hu.2.2 a (hl a hal) ha)
      · exact har

/-- With equal leaf sets, display aligns the two root splits up to exchange. -/
theorem root_split_alignment (L R l r : BTree α)
    (hu : (fork L R).Unique) (hs : (fork l r).Unique)
    (hd : (fork L R).Displays (fork l r))
    (hm : ∀ a, (fork L R).Mem a ↔ (fork l r).Mem a) :
    ((∀ a, l.Mem a ↔ L.Mem a) ∧ (∀ a, r.Mem a ↔ R.Mem a)) ∨
    ((∀ a, l.Mem a ↔ R.Mem a) ∧ (∀ a, r.Mem a ↔ L.Mem a)) := by
  obtain ⟨x,hx⟩ := exists_mem l
  rcases (hm x).mpr (Or.inl hx) with hxL | hxR
  · exact Or.inl (split_alignment_left L R l r hu hd hm x hx hxL)
  · apply Or.inr
    apply split_alignment_left R L l r (unique_swap L R hu)
      ((displays_swap L R (fork l r) hs).mp hd) _ x hx hxR
    intro a
    simpa only [Mem,or_comm] using hm a

/-- A binary tree on the same leaf set is determined by its displayed triples. -/
theorem same_of_display (T S : BTree α) (hu : T.Unique) (hs : S.Unique)
    (hm : ∀ a, T.Mem a ↔ S.Mem a) (hd : T.Displays S) : Same T S := by
  induction T generalizing S with
  | leaf a =>
    have he : S = .leaf a := eq_leaf_of_singleton S hs a (fun x hx => (hm x).mpr hx)
    subst S
    exact .leaf a
  | fork L R il ir =>
    cases S with
    | leaf a =>
      have he : (fork L R) = .leaf a :=
        eq_leaf_of_singleton (fork L R) hu a (fun x hx => (hm x).mp hx)
      contradiction
    | fork l r =>
      rcases root_split_alignment L R l r hu hs hd hm with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · apply Same.fork
        · apply il l hu.1 hs.1 (fun a => (hl a).symm)
          exact (displays_inside_left L R l hu hs.1 (fun a ha => (hl a).mp ha)).mp hd.1
        · apply ir r hu.2.1 hs.2.1 (fun a => (hr a).symm)
          exact (displays_inside_right L R r hu hs.2.1 (fun a ha => (hr a).mp ha)).mp hd.2.1
      · apply Same.swap
        · apply il r hu.1 hs.2.1 (fun a => (hr a).symm)
          exact (displays_inside_left L R r hu hs.2.1 (fun a ha => (hr a).mp ha)).mp hd.2.1
        · apply ir l hu.2.1 hs.1 (fun a => (hl a).symm)
          exact (displays_inside_right L R l hu hs.1 (fun a ha => (hl a).mp ha)).mp hd.1

/-- Select exactly the labels occurring in the query tree. -/
def keeps [DecidableEq α] : BTree α → α → Bool
  | .leaf b, a => decide (a = b)
  | .fork l r, a => keeps l a || keeps r a

@[simp] theorem keeps_iff [DecidableEq α] (S : BTree α) (a : α) :
    keeps S a = true ↔ S.Mem a := by
  induction S with
  | leaf b => simp [keeps,Mem]
  | fork l r il ir => simp [keeps,Mem,il,ir]

/-- Literal restriction: delete non-query leaves, suppress unary vertices, and
compare the resulting rooted tree up to child swaps. -/
def Restricts [DecidableEq α] (T S : BTree α) : Prop :=
  ∃ U, prune (keeps S) T = some U ∧ Same U S

/-- The event used by the reduction is exactly actual rooted-tree restriction. -/
theorem displays_iff_restriction [DecidableEq α] (T S : BTree α)
    (hu : T.Unique) (hs : S.Unique) : T.Displays S ↔ T.Restricts S := by
  constructor
  · intro hd
    have hmem := (displays_iff_triples T S hs).mp hd
    obtain ⟨a,ha⟩ := exists_mem S
    have hretained := (mem_prune T (keeps S) a).mpr
      ⟨hmem.1 a ha,(keeps_iff S a).mpr ha⟩
    cases hp : prune (keeps S) T with
    | none => simp [hp,OptionMem] at hretained
    | some U =>
      refine ⟨U,hp,?_⟩
      have hU : U.Unique := prune_unique T (keeps S) hu hp
      have hleaf (b : α) : U.Mem b ↔ S.Mem b := by
        have hb := mem_prune T (keeps S) b
        simp only [hp,OptionMem,keeps_iff] at hb
        exact hb.trans ⟨And.right,fun h => ⟨hmem.1 b h,h⟩⟩
      apply same_of_display U S hU hs hleaf
      exact (displays_prune_iff T U S (keeps S) hp hs
        (fun b hb => (keeps_iff S b).mpr hb)).mpr hd
  · rintro ⟨U,hp,he⟩
    apply (displays_prune_iff T U S (keeps S) hp hs
      (fun b hb => (keeps_iff S b).mpr hb)).mp
    exact he.displays hs

end ExpectedSubtrees.BTree
