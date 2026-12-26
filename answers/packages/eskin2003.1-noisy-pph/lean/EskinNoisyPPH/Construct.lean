module

public import EskinNoisyPPH.Encoding
public import EskinNoisyPPH.TreeCompatibility

public section

namespace EskinNoisyPPH

noncomputable section

variable {n m : ℕ}

private abbrev Sample (n : ℕ) := Fin n × Bool

private def support (h : Phase n m) (r : Hap m) (j : Fin m) : Finset (Sample n) :=
  Finset.univ.filter fun sample => h sample.1 sample.2 j ≠ r j

private theorem mem_support (h : Phase n m) (r : Hap m) (j : Fin m) (s : Sample n) :
    s ∈ support h r j ↔ h s.1 s.2 j ≠ r j := by simp [support]

private theorem nested_at_sample (h : Phase n m) (r : Hap m)
    (ht : allPairTests (some r) h) {j k : Fin m} {s : Sample n}
    (hj : s ∈ support h r j) (hk : s ∈ support h r k) :
    support h r j ⊆ support h r k ∨ support h r k ⊆ support h r j := by
  have ordered (a b : Fin m) (hab : a < b)
      (ha : s ∈ support h r a) (hb : s ∈ support h r b) :
      support h r a ⊆ support h r b ∨ support h r b ⊆ support h r a := by
    obtain ⟨⟨first, second⟩, hallowed, habsent⟩ := ht a b hab
    have hn := hallowed r rfl
    rcases Bool.eq_or_eq_not first (r a) with hfirst | hfirst
    · rcases Bool.eq_or_eq_not second (r b) with hsecond | hsecond
      · exact (hn (Prod.ext hfirst hsecond)).elim
      · right
        intro t ht'
        apply (mem_support h r a t).mpr
        intro heq
        exact habsent ⟨t.1, t.2, Prod.ext (heq.trans hfirst.symm)
          ((Bool.eq_not_iff.mpr ((mem_support h r b t).mp ht')).trans hsecond.symm)⟩
    · rcases Bool.eq_or_eq_not second (r b) with hsecond | hsecond
      · left
        intro t ht'
        apply (mem_support h r b t).mpr
        intro heq
        exact habsent ⟨t.1, t.2, Prod.ext
          ((Bool.eq_not_iff.mpr ((mem_support h r a t).mp ht')).trans hfirst.symm)
          (heq.trans hsecond.symm)⟩
      · exact (habsent ⟨s.1, s.2, Prod.ext
          ((Bool.eq_not_iff.mpr ((mem_support h r a s).mp ha)).trans hfirst.symm)
          ((Bool.eq_not_iff.mpr ((mem_support h r b s).mp hb)).trans hsecond.symm)⟩).elim
  obtain he | he | he := lt_trichotomy j k
  · exact ordered j k he hj hk
  · subst k
    exact Or.inl (fun _ hm => hm)
  · exact (ordered k j he hk hj).symm

private def key (sets : Fin m → Finset (Sample n)) (j : Fin m) : ℕ :=
  (m + 1) * (Fintype.card (Sample n) - (sets j).card) + j.val

private theorem key_lt_of_larger (sets : Fin m → Finset (Sample n)) {i j : Fin m}
    (h : (sets j).card < (sets i).card) : key sets i < key sets j := by
  have hi := Finset.card_le_univ (sets i)
  have hj := Finset.card_le_univ (sets j)
  have hstep : (Fintype.card (Sample n) - (sets i).card) + 1 ≤
      Fintype.card (Sample n) - (sets j).card := by omega
  unfold key
  calc
    _ < (m + 1) * (Fintype.card (Sample n) - (sets i).card + 1) := by
      rw [Nat.mul_succ]
      omega
    _ ≤ _ := (Nat.mul_le_mul_left _ hstep).trans (Nat.le_add_right _ _)

private theorem key_injective (sets : Fin m → Finset (Sample n)) : Function.Injective (key sets) := by
  intro i j h
  obtain hc | hc | hc := lt_trichotomy (sets i).card (sets j).card
  · exact ((key_lt_of_larger sets hc).ne h.symm).elim
  · apply Fin.ext
    unfold key at h
    rw [hc] at h
    omega
  · exact ((key_lt_of_larger sets hc).ne h).elim

private theorem key_nested (h : Phase n m) (r : Hap m) (ht : allPairTests (some r) h)
    {i j : Fin m} {s : Sample n} (hi : s ∈ support h r i) (hj : s ∈ support h r j)
    (hk : key (support h r) i < key (support h r) j) : support h r j ⊆ support h r i := by
  rcases nested_at_sample h r ht hi hj with hsub | hsub
  · by_contra hn
    have hproper : support h r i ⊂ support h r j := Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => hn h.symm.subset⟩
    exact hk.not_ge (key_lt_of_larger (support h r) (Finset.card_lt_card hproper)).le
  · exact hsub

private def candidates (sets : Fin m → Finset (Sample n)) (j : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun i => sets j ⊆ sets i ∧ key sets i < key sets j

private theorem mem_candidates (sets : Fin m → Finset (Sample n)) (i j : Fin m) :
    i ∈ candidates sets j ↔ sets j ⊆ sets i ∧ key sets i < key sets j := by simp [candidates]

private def deepest (sets : Fin m → Finset (Sample n)) (sites : Finset (Fin m)) : Option (Fin m) :=
  if hn : sites.Nonempty then some (Classical.choose (Finset.exists_max_image sites (key sets) hn))
  else none

private theorem deepest_some {sets : Fin m → Finset (Sample n)} {sites : Finset (Fin m)}
    {j : Fin m} (hj : deepest sets sites = some j) :
    j ∈ sites ∧ ∀ i ∈ sites, key sets i ≤ key sets j := by
  unfold deepest at hj
  split at hj
  · rename_i hn
    rw [← Option.some.inj hj]
    exact Classical.choose_spec (Finset.exists_max_image sites (key sets) hn)
  · contradiction

private theorem deepest_none {sets : Fin m → Finset (Sample n)} {sites : Finset (Fin m)}
    (h : deepest sets sites = none) : ¬ sites.Nonempty := by
  intro hn
  simp [deepest, hn] at h

private def parentBy (sets : Fin m → Finset (Sample n)) : Fin (m + 1) → Fin (m + 1) :=
  Fin.cases 0 fun j => (deepest sets (candidates sets j)).elim 0 Fin.succ

private theorem parentBy_zero (sets : Fin m → Finset (Sample n)) : parentBy sets 0 = 0 := by
  simp [parentBy]

private theorem parentBy_none (sets : Fin m → Finset (Sample n)) {j : Fin m}
    (hp : deepest sets (candidates sets j) = none) : parentBy sets j.succ = 0 := by
  simp [parentBy, hp]

private theorem parentBy_some (sets : Fin m → Finset (Sample n)) {j k : Fin m}
    (hp : deepest sets (candidates sets j) = some k) : parentBy sets j.succ = k.succ := by
  simp [parentBy, hp]

private theorem parentBy_reaches (sets : Fin m → Finset (Sample n)) (u : Fin (m + 1)) :
    ∃ a : ℕ, ((parentBy sets)^[a]) u = 0 := by
  refine Fin.cases ⟨0, rfl⟩ ?_ u
  intro j
  suffices ∀ k : ℕ, ∀ j : Fin m, key sets j = k →
      ∃ a : ℕ, ((parentBy sets)^[a]) j.succ = 0 from this _ j rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro j hj
    cases hp : deepest sets (candidates sets j) with
    | none => exact ⟨1, by simpa using parentBy_none sets hp⟩
    | some i =>
      have hl := ((mem_candidates sets i j).mp (deepest_some hp).1).2
      obtain ⟨a, ha⟩ := ih (key sets i) (hj ▸ hl) i rfl
      exact ⟨a + 1, by rwa [Function.iterate_succ_apply, parentBy_some sets hp]⟩

private def treeBy (sets : Fin m → Finset (Sample n)) : EventTree m :=
  ⟨parentBy sets, parentBy_zero sets, parentBy_reaches sets⟩

private theorem iterate_root (sets : Fin m → Finset (Sample n)) (a : ℕ) :
    ((parentBy sets)^[a]) 0 = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply, parentBy_zero, ih]

private theorem below_subset (sets : Fin m → Finset (Sample n)) {i j : Fin m}
    (hb : below (treeBy sets) j.succ i) : sets j ⊆ sets i := by
  obtain ⟨a, ha⟩ := hb
  change ((parentBy sets)^[a]) j.succ = i.succ at ha
  induction a generalizing j with
  | zero =>
    have he := Fin.succ_inj.mp ha
    subst j
    exact fun _ hm => hm
  | succ a ih =>
    rw [Function.iterate_succ_apply] at ha
    cases hp : deepest sets (candidates sets j) with
    | none =>
      rw [parentBy_none sets hp, iterate_root] at ha
      exact (Fin.succ_ne_zero i ha.symm).elim
    | some k =>
      rw [parentBy_some sets hp] at ha
      exact (mem_candidates sets k j).mp (deepest_some hp).1 |>.1.trans (ih ha)

private theorem below_of_key (h : Phase n m) (r : Hap m) (ht : allPairTests (some r) h)
    {i j : Fin m} {s : Sample n} (hi : s ∈ support h r i) (hj : s ∈ support h r j)
    (hle : key (support h r) i ≤ key (support h r) j) :
    below (treeBy (support h r)) j.succ i := by
  let sets := support h r
  suffices ∀ k : ℕ, ∀ j : Fin m, key sets j = k → s ∈ sets j →
      key sets i ≤ key sets j → below (treeBy sets) j.succ i from this _ j rfl hj hle
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro j he hj hle
    rcases hle.lt_or_eq with hl | hsame
    · have hc : i ∈ candidates sets j := (mem_candidates sets i j).mpr
        ⟨key_nested h r ht hi hj hl, hl⟩
      cases hp : deepest sets (candidates sets j) with
      | none => exact (deepest_none hp ⟨i, hc⟩).elim
      | some u =>
        obtain ⟨hu, hmax⟩ := deepest_some hp
        obtain ⟨hsub, hlt⟩ := (mem_candidates sets u j).mp hu
        obtain ⟨a, ha⟩ := ih (key sets u) (he ▸ hlt) u rfl (hsub hj) (hmax i hc)
        exact ⟨a + 1, by
          change ((parentBy sets)^[a + 1]) j.succ = i.succ
          rw [Function.iterate_succ_apply, parentBy_some sets hp]
          exact ha⟩
    · have eq := key_injective sets hsame
      subst j
      exact ⟨0, rfl⟩

private def sampleSites (sets : Fin m → Finset (Sample n)) (s : Sample n) : Finset (Fin m) :=
  Finset.univ.filter fun j => s ∈ sets j

private def place (sets : Fin m → Finset (Sample n)) (s : Sample n) : Fin (m + 1) :=
  (deepest sets (sampleSites sets s)).elim 0 Fin.succ

private theorem below_place (h : Phase n m) (r : Hap m) (ht : allPairTests (some r) h)
    (s : Sample n) (i : Fin m) :
    below (treeBy (support h r)) (place (support h r) s) i ↔ s ∈ support h r i := by
  let sets := support h r
  cases hp : deepest sets (sampleSites sets s) with
  | none =>
    have he : place sets s = 0 := by simp [place, hp]
    change below (treeBy sets) (place sets s) i ↔ s ∈ sets i
    rw [he]
    constructor
    · rintro ⟨a, ha⟩
      change ((parentBy sets)^[a]) 0 = i.succ at ha
      rw [iterate_root] at ha
      exact (Fin.succ_ne_zero i ha.symm).elim
    · intro hi
      exact (deepest_none hp ⟨i, by simp [sampleSites, hi]⟩).elim
  | some j =>
    have he : place sets s = j.succ := by simp [place, hp]
    obtain ⟨hj, hmax⟩ := deepest_some hp
    have hs : s ∈ sets j := by simpa [sampleSites] using hj
    change below (treeBy sets) (place sets s) i ↔ s ∈ sets i
    rw [he]
    exact ⟨fun hb => below_subset sets hb hs,
      fun hi => below_of_key h r ht hi hs (hmax i (by simp [sampleSites, hi]))⟩

private theorem fixed_normal_form (h : Phase n m) (r : Hap m)
    (ht : allPairTests (some r) h) :
    ∃ (t : EventTree m) (placement : Fin n → Bool → Fin (m + 1)),
      ∀ i copy, h i copy = eventLabel t r (placement i copy) := by
  classical
  refine ⟨treeBy (support h r), fun i copy => place (support h r) ⟨i, copy⟩, ?_⟩
  intro i copy
  funext j
  have he := (below_place h r ht (i, copy) j).trans (mem_support h r j (i, copy))
  rw [eventLabel]
  split
  · rename_i hb
    exact Bool.eq_not_iff.mpr (he.mp hb)
  · rename_i hb
    exact not_not.mp fun hn => hb (he.mpr hn)

/-- A phase passes all pair tests exactly when a single-event tree realizes its copies. -/
theorem event_tree_iff_pair_tests (fixed : Option (Hap m)) (h : Phase n m) :
    allPairTests fixed h ↔
      ∃ (t : EventTree m) (r : Hap m) (placement : Fin n → Bool → Fin (m + 1)),
        allowsRoot fixed r ∧ ∀ i copy, h i copy = eventLabel t r (placement i copy) := by
  constructor
  · intro ht
    cases fixed with
    | some r =>
      obtain ⟨t, p, hp⟩ := fixed_normal_form h r ht
      exact ⟨t, r, p, fun _ he => Option.some.inj he, hp⟩
    | none =>
      cases n with
      | zero =>
        let r := zeroAnc m
        have hv : allPairTests (some r) h := by
          intro j k _
          refine ⟨(!(r j), r k), ?_, ?_⟩
          · intro expected he heq
            have hr := Option.some.inj he
            subst expected
            have hf := (Prod.mk.inj heq).1
            cases r j <;> simp_all
          · rintro ⟨i, _, _⟩
            exact Fin.elim0 i
        obtain ⟨t, p, hp⟩ := fixed_normal_form h r hv
        exact ⟨t, r, p, by simp [allowsRoot], hp⟩
      | succ n =>
        let r := h 0 false
        have hv : allPairTests (some r) h := (observed_root_pair_tests h 0 false).mp ht
        obtain ⟨t, p, hp⟩ := fixed_normal_form h r hv
        exact ⟨t, r, p, by simp [allowsRoot], hp⟩
  · rintro ⟨t, r, placement, hr, hs⟩
    have he : h = fun i copy => eventLabel t r (placement i copy) := funext fun i => funext (hs i)
    rw [he]
    exact tree_implies_pair_tests fixed _ (event_placement_admits_tree fixed t r placement hr)

end

end EskinNoisyPPH
