module

public import LocusQuartets.KingmanForest
public import LocusQuartets.KingmanPrune

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open scoped Classical
open Root (Tree Forest lineages orderedJoin)

variable {b m : ℕ} {l r t u v : Tree} {F : Finset Tree}

/-- Restore the ordering by mask after pruning. -/
def orient : Tree → Tree
  | .leaf i => .leaf i
  | .join l r => orderedJoin (orient l) (orient r)

theorem orient_mask (t : Tree) : (orient t).mask = t.mask := by
  induction t with
  | leaf => rfl
  | join l r hl hr => rw [orient, Root.ordered_mask, hl, hr, Tree.mask]

def project (b : ℕ) (t : Tree) : Option Tree :=
  (prune b t).map orient

def projectedJoin : Option Tree → Option Tree → Option Tree
  | none, r => r
  | some l, none => some l
  | some l, some r => some (orderedJoin l r)

theorem project_join (b : ℕ) (l r : Tree) :
    project b (.join l r) = projectedJoin (project b l) (project b r) := by
  simp only [project, prune]
  cases prune b l <;> cases prune b r <;> rfl

theorem project_leaf (b i : ℕ) :
    project b (.leaf i) = if i &&& b = 0 then none else some (.leaf (i &&& b)) := by
  rw [project, prune]
  split <;> rfl

theorem project_mask (h : project b t = some u) : u.mask = t.mask &&& b := by
  rw [← mask_prune b t]
  unfold project at h
  cases he : prune b t <;> simp [he] at h
  subst u
  exact orient_mask _

theorem project_subset (h : project b t = some u) :
    lineages u.mask ⊆ lineages t.mask := by
  rw [project_mask h, Root.lineages_inter]
  exact Finset.inter_subset_left

theorem project_disjoint (hd : Disjoint (lineages l.mask) (lineages r.mask))
    (hl : project b l = some u) (hr : project b r = some v) :
    Disjoint (lineages u.mask) (lineages v.mask) :=
  hd.mono (project_subset hl) (project_subset hr)

private theorem unequal (hu : u.On u.mask)
    (hd : Disjoint (lineages u.mask) (lineages v.mask)) : u.mask ≠ v.mask := by
  intro he
  rw [← he, disjoint_self] at hd
  exact ((Root.lineages_nonempty _).mpr hu.pos).ne_empty hd

theorem project_valid (h : t.On m) (hp : project b t = some u) : u.On u.mask := by
  induction h generalizing u with
  | leaf m hm =>
    rw [project_leaf] at hp
    split at hp
    · contradiction
    next hne =>
      cases hp
      apply Tree.On.leaf
      have hsub : lineages (m &&& b) ⊆ lineages m := by
        rw [Root.lineages_inter]
        exact Finset.inter_subset_left
      have hpos := Finset.card_pos.mpr ((Root.lineages_nonempty _).mpr (Nat.pos_of_ne_zero hne))
      have hle := Finset.card_le_card hsub
      rw [Tree.mask]
      omega
  | @join m a c l r _ hd _ hl hr ihl ihr =>
    rw [project_join] at hp
    cases left : project b l <;> cases right : project b r <;>
      simp only [left, right, projectedJoin, reduceCtorEq, Option.some.injEq] at hp
    · subst u
      exact ihr right
    · subst u
      exact ihl left
    next x y =>
      subst u
      have hx := ihl left
      have hy := ihr right
      rw [← hl.mask_eq, ← hr.mask_eq] at hd
      have he := project_disjoint hd left right
      unfold orderedJoin
      split
      next hxy => exact .join hxy he (Root.lineages_union _ _).symm hx hy
      next hxy =>
        exact .join (lt_of_le_of_ne (le_of_not_gt hxy) (unequal hx he).symm) he.symm
          (Root.lineages_union _ _).symm hy hx

private theorem join_comm (hne : u.mask ≠ v.mask) : orderedJoin u v = orderedJoin v u := by
  unfold orderedJoin
  split <;> split <;> first | rfl | omega

theorem project_ordered {x y : Tree} (h : Forest F) (hp : (x,y) ∈ F.offDiag) (b : ℕ) :
    project b (orderedJoin x y) = projectedJoin (project b x) (project b y) := by
  obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hp
  unfold orderedJoin
  split
  · exact project_join _ _ _
  rw [project_join]
  cases ex : project b x <;> cases ey : project b y <;> try rfl
  exact congrArg some (join_comm
    (unequal (project_valid (h.valid y hy) ey)
      (project_disjoint (h.disjoint y hy x hx hne.symm) ey ex)))

/-- The surviving gene trees at a fixed rank. -/
def projected (b : ℕ) (F : Finset Tree) :=
  F.biUnion (fun t => (project b t).toFinset)

@[simp] theorem mem_projected :
    u ∈ projected b F ↔ ∃ t ∈ F, project b t = some u := by
  simp [projected, Option.mem_def]

theorem project_injective (h : Forest F) (hl : l ∈ F) (hr : r ∈ F)
    (el : project b l = some u) (er : project b r = some u) : l = r := by
  by_contra hne
  exact unequal (project_valid (h.valid l hl) el)
    (project_disjoint (h.disjoint _ hl _ hr hne) el er) rfl

theorem projected_forest (h : Forest F) (b : ℕ) : Forest (projected b F) := by
  constructor
  · intro u hu
    obtain ⟨t, ht, he⟩ := mem_projected.mp hu
    exact project_valid (h.valid _ ht) he
  · intro u hu v hv hne
    obtain ⟨l, hl, el⟩ := mem_projected.mp hu
    obtain ⟨r, hr, er⟩ := mem_projected.mp hv
    have hne' : l ≠ r := by
      rintro rfl
      exact hne (Option.some.inj (el.symm.trans er))
    exact project_disjoint (h.disjoint _ hl _ hr hne') el er

theorem projected_pair (h : Forest F) (hp : (l,r) ∈ F.offDiag)
    (el : project b l = some u) (er : project b r = some v) :
    (u,v) ∈ (projected b F).offDiag := by
  obtain ⟨hl,hr,hne⟩ := Finset.mem_offDiag.mp hp
  refine Finset.mem_offDiag.mpr ⟨mem_projected.mpr ⟨_,hl,el⟩, mem_projected.mpr ⟨_,hr,er⟩, ?_⟩
  rintro he
  have he' : u = v := he
  subst v
  exact hne (project_injective h hl hr el er)

theorem projected_step_visible (h : Forest F) (hp : (l,r) ∈ F.offDiag)
    (el : project b l = some u) (er : project b r = some v) :
    projected b (Root.step F l r) = Root.step (projected b F) u v := by
  have he : projected b ((F.erase l).erase r) = ((projected b F).erase u).erase v := by
    obtain ⟨hl,hr,_⟩ := Finset.mem_offDiag.mp hp
    ext t
    simp only [mem_projected, Finset.mem_erase]
    constructor
    · rintro ⟨x, ⟨hxr,hxl,hx⟩,ex⟩
      refine ⟨?_, ?_, ⟨x,hx,ex⟩⟩
      · rintro rfl
        exact hxr (project_injective h hx hr ex er)
      · rintro rfl
        exact hxl (project_injective h hx hl ex el)
    · rintro ⟨htv,htu,x,hx,ex⟩
      refine ⟨x,⟨?_,?_,hx⟩,ex⟩
      · rintro rfl
        exact htv (Option.some.inj (ex.symm.trans er))
      · rintro rfl
        exact htu (Option.some.inj (ex.symm.trans el))
  rw [Root.step, Root.step, ← he, projected, Finset.biUnion_insert, project_ordered h hp, el, er]
  simp [projectedJoin, projected]

theorem projected_step_hidden (h : Forest F) (hp : (l,r) ∈ F.offDiag)
    (he : project b l = none ∨ project b r = none) :
    projected b (Root.step F l r) = projected b F := by
  have hx : insert l (insert r ((F.erase l).erase r)) = F := by
    obtain ⟨hl,hr,hne⟩ := Finset.mem_offDiag.mp hp
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm,hr⟩), Finset.insert_erase hl]
  conv => rhs; rw [← hx]
  rw [Root.step, projected, Finset.biUnion_insert, project_ordered h hp, projected,
    Finset.biUnion_insert, Finset.biUnion_insert]
  rcases he with he|he
  · simp [he, projectedJoin]
  · cases project b l <;> simp [he, projectedJoin]

theorem projected_initial (b m : ℕ) :
    projected b (Root.initial m) = Root.initial (m &&& b) := by
  ext t
  rw [mem_projected, Root.initial, Root.initial, Root.lineages_inter, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    rw [project_leaf, Nat.two_pow_and] at he
    cases h : b.testBit i with
    | false => simp [h] at he
    | true =>
      refine ⟨i, Finset.mem_inter.mpr ⟨hi, (Root.mem_lineages _ _).mpr h⟩, ?_⟩
      simpa [h] using he
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hm,hb⟩ := Finset.mem_inter.mp hi
    refine ⟨_, Finset.mem_image.mpr ⟨i,hm,rfl⟩, ?_⟩
    rw [project_leaf, Nat.two_pow_and, (Root.mem_lineages _ _).mp hb]
    simp

end LocusQuartets.Kingman
