module

public import LocusQuartets.RootAddress
public import LocusQuartets.KingmanScore

@[expose] public section

namespace LocusQuartets.Root

variable {p : Pattern} {u : Pick} {m : ℕ} {l r t w : Tree}
  {x y : Address} {s s' : Split}

theorem locate_node (hx : locate t x = some w) : w ∈ t.nodes := by
  classical
  induction t generalizing x with
  | leaf i =>
    cases x <;> simp [locate] at hx
    rw [← hx]
    exact Tree.root_mem _
  | join l r hl hr =>
    match x with
    | [] =>
      rw [← Option.some.inj hx]
      exact Tree.root_mem _
    | false :: z =>
      rw [Tree.nodes,Finset.mem_insert,Finset.mem_union]
      exact .inr (.inl (hl hx))
    | true :: z =>
      rw [Tree.nodes,Finset.mem_insert,Finset.mem_union]
      exact .inr (.inr (hr hx))

private theorem locate_below {d : Bool} (hx : locate t (d :: x) = some w) :
    w.mergers < t.mergers := by
  cases t with
  | leaf => simp [locate] at hx
  | join l r =>
    rw [Tree.mergers]
    cases d
    · have := Tree.node_le (locate_node (t := l) (x := x) hx)
      omega
    · have := Tree.node_le (locate_node (t := r) (x := x) hx)
      omega

private theorem locate_cross {i j : ℕ} (hl : l.On i) (hr : r.On j)
    (hd : Disjoint (lineages i) (lineages j))
    (hx : locate l x = some w) (hy : locate r y = some w) : False := by
  have hw := hl.node (locate_node hx)
  have hw' := hr.node (locate_node hy)
  obtain ⟨a,ha⟩ := (lineages_nonempty _).mpr hw.1.pos
  exact Finset.disjoint_left.mp hd (hw.2 ha) (hw'.2 ha)

theorem locate_unique (ht : t.On m) (hx : locate t x = some w) (hy : locate t y = some w) :
    x = y := by
  induction ht generalizing x y with
  | leaf => cases x <;> cases y <;> simp [locate] at *
  | @join k i j l r _ hd _ hl hr ihl ihr =>
    match x,y with
    | [],[] => rfl
    | [],d :: z =>
      have he := locate_below hy
      rw [Option.some.inj hx] at he
      exact (Nat.lt_irrefl _ he).elim
    | d :: z,[] =>
      have he := locate_below hx
      rw [Option.some.inj hy] at he
      exact (Nat.lt_irrefl _ he).elim
    | false :: a,false :: b => exact congrArg _ (ihl (x := a) (y := b) hx hy)
    | true :: a,true :: b => exact congrArg _ (ihr (x := a) (y := b) hx hy)
    | false :: a,true :: b => exact (locate_cross hl hr hd (x := a) (y := b) hx hy).elim
    | true :: a,false :: b => exact (locate_cross hl hr hd (x := b) (y := a) hy hx).elim

private theorem Displays.pair (h : Displays u m s) :
    pairing (marked u) m = s :=
  (displays_iff (by rw [← below_card]; exact h.1) s).mp h

private theorem Displays.complement {a b : ℕ} (ha : Displays u a s) (hb : Displays u b s')
    (hd : Disjoint (lineages a) (lineages b)) : s = s' := by
  have he : spec (marked u) a b = true := by
    have h : colors (marked u) (a ||| b) = colors (marked u) a + colors (marked u) b :=
      hits_add u hd
    rw [spec,h]
    simp [marked]
  rw [← ha.pair, ← hb.pair]
  exact Kingman.spec_pairing he (by change hits u a = _; rw [← below_card]; exact ha.1)
    (by change hits u b = _; rw [← below_card]; exact hb.1)

theorem AnchorAt.unique (ht : t.On m) (hx : AnchorAt u t x s) (hy : AnchorAt u t y s') :
    x = y ∧ s = s' := by
  obtain ⟨l,r,hl,hx,h₁⟩ := hx
  obtain ⟨l',r',hr,hy,h₂⟩ := hy
  obtain ⟨rfl,rfl⟩ := Tree.join.inj (hx.unique hy)
  refine ⟨locate_unique ht hl hr,?_⟩
  have h : Disjoint (lineages l.mask) (lineages r.mask) := by
    cases (ht.node hx.1).1 with
    | join _ hd _ ha hb =>
      rwa [ha.mask_eq,hb.mask_eq]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact h₁.pair.symm.trans h₂.pair
  · exact h₁.complement h₂ h
  · exact h₁.complement h₂ h.symm
  · exact h₁.pair.symm.trans h₂.pair

/-- The speciation criterion tests every triple of the chosen copies. -/
def SpeciationDriven (p : Pattern) (u : Pick) (t : Tree) : Prop :=
  ∀ l r, Tree.join l r ∈ t.nodes → ∀ q, q.card = 3 → AtFork u q l.mask r.mask →
    spec p l.mask r.mask = true

theorem ballot_iff_mrca (hp : SmallCarriers p) (ht : t.On m) (hu : u ∈ copies p m) :
    ballot p u t = some (x,s) ↔ SpeciationDriven p u t ∧ AnchorAt u t x s := by
  obtain ⟨y,q,ha,hq⟩ := anchor_exists hp hu ht
  rw [SpeciationDriven, ← tripleTags_iff ht, ballot, ha]
  constructor
  · intro h
    split at h
    next hs =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hs,hq⟩
    contradiction
  · rintro ⟨hs,h⟩
    obtain ⟨rfl,rfl⟩ := AnchorAt.unique ht hq h
    rw [ite_eq_left hs]

theorem eligible_iff_mrca (hp : SmallCarriers p) (ht : t.On m) :
    u ∈ eligibleCopies p s t ↔
      u ∈ copies p m ∧ SpeciationDriven p u t ∧ ∃ x, AnchorAt u t x s := by
  rw [mem_eligible, ht.mask_eq]
  refine and_congr_right fun hu => ?_
  simp only [ballot_iff_mrca hp ht hu, exists_and_left]

theorem class_iff_mrca (hp : SmallCarriers p) (ht : t.On m) :
    x ∈ locusClasses p s t ↔
      ∃ u ∈ copies p m, SpeciationDriven p u t ∧ AnchorAt u t x s := by
  rw [locusClasses,Finset.mem_image]
  refine exists_congr fun u => ?_
  rw [eligible_iff_mrca hp ht]
  constructor
  · rintro ⟨⟨hu,hs,y,hy⟩,he⟩
    have hb := (ballot_iff_mrca hp ht hu).mpr ⟨hs,hy⟩
    rw [ballot] at hb
    split at hb
    · simp only [addressOf,hb,Option.map_some,Option.getD_some] at he
      exact ⟨hu,hs,he ▸ hy⟩
    contradiction
  · rintro ⟨hu,hs,hx⟩
    refine ⟨⟨hu,hs,_,hx⟩,?_⟩
    have hb := (ballot_iff_mrca hp ht hu).mpr ⟨hs,hx⟩
    rw [ballot] at hb
    split at hb
    · rw [addressOf,hb]
      rfl
    contradiction

end LocusQuartets.Root
