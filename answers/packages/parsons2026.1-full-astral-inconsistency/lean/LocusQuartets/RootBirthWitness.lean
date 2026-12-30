module

public import LocusQuartets.RootBirthModel

@[expose] public section

namespace LocusQuartets.Root.Birth

/-- A clade containing the specified mothers and excluding the daughter. -/
def Free (i j : ℕ) (t : Tree) : Prop :=
  ∃ v ∈ t.nodes, i ∈ lineages v.mask ∧ j ∈ lineages v.mask ∧ 4 ∉ lineages v.mask

variable {a b m S : ℕ} {u : Pick} {t : Tree} {s : Split} {x : Address}

/-- All affected marks remain below the node. -/
private structure Kept (S : ℕ) (u : Pick) (a : ℕ) : Prop where
  first : u.1 ∈ lineages a
  second : u.2.1 ∈ lineages a
  third : u.2.2.1 = 4 ∨ u.2.2.1 ∈ lineages S → u.2.2.1 ∈ lineages a
  fourth : u.2.2.2 = 4 ∨ u.2.2.2 ∈ lineages S → u.2.2.2 ∈ lineages a

private def Extra (S : ℕ) (u : Pick) : Prop :=
  (u.2.2.1 = 4 ∨ u.2.2.1 ∈ lineages S) ∨ (u.2.2.2 = 4 ∨ u.2.2.2 ∈ lineages S)

private theorem Kept.three (hk : Kept S u a) (he : Extra S u) : 3 ≤ hits u a := by
  rcases he with h|h
  · simp only [hits,colors,marked,present_single,hk.first,hk.second,hk.third h,ite_true]
    omega
  · simp only [hits,colors,marked,present_single,hk.first,hk.second,hk.fourth h,ite_true]
    omega

private theorem Kept.flip (h : Kept S u (a ||| b)) : Kept S u (b ||| a) := by
  rwa [Nat.or_comm]

private structure Affected (S : ℕ) (u : Pick) : Prop where
  first : u.1 = 4 ∨ u.1 ∈ lineages S
  second : u.2.1 = 4 ∨ u.2.1 ∈ lineages S

private theorem marks_three (h : 3 ≤ hits u a) :
    (u.1 ∈ lineages a ∨ u.2.1 ∈ lineages a) ∧
      (u.2.2.1 ∈ lineages a ∨ u.2.2.2 ∈ lineages a) := by
  simp only [hits,colors,marked,present_single] at h
  split_ifs at h <;> first | omega | tauto

private theorem forced (hu : Affected S u) (hk : Kept S u (a ||| b))
    (hd : Disjoint (lineages a) (lineages b))
    (ha : 4 ∈ lineages a) (hs : Disjoint (lineages b) (lineages S)) :
    Kept S u a ∧ u.1 ∉ lineages b ∧ u.2.1 ∉ lineages b := by
  have h (i : ℕ) (hi : i = 4 ∨ i ∈ lineages S) (hm : i ∈ lineages (a ||| b)) :
      i ∈ lineages a ∧ i ∉ lineages b := by
    have hb : i ∉ lineages b := by
      rcases hi with rfl | hS
      · exact Finset.disjoint_left.mp hd ha
      · exact Finset.disjoint_right.mp hs hS
    rw [lineages_union, Finset.mem_union] at hm
    exact ⟨hm.resolve_right hb,hb⟩
  have hx := h _ hu.first hk.first
  have hy := h _ hu.second hk.second
  exact ⟨⟨hx.1,hy.1,fun he => (h _ he (hk.third he)).1,
    fun he => (h _ he (hk.fourth he)).1⟩,hx.2,hy.2⟩

private theorem same_side (hu : Affected S u) (hk : Kept S u (a ||| b))
    (hd : Disjoint (lineages a) (lineages b)) (hm : 4 ∈ lineages (a ||| b))
    (hs : spec (birth S) a b = true) :
    (Kept S u a ∧ u.1 ∉ lineages b ∧ u.2.1 ∉ lineages b) ∨
    (Kept S u b ∧ u.1 ∉ lineages a ∧ u.2.1 ∉ lineages a) := by
  rw [lineages_union,Finset.mem_union] at hm
  have hc := (spec_birth hd).mp hs
  exact hm.imp (fun ha => forced hu hk hd ha (hc.1 ha))
    (fun hb => forced hu hk.flip hd.symm hb (hc.2 hb))

private theorem kept_below (hu : Affected S u) (hk : Kept S u (a ||| b))
    (hd : Disjoint (lineages a) (lineages b)) (hm : 4 ∈ lineages (a ||| b))
    (hs : spec (birth S) a b = true ∨ hits u b = 0) (h : 3 ≤ hits u a) : Kept S u a := by
  rcases hs with hs | hb
  · rcases same_side hu hk hd hm hs with ⟨ha,_⟩ | ⟨_,hx,hy⟩
    · exact ha
    · exact ((marks_three h).1.elim hx hy).elim
  · obtain ⟨hx,hy,hz,hw⟩ := (hits_zero _ _).mp hb
    have drop (i : ℕ) (hi : i ∈ lineages (a ||| b)) (hn : i ∉ lineages b) :=
      (Finset.mem_union.mp ((lineages_union _ _) ▸ hi : i ∈ lineages a ∪ lineages b)).resolve_right hn
    exact ⟨drop _ hk.first hx,drop _ hk.second hy,fun he => drop _ (hk.third he) hz,
      fun he => drop _ (hk.fourth he) hw⟩

private theorem pair_xy (h : u.1 ∈ lineages a ↔ u.2.1 ∈ lineages a) :
    pairing (marked u) a = .xy := by
  simp only [pairing,marked,present_single,h,beq_self_eq_true,ite_true]

private theorem terminal (hu : Affected S u) (hk : Kept S u (a ||| b))
    (hd : Disjoint (lineages a) (lineages b)) (hm : 4 ∈ lineages (a ||| b))
    (hs : spec (birth S) a b = true) {e : ℕ}
    (ha : accepts (marked u) s a b e = true) : s = .xy ∧ ¬ Extra S u := by
  have h : pairing (marked u) a = .xy ∧ pairing (marked u) b = .xy := by
    rcases same_side hu hk hd hm hs with ⟨h,hx,hy⟩ | ⟨h,hx,hy⟩
    · exact ⟨pair_xy (iff_of_true h.first h.second),pair_xy (iff_of_false hx hy)⟩
    · exact ⟨pair_xy (iff_of_false hx hy),pair_xy (iff_of_true h.first h.second)⟩
  simp only [accepts, h.1, h.2, Bool.or_eq_true, Bool.and_eq_true] at ha
  have he := ha.elim And.right And.right
  constructor
  · cases s <;> first | rfl | contradiction
  intro he'
  simp only [beq_iff_eq] at ha
  rcases same_side hu hk hd hm hs with ⟨hk',_⟩ | ⟨hk',_⟩
  · have h₃ := hk'.three he'
    unfold hits at h₃
    omega
  · have h₃ := hk'.three he'
    unfold hits at h₃
    omega

private theorem ballot_large (ht : t.On m) (h : ballot (birth S) u t = some (x,s)) :
    3 ≤ hits u t.mask := by
  rw [ballot] at h
  split at h
  · exact anchor_large ht h
  contradiction

/-- A discordant vote must descend to a clade missing the daughter
before it can reach its anchor. The same holds for any vote if a third
species of the quartet lies below the duplication. -/
private theorem witness (ht : t.On m) (hu : Affected S u) (hk : Kept S u t.mask)
    (hne : s ≠ .xy ∨ Extra S u) (h : ballot (birth S) u t = some (x,s)) :
    ∃ v ∈ t.nodes, 4 ∉ lineages v.mask ∧ Kept S u v.mask ∧ 3 ≤ hits u v.mask := by
  classical
  induction ht generalizing x with
  | leaf => simp [ballot,anchor] at h
  | @join k i j l r hij hd he hl hr ihl ihr =>
    by_cases hm : 4 ∈ lineages (l.mask ||| r.mask)
    · rw [← hl.mask_eq, ← hr.mask_eq] at hd
      match x with
      | [] =>
        obtain ⟨hs,ha⟩ := (ballot_here hd).mp h
        have he := terminal hu hk hd hm hs ha
        exact (hne.elim (fun h' => h' he.1) he.2).elim
      | false :: x =>
        obtain ⟨hs,hb⟩ := (ballot_left hl hd).mp h
        have hk' := kept_below hu hk hd hm hs (ballot_large hl hb)
        obtain ⟨v,hv,h'⟩ := ihl hk' hb
        refine ⟨v,?_,h'⟩
        rw [Tree.nodes,Finset.mem_insert,Finset.mem_union]
        exact .inr (.inl hv)
      | true :: x =>
        obtain ⟨hs,hb⟩ := (ballot_right hr hd).mp h
        rw [spec_swap] at hs
        rw [Nat.or_comm] at hm
        have hk' := kept_below hu hk.flip hd.symm hm hs (ballot_large hr hb)
        obtain ⟨v,hv,h'⟩ := ihr hk' hb
        refine ⟨v,?_,h'⟩
        rw [Tree.nodes,Finset.mem_insert,Finset.mem_union]
        exact .inr (.inr hv)
    · exact ⟨_,Tree.root_mem _,hm,hk,ballot_large (.join hij hd he hl hr) h⟩

theorem only_mothers (ht : t.On m) (hx : 0 ∈ lineages S) (hy : 1 ∈ lineages S)
    (hne : s ≠ .xy ∨ 2 ∈ lineages S ∨ 3 ∈ lineages S) (hu : u ∈ copies (birth S) m)
    (h : ballot (birth S) u t = some (x,s)) :
    u = mothers ∧ (Free 1 2 t ∨ Free 0 3 t) ∧ (Free 1 3 t ∨ Free 0 2 t) := by
  simp only [mem_copies,birth,mem_carriers] at hu
  obtain ⟨⟨h₀,hx'⟩,⟨h₁,hy'⟩,⟨h₂,hz'⟩,⟨h₃,hw'⟩⟩ := hu
  have ha : Affected S u :=
    ⟨hx'.elim (fun e => .inr (e.symm ▸ hx)) (fun h' => .inl h'.1),
      hy'.elim (fun e => .inr (e.symm ▸ hy)) (fun h' => .inl h'.1)⟩
  have hk : Kept S u t.mask := by
    rw [ht.mask_eq]
    exact ⟨h₀,h₁,fun _ => h₂,fun _ => h₃⟩
  have hn : s ≠ .xy ∨ Extra S u := by
    refine hne.imp_right fun he => ?_
    rcases he with hz|hw
    · exact .inl (hz'.elim (fun e => .inr (e.symm ▸ hz)) (fun h' => .inl h'.1))
    · exact .inr (hw'.elim (fun e => .inr (e.symm ▸ hw)) (fun h' => .inl h'.1))
  obtain ⟨v,hv,hD,hv',hm⟩ := witness ht ha hk hn h
  have eu : u = mothers := by
    refine Prod.ext (hx'.resolve_right ?_) (Prod.ext (hy'.resolve_right ?_)
      (Prod.ext (hz'.resolve_right ?_) (hw'.resolve_right ?_)))
    · exact fun he => hD (he.1 ▸ hv'.first)
    · exact fun he => hD (he.1 ▸ hv'.second)
    · exact fun he => hD (he.1 ▸ hv'.third (.inl he.1))
    · exact fun he => hD (he.1 ▸ hv'.fourth (.inl he.1))
  subst u
  refine ⟨rfl,?_⟩
  rcases (marks_three hm).2 with h₂|h₃
  · exact ⟨.inl ⟨v,hv,hv'.second,h₂,hD⟩, .inr ⟨v,hv,hv'.first,h₂,hD⟩⟩
  · exact ⟨.inr ⟨v,hv,hv'.first,h₃,hD⟩, .inl ⟨v,hv,hv'.second,h₃,hD⟩⟩

end LocusQuartets.Root.Birth
