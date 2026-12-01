module
public import QuartetPlacement.Edges
public section
namespace QuartetPlacement

theorem required {T : Tree} {Q : Addr → Prop} {e : Addr} (h : valid T e)
    (c : certifies T Q e) (q : Addr) (hq : endpoint T e q) : Q q := by
  classical
  by_contra absent
  rcases hq with ⟨sv,rfl⟩ | ⟨b,rfl⟩
  · have eq := c (q++[false]) ((site_child T q false).1 sv) (by
      intro p hp
      by_contra different
      exact absent ((adjacent_detect p q false).1 different ▸ hp))
    have := congrArg List.length eq
    simp at this
  · have eq := c q (prefix_valid q [b] T h) (by
      intro p hp
      by_contra different
      exact absent ((adjacent_detect p q b).1 (Ne.symm different) ▸ hp))
    have := congrArg List.length eq
    simp at this

/-- Theorem 2. A family certifies a nominated edge exactly when it queries each
internal endpoint. -/
theorem certificate_iff (T : Tree) (Q : Addr → Prop) (e : Addr) (h : valid T e) :
    certifies T Q e ↔ ∀ q, endpoint T e q → Q q := by
  refine ⟨required h, ?_⟩
  intro use f hf answers
  have ext : ∃ s, f=e++s := by
    cases e using List.reverseRecOn with
    | nil => exact ⟨f,rfl⟩
    | append_singleton p b _ =>
      have parent := use p (Or.inr ⟨b,rfl⟩)
      have ans := (answers p parent).symm
      rw [reply_prefix] at ans
      obtain ⟨s,eq⟩ := (reply_selects p f b).1 ans
      exact ⟨s,by simpa using eq⟩
  obtain ⟨s,rfl⟩ := ext
  cases s with
  | nil => simp
  | cons c s =>
    have internal := site_of_extension e s c T hf
    have ans := answers e (use e (Or.inl ⟨internal,rfl⟩))
    rw [reply_prefix,reply_self] at ans
    contradiction

theorem mem_sites (T : Tree) (p : Addr) : p ∈ sites T ↔ site T p := by
  induction T generalizing p with
  | leaf => simp [sites,site]
  | fork l r hl hr =>
    cases p with
    | nil => simp [sites,site]
    | cons b p => cases b <;> simp [sites,site,hl,hr]

/-- Theorem 3. A nonadaptive family separates every insertion edge exactly
when all old internal vertices occur as query sites. -/
theorem universal_iff (T : Tree) (Q : Addr → Prop) :
    (∀ e, valid T e → certifies T Q e) ↔ ∀ q ∈ sites T, Q q := by
  constructor
  · intro all q hq
    have sv := (mem_sites T q).1 hq
    have va := site_valid T q sv
    exact (certificate_iff T Q q va).1 (all q va) q (Or.inl ⟨sv,rfl⟩)
  · intro all e he
    apply (certificate_iff T Q e he).2
    intro q hq
    apply all q
    apply (mem_sites T q).2
    rcases hq with ⟨ss,rfl⟩ | ⟨b,rfl⟩
    · exact ss
    · exact (site_child T q b).2 he

/-- Theorem 3, size. The total number of old leaves includes the anchor and is
one greater than the number of downward leaves. -/
theorem site_count (T : Tree) : (sites T).card + 1 = leaves T := by
  induction T with
  | leaf => simp [sites,leaves]
  | fork l r hl hr =>
    have d : Disjoint ((sites l).image (false :: ·)) ((sites r).image (true :: ·)) := by
      apply Finset.disjoint_left.mpr
      intro e a b
      simp only [Finset.mem_image] at a b
      obtain ⟨x,_,rfl⟩ := a
      obtain ⟨y,_,h⟩ := b
      simp at h
    have inj (v : Bool) : Function.Injective (v :: · : Addr → Addr) := by
      intro a b hh; simpa using hh
    simp [sites,leaves,Finset.card_union_of_disjoint d,
      Finset.card_image_of_injective _ (inj false), Finset.card_image_of_injective _ (inj true)] at *
    omega

end QuartetPlacement
