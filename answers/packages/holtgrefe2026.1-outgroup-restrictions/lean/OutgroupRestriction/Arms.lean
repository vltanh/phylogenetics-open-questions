module

public import OutgroupRestriction.ArmDefs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction

/-- `lem:orders`. The pair restrictions recover a directed order. -/
theorem directed_order {L : Type*} [DecidableEq L] (a b : List L)
    (pairs : ∀ x y, onPair x y a = onPair x y b) :
    a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y _ => simpa [onPair] using pairs y y
  | cons x a ih =>
    cases b with
    | nil => simpa [onPair] using pairs x x
    | cons y b =>
      have e := pairs x y
      simp [onPair] at e
      obtain rfl := e.1
      congr 1
      apply ih
      intro u v
      have t := pairs u v
      simp only [onPair,List.filter_cons] at t
      split at t <;> simp_all only [onPair,List.cons.injEq,true_and]

variable {L : Type*} [DecidableEq L] {a b c d : List L}

private lemma pivot (data : ArmData a b c d) (disjoint : ∀ x ∈ c, x ∉ d)
    (x : L) (ha : x ∈ a) (hc : x ∈ c) :
    (∀ u, u ∈ a ↔ u ∈ c) ∧ (∀ u, u ∈ b ↔ u ∈ d) := by
  have align (u : L) :
      onPair x u a = onPair x u c ∧ onPair x u b = onPair x u d := by
    refine (data x u).resolve_right ?_
    intro e
    have h : x ∈ onPair x u a := by simp [onPair,ha]
    rw [e.1] at h
    exact disjoint x hc (List.mem_filter.mp h).1
  constructor
  · intro u
    simpa [onPair] using show u ∈ onPair x u a ↔ u ∈ onPair x u c by rw [(align u).1]
  intro u
  simpa [onPair] using show u ∈ onPair x u b ↔ u ∈ onPair x u d by rw [(align u).2]

private lemma ordered (data : ArmData a b c d)
    (ab : ∀ x ∈ a, x ∉ b) (cd : ∀ x ∈ c, x ∉ d)
    (same : ∀ u, u ∈ a ↔ u ∈ c) : a = c := by
  apply directed_order
  intro x y
  rcases data x y with e|⟨l,r⟩
  · exact e.1
  have p : onPair x y a = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    have za := (List.mem_filter.mp hz).1
    rw [l] at hz
    exact cd z ((same z).mp za) (List.mem_filter.mp hz).1
  have q : onPair x y c = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    have zc := (List.mem_filter.mp hz).1
    rw [← r] at hz
    exact ab z ((same z).mpr zc) (List.mem_filter.mp hz).1
  exact p.trans q.symm

private lemma aligned (data : ArmData a b c d)
    (ab : ∀ x ∈ a, x ∉ b) (cd : ∀ x ∈ c, x ∉ d)
    (x : L) (ha : x ∈ a) (hc : x ∈ c) :
    a = c ∧ b = d := by
  obtain ⟨p,q⟩ := pivot data cd x ha hc
  refine ⟨ordered data ab cd p, ordered (a:=b) (b:=a) (c:=d) (d:=c) ?_
    (fun y h t => ab y t h) (fun y h t => cd y t h) q⟩
  intro y z
  exact (data y z).imp And.symm And.symm

private lemma orient (data : ArmData a b c d)
    (ab : ∀ x ∈ a, x ∉ b) (cd : ∀ x ∈ c, x ∉ d)
    (x : L) (ha : x ∈ a) : ArmsEq a b c d := by
  have h : x ∈ onPair x x a := by simp [onPair,ha]
  rcases data x x with e|e
  · rw [e.1] at h
    exact .inl (aligned data ab cd x ha (List.mem_filter.mp h).1)
  rw [e.1] at h
  exact .inr (aligned (fun y z => Or.symm (data y z)) ab
    (fun y hy t => cd y t hy) x ha (List.mem_filter.mp h).1)

/-- `lem:orders`. For disjoint arm lists, allowing a new exchange in each
pair restriction still determines the lists up to one global exchange. -/
theorem exchangeable_arms {L : Type*} [DecidableEq L] (a b c d : List L)
    (ab : ∀ x ∈ a, x ∉ b) (cd : ∀ x ∈ c, x ∉ d)
    (data : ArmData a b c d) : ArmsEq a b c d := by
  by_cases h : ∃ x, x ∈ a
  · obtain ⟨x,ha⟩ := h
    exact orient data ab cd x ha
  by_cases j : ∃ x, x ∈ b
  · obtain ⟨x,hb⟩ := j
    have swap : ArmData b a d c := fun y z => (data y z).imp And.symm And.symm
    exact (orient swap (fun y hy t => ab y t hy) (fun y hy t => cd y t hy)
      x hb).imp And.symm And.symm
  have ha := List.eq_nil_iff_forall_not_mem.mpr (show ∀ x, x ∉ a from
    fun x p => h ⟨x,p⟩)
  have hb := List.eq_nil_iff_forall_not_mem.mpr (show ∀ x, x ∉ b from
    fun x p => j ⟨x,p⟩)
  subst a b
  have e (x y : L) : onPair x y [] = onPair x y c ∧ onPair x y [] = onPair x y d :=
    (data x y).elim id And.symm
  exact .inl ⟨directed_order _ _ (fun x y => (e x y).1),
    directed_order _ _ (fun x y => (e x y).2)⟩

end OutgroupRestrictionProof
