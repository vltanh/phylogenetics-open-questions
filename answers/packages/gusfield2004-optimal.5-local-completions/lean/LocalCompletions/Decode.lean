module

public import LocalCompletions.Hub

set_option autoImplicit false

@[expose] public section

open LocalCompletionsChallenge

namespace LocalCompletions

variable {R C T D : Type*}

variable {V : Type*} [LinearOrder V] {G : V → V → Prop} [DecidableRel G]
  {X : Complete (StarRow V) (WithTop V)} {z : WithTop V → Bool}

omit [LinearOrder V] in
theorem raw_class {Q : Set (StarRow V)} {x : V} {a : StarRow V} (ha : a ∈ Q)
    (e : SameWitness (orient X z) x ⊤ Q) (w : StarRow V) :
    w ∈ Q ↔ X w x = X a x ∧ X w ⊤ = X a ⊤ := by
  obtain ⟨k,hk⟩ := e
  rw [hk, ← (hk _).mp ha]
  simp only [Prod.mk.injEq, orient, Bool.xor_left_inj]

theorem overlap (h : Completes (starMatrix G) X) (irr : ∀ i, ¬G i i)
    {Q : Set (StarRow V)} {a : StarRow V}
    (hw : ∀ (x : V) w, w ∈ Q ↔ X w x = X a x ∧ X w ⊤ = X a ⊤)
    {x y : V} (e : G x y) (eq : X a x = X a y) :
    ∃ w, X w x = true ∧ X w y = true := by
  cases hy : X a y
  · have hx := eq.trans hy
    cases ht : X a ⊤
    · have mem := (hw x (data y)).mpr
        ⟨(arc_entry h irr e).trans hx.symm, (diag h y).2.trans ht.symm⟩
      have hbad := ((hw y _).mp mem).1
      rw [(diag h y).1, hy] at hbad
      contradiction
    · have he := arm_entry h x true
      refine ⟨arm x true, he.1, ?_⟩
      cases hb : X (arm x true) y
      · have mem := (hw y _).mpr ⟨hb.trans hy.symm, he.2.trans ht.symm⟩
        have hbad := ((hw x _).mp mem).1
        rw [he.1, hx] at hbad
        contradiction
      · rfl
  · exact ⟨a, eq.trans hy, hy⟩

theorem decode [Nonempty V] [Fintype V] (irr : ∀ i, ¬G i i)
    (h : Completes (starMatrix G) X) (ok : SongGood (orient X z)) : TwoAcyclic G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨Q, hQ, hw⟩ := (ok ⊤ ⟨_, flipEdge (hub_edge h z v)⟩).2
  obtain ⟨a,ha⟩ := hQ
  have raw (x : V) (w : StarRow V) : w ∈ Q ↔ X w x = X a x ∧ X w ⊤ = X a ⊤ :=
    raw_class ha (hw _ _ (ofEdge (flipEdge (hub_edge h z x))) (WithTop.coe_lt_top x)
      (hub_edge h z x)) w
  let support (x : V) := Finset.univ.filter (fun w => X w x = true)
  apply (ranking G).mpr
  refine ⟨fun x => X a x, fun x => (support x).card, fun x y e eq => Finset.card_lt_card ?_⟩
  have zero := arc_entry h irr e
  have one := (diag h y).1
  have sub : support x ⊆ support y := by
    intro w hwx
    have first := (Finset.mem_filter.mp hwx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases second : X w y
    · apply False.elim
      apply no_inner h ok x y
      apply four_orient
      intro i j
      cases i <;> cases j
      · exact ⟨none, Prod.ext (fixed_bit h _ _ rfl) (fixed_bit h _ _ rfl)⟩
      · exact ⟨data y, Prod.ext zero one⟩
      · exact ⟨w, Prod.ext first second⟩
      · obtain ⟨t, tx, ty⟩ := overlap h irr raw e eq
        exact ⟨t, Prod.ext tx ty⟩
    · rfl
  exact (Finset.ssubset_iff_of_subset sub).mpr
    ⟨data y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one⟩, by simp [support, zero]⟩

end LocalCompletions
