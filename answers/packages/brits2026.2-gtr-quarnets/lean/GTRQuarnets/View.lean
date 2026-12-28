module

public import GTRQuarnets.Population

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

theorem rot_unit {T : Trinet d} (h : UnitPairs T) : UnitPairs (rotate T) := by
  refine ⟨h.2.2, ?_, ?_⟩
  · intro i k
    simp only [rotate, h.1, eq_comm]
  · intro j k
    simp only [rotate, h.2.1, eq_comm]

theorem rot_eq {T C : Trinet d} (h : Cyclic C) : rotate T = C ↔ T = C := by
  constructor
  · intro e
    funext i j k
    change rotate T j k i = _
    rw [e, h j k i]
  · rintro rfl
    funext i j k
    exact (h i j k).symm

theorem triple_test (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    {T : Trinet d} {active : Prop} (ht : TripleModel (productMoment pi phi) T active) :
    ¬ StarTest (productMoment pi phi) T ↔ active := by
  obtain ⟨x,y,z,N,rfl,ht⟩ := ht
  have cyc : Cyclic (productMoment pi phi) := productMoment_cycle pi phi
  rcases ht with ⟨na, rfl⟩ | ⟨ha, p, hn⟩
  · exact iff_of_false (not_not.mpr (star_passes h x y z)) na
  · have pairs := normalized_pairs h p
    have bad := triangle_not_star hd h p
    apply iff_of_true _ ha
    rcases hn with rfl | rfl | rfl
    · rw [star_iff _ _ _ _ pairs]
      exact bad
    · rw [star_iff _ _ _ _ (rot_unit pairs), rot_eq cyc]
      exact bad
    · rw [star_iff _ _ _ _ (rot_unit (rot_unit pairs)), rot_eq cyc, rot_eq cyc]
      exact bad

namespace View

variable (v : View Y)

def Fits (pi : X → ℝ) (phi : Mode d → X → ℝ) (S : Population X Y Ω) : Prop :=
  (∀ a b c, v.three a b c → TripleModel (productMoment pi phi) (S.tri phi a b c)
    (v.visible a b c)) ∧
  (∀ a b c e, a ≠ b → c ≠ e → v.same a b → ¬ v.same a c → ¬ v.same a e →
    S.splitModel pi phi a b c e) ∧
  (∀ u w r z, v.spans u w r z → v.rank u < v.rank w → v.rank w < v.rank r →
    ∀ i, i ≠ 0 → CyclePairs (S.pair phi i) u w r z)

theorem sym {a b : Y} : v.same a b ↔ v.same b a := ⟨v.equiv.symm, v.equiv.symm⟩

theorem near {a b c : Y} (h : v.same a b) : v.same a c ↔ v.same b c :=
  ⟨v.equiv.trans (v.equiv.symm h), v.equiv.trans h⟩

theorem neq {a b : Y} (h : ¬v.same a b) : a ≠ b := by
  rintro rfl
  exact h (v.equiv.refl _)

theorem choose_pair {a b : Y} (h : ¬v.same a b) (x : Y) :
    ¬v.same x a ∨ ¬v.same x b := by
  by_cases hx : v.same x a
  · exact .inr (fun hb => h ((v.near hx).1 hb))
  · exact .inl hx

theorem spanning : ∃ a b, v.three a b v.pivot := by
  obtain ⟨a,b,c,ab,ac,bc⟩ := v.branching
  by_cases hx : v.same v.pivot a
  · exact ⟨b,c,bc,fun hb => ab ((v.near hx).1 (v.equiv.symm hb)),
      fun hc => ac ((v.near hx).1 (v.equiv.symm hc))⟩
  have ha : ¬ v.same a v.pivot := fun e => hx (v.equiv.symm e)
  rcases v.choose_pair bc v.pivot with hb | hc
  · exact ⟨a,b,ab,ha,fun e => hb (v.equiv.symm e)⟩
  · exact ⟨a,c,ac,ha,fun e => hc (v.equiv.symm e)⟩

theorem off {a b c z : Y} (h : v.spans a b c z) :
    ¬v.same a v.pivot ∧ ¬v.same b v.pivot ∧ ¬v.same c v.pivot := by
  have g (x : Y) (hn : ¬v.same x z) : ¬v.same x v.pivot :=
    fun e => hn (v.equiv.trans e (v.equiv.symm h.2.2))
  exact ⟨g a h.1.2.1, g b h.1.2.2.1, g c h.1.2.2.2⟩

end View

end GTRQuarnets
