module

public import GTRQuarnets.Sectors

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

namespace View

variable {v w : View Y} {S : Population X Y Ω} {a b c z : Y}

theorem rev3 (h : v.three a b c) : v.three c b a :=
  ⟨fun e => h.2.2 (v.equiv.symm e), fun e => h.2.1 (v.equiv.symm e),
    fun e => h.1 (v.equiv.symm e)⟩

theorem swap12 (h : v.spans a b c z) : v.spans b a c z :=
  ⟨⟨⟨fun e => h.1.1.1 (v.equiv.symm e), h.1.1.2.2, h.1.1.2.1⟩,
    h.1.2.2.1, h.1.2.1, h.1.2.2.2⟩, h.2⟩

theorem swap23 (h : v.spans a b c z) : v.spans a c b z :=
  ⟨⟨⟨h.1.1.2.1, h.1.1.1, fun e => h.1.1.2.2 (v.equiv.symm e)⟩,
    h.1.2.1, h.1.2.2.2, h.1.2.2.1⟩, h.2⟩

theorem reverse3 (h : v.spans a b c z) : v.spans c b a z :=
  ⟨⟨rev3 h.1.1, h.1.2.2.2, h.1.2.2.1, h.1.2.1⟩, h.2⟩

theorem middle_iff (fit : v.Fits pi phi S) {i : Mode d} (hi : i ≠ 0) (s : v.spans a b c z) :
    v.ordered a b c z ↔ Middle (S.pair phi i) a b c z := by
  have get {u w r} (span : v.spans u w r z)
      (order : (v.rank u < v.rank w ∧ v.rank w < v.rank r) ∨
        (v.rank r < v.rank w ∧ v.rank w < v.rank u)) : Middle (S.pair phi i) u w r z := by
    rcases order with e | e
    · exact cycle_middle (fit.2.2 _ _ _ _ span e.1 e.2 i hi)
    · exact (middle_switch (S.pair_sym phi i)).2
        (cycle_middle (fit.2.2 _ _ _ _ (reverse3 span) e.1 e.2 i hi))
  refine ⟨fun e => get s e.2, fun obs => ⟨s,?_⟩⟩
  have notLeft := mt (get (swap12 s)) (middle_incompatible obs).1
  have notRight := mt (get (swap23 s)) (middle_incompatible obs).2
  obtain ⟨ha,hb,hc⟩ := v.off s
  have ab := v.distinct a b ha hb s.1.1.1
  have ac := v.distinct a c ha hc s.1.1.2.1
  have bc := v.distinct b c hb hc s.1.1.2.2
  omega

variable {psi : Mode d → X → ℝ} (hd : 2 ≤ d) (h : stationaryBasis pi phi)
  (k : stationaryBasis pi psi)
  (vf : v.Fits pi phi S) (wf : w.Fits pi psi S) (same : ∀ x y, v.same x y ↔ w.same x y)
  (detect : ∀ i j l, S.detects pi phi i j l ↔ S.detects pi psi i j l)

include hd h k vf wf same detect

theorem same_visible (t : v.three a b c) : v.visible a b c ↔ w.visible a b c := by
  have t' : w.three a b c := by simpa only [three, ← same] using t
  exact (triple_test hd h (vf.1 a b c t)).symm.trans
    ((detect a b c).trans (triple_test hd k (wf.1 a b c t')))

theorem transfer_cycle (hc : v.cycle) : w.cycle := by
  obtain ⟨x,y,t⟩ := v.spanning
  exact ((same_visible hd h k vf wf same detect t).mp ⟨hc, .inr (.inr (v.equiv.refl _))⟩).1

theorem transfer_span (s : v.spans a b c z) : w.spans a b c z := by
  have four' : w.four a b c z := by simpa only [four, three, ← same] using s.1
  have na : ¬v.visible a b c := by
    obtain ⟨ha,hb,hc⟩ := v.off s
    exact fun e => e.2.elim ha (fun g => g.elim hb hc)
  have nw := mt (same_visible hd h k vf wf same detect s.1.1).mpr na
  have ab : v.three a b z := ⟨s.1.1.1, s.1.2.1, s.1.2.2.1⟩
  have yes := (same_visible hd h k vf wf same detect ab).mp ⟨s.2.1,.inr (.inr s.2.2)⟩
  refine ⟨four', yes.1, ?_⟩
  rcases yes.2 with a | b | p
  · exact (nw ⟨yes.1, .inl a⟩).elim
  · exact (nw ⟨yes.1, .inr (.inl b)⟩).elim
  · exact p

theorem transfer_order {i j : Mode d} (hi : i ≠ 0) (hj : j ≠ 0)
    (pair : S.pair phi i = S.pair psi j) (ord : v.ordered a b c z) : w.ordered a b c z := by
  have spans' := transfer_span hd h k vf wf same detect ord.1
  apply (middle_iff wf hj spans').mpr
  rw [← pair]
  exact (middle_iff vf hi ord.1).mp ord

theorem same_view {i j : Mode d} (hi : i ≠ 0) (hj : j ≠ 0)
    (pair : S.pair phi i = S.pair psi j) : v.Matches w := by
  have opp := fun x y => (same x y).symm
  have rev := fun x y z => (detect x y z).symm
  exact ⟨same, ⟨transfer_cycle hd h k vf wf same detect, transfer_cycle hd k h wf vf opp rev⟩,
    fun _ _ _ _ => ⟨transfer_order hd h k vf wf same detect hi hj pair,
      transfer_order hd k h wf vf opp rev hj hi pair.symm⟩⟩

end View

theorem View.common_median {v w : View Y} {S : Population X Y Ω}
    (hd : 2 ≤ d) (h : stationaryBasis pi phi) (vf : v.Fits pi phi S) (wf : w.Fits pi phi S)
    {a b c : Y} (t : v.three a b c) (s : w.three a b c) : v.Matches w := by
  obtain ⟨i,_,hi,_⟩ := distinct_modes hd
  refine same_view hd h h vf wf ?_ (fun _ _ _ => Iff.rfl) hi hi rfl
  intro x y
  exact (sectors_recovered hd h vf t x y).trans (sectors_recovered hd h wf s x y).symm

end GTRQuarnets
