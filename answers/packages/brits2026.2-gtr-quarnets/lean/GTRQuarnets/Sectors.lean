module

public import GTRQuarnets.View

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {X Y Ω : Type} [Fintype X] [Fintype Ω] {d : ℕ}
  {pi : X → ℝ} {phi : Mode d → X → ℝ}

namespace View

variable {v : View Y} {S : Population X Y Ω} {a b c e : Y}
  (hd : 2 ≤ d) (h : stationaryBasis pi phi) (fit : v.Fits pi phi S)

include hd h fit

theorem sector_permitted (x : Y) : S.permitted pi phi {y | v.same x y} := by
  intro i j k l hi hj hk hl ij kl
  have g := fit.2.1 i j k l ij kl ((v.near hi).1 hj)
    (fun e => hk ((v.near hi).2 e)) (fun e => hl ((v.near hi).2 e))
  exact (S.local_split hd h g).1

theorem mixed_sector {A : Set Y} (valid : S.permitted pi phi A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) (he : e ∉ A)
    (ab : ¬ v.same a b) (ce : ¬ v.same c e) : ¬ v.same a c := by
  intro ac
  have ac' : a ≠ c := fun eq => hc (eq ▸ ha)
  have be' : b ≠ e := fun eq => he (eq ▸ hb)
  have hm := fit.2.1 a c b e ac' be' ac ab (fun ae => ce ((v.near ac).1 ae))
  exact (S.local_split hd h hm).2.1 (valid a b c e ha hb hc he (v.neq ab) (v.neq ce)).1

theorem distinct_sectors {A : Set Y} (valid : S.permitted pi phi A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) (he : e ∉ A)
    (ab : ¬ v.same a b) (ce : ¬ v.same c e) : v.four a b c e := by
  have ba : ¬ v.same b a := fun g => ab (v.equiv.symm g)
  have ec : ¬ v.same e c := fun g => ce (v.equiv.symm g)
  exact ⟨⟨ab, mixed_sector hd h fit valid ha hb hc he ab ce,
    mixed_sector hd h fit valid hb ha hc he ba ce⟩,
    mixed_sector hd h fit valid ha hb he hc ab ec,
    mixed_sector hd h fit valid hb ha he hc ba ec, ce⟩

theorem pivot_obstruction {A : Set Y} (valid : S.permitted pi phi A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) (he : e ∉ A)
    (ab : ¬ v.same a b) (ce : ¬ v.same c e)
    (pivot : a = v.pivot ∨ c = v.pivot) : False := by
  have f := distinct_sectors hd h fit valid ha hb hc he ab ce
  obtain ⟨⟨_, ac, bc⟩, ae, be, _⟩ := f
  have active : v.cycle := by
    by_contra hp
    exact (v.ternary hp a b c e ab ac bc).elim ae (fun g => g.elim be ce)
  have E := valid a b c e ha hb hc he (v.neq ab) (v.neq ce)
  rcases pivot with rfl | rfl
  · have s : v.three c e v.pivot :=
      ⟨ce,fun g => ac (v.equiv.symm g),fun g => ae (v.equiv.symm g)⟩
    have t : v.three c e b :=
      ⟨ce,fun g => bc (v.equiv.symm g),fun g => be (v.equiv.symm g)⟩
    have miss : ¬ v.visible c e b := fun g =>
      g.2.elim s.2.1 (fun e => e.elim s.2.2 (fun k => ab (v.equiv.symm k)))
    have yes := (triple_test hd h (fit.1 _ _ _ s)).2 ⟨active,.inr (.inr (v.equiv.refl _))⟩
    exact miss ((triple_test hd h (fit.1 _ _ _ t)).1 (E.2.2.mp yes))
  · have s : v.three a b v.pivot := ⟨ab,ac,bc⟩
    have t : v.three a b e := ⟨ab,ae,be⟩
    have miss : ¬ v.visible a b e := fun g =>
      g.2.elim ac (fun f => f.elim bc (fun k => ce (v.equiv.symm k)))
    have yes := (triple_test hd h (fit.1 _ _ _ s)).2 ⟨active,.inr (.inr (v.equiv.refl _))⟩
    exact miss ((triple_test hd h (fit.1 _ _ _ t)).1 (E.2.1.mp yes))

theorem no_mixed_split {A : Set Y} (valid : S.permitted pi phi A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∉ A) (he : e ∉ A)
    (ab : ¬ v.same a b) (ce : ¬ v.same c e) : False := by
  by_cases hp : v.pivot ∈ A
  · rcases v.choose_pair ab v.pivot with pa | pb
    · exact pivot_obstruction hd h fit valid hp ha hc he pa ce (.inl rfl)
    · exact pivot_obstruction hd h fit valid hp hb hc he pb ce (.inl rfl)
  · rcases v.choose_pair ce v.pivot with pc | pe
    · exact pivot_obstruction hd h fit valid ha hb hp hc ab pc (.inr rfl)
    · exact pivot_obstruction hd h fit valid ha hb hp he ab pe (.inr rfl)

end View

theorem sectors_recovered (hd : 2 ≤ d) (h : stationaryBasis pi phi)
    {v : View Y} {S : Population X Y Ω} (fit : v.Fits pi phi S)
    {a b c : Y} (centre : v.three a b c) (x y : Y) :
    v.same x y ↔ S.together pi phi a b c x y := by
  constructor
  · intro xy
    refine ⟨{s | v.same x s}, View.sector_permitted hd h fit x, v.equiv.refl _, xy, ?_⟩
    change (¬ v.same x a ∧ ¬ v.same x b) ∨ (¬ v.same x a ∧ ¬ v.same x c) ∨
      (¬ v.same x b ∧ ¬ v.same x c)
    by_cases ha : v.same x a
    · exact .inr (.inr ⟨fun hb => centre.1 ((v.near ha).1 hb),
        fun hc => centre.2.1 ((v.near ha).1 hc)⟩)
    rcases v.choose_pair centre.2.2 x with hb | hc
    · exact .inl ⟨ha,hb⟩
    · exact .inr (.inl ⟨ha,hc⟩)
  · rintro ⟨A,valid,hx,hy,out⟩
    by_contra xy
    rcases out with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨hb,hc⟩
    · exact View.no_mixed_split hd h fit valid hx hy ha hb xy centre.1
    · exact View.no_mixed_split hd h fit valid hx hy ha hc xy centre.2.1
    · exact View.no_mixed_split hd h fit valid hx hy hb hc xy centre.2.2

end GTRQuarnets
