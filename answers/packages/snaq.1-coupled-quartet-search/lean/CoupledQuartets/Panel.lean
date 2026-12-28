module

public import CoupledQuartets.Joint

@[expose] public section

noncomputable section

namespace CoupledQuartets


open Filter Topology

theorem identify_maximizers {q : ℕ} {T : Type} (I : T → Set (CFTable q))
    (compact : ∀ t, IsCompact (I t)) (present : ∀ t, (I t).Nonempty) (c : Counts q) (t : T) :
    t ∈ maximizers I c ↔ ∃ p ∈ optimal I c, t ∈ signature I p := by
  constructor
  · intro h
    obtain ⟨p,hp,e,_⟩ := profile_attained (I t) (compact t) (present t) c
    refine ⟨p,⟨⟨t,hp⟩,?_⟩,hp⟩
    intro u b hb
    obtain ⟨_,_,f,hbest⟩ := profile_attained (I u) (compact u) (present u) c
    exact (hbest b hb).trans (f.le.trans ((h u).trans e.ge))
  · rintro ⟨p,⟨_,hp⟩,ht⟩ u
    obtain ⟨b,hb,e,_⟩ := profile_attained (I u) (compact u) (present u) c
    obtain ⟨_,_,f,hbest⟩ := profile_attained (I t) (compact t) (present t) c
    exact e.ge.trans ((hp u b hb).trans ((hbest p ht).trans f.le))

theorem winner_exists {q : ℕ} {T : Type} [Fintype T] [Nonempty T]
    (I : T → Set (CFTable q))
    (compact : ∀ t, IsCompact (I t)) (present : ∀ t, (I t).Nonempty) (c : Counts q) :
    (maximizers I c).Nonempty ∧ (optimal I c).Nonempty := by
  obtain ⟨t,_,hbest⟩ := Finset.exists_max_image Finset.univ
    (fun t => profile (I t) c) Finset.univ_nonempty
  have win : t ∈ maximizers I c := fun u => hbest u (Finset.mem_univ _)
  obtain ⟨p,hp,_⟩ := (identify_maximizers I compact present c t).mp win
  exact ⟨⟨t,win⟩,⟨p,hp⟩⟩

theorem panel_selection {q : ℕ} {T : Type} [Fintype T] (I : T → Set (CFTable q))
    (compact : ∀ t, IsCompact (I t)) (present : ∀ t, (I t).Nonempty)
    (good : ∀ t b, b ∈ I t → isCF b) (p : CFTable q) (trueModel : T) (hp : p ∈ I trueModel)
    (c : ℕ → Counts q) (totals : ∀ n, rowTotal (c n) n)
    (support : ∀ n k i, p k i = 0 → c n k i = 0)
    (converges : ∀ k i, Tendsto (fun n : ℕ => (c n k i:ℝ) / n) atTop (𝓝 (p k i))) :
    ∀ᶠ n in atTop, maximizers I (c n) ⊆ signature I p := by
  suffices ∀ᶠ n in atTop, ∀ t, t ∈ maximizers I (c n) → p ∈ I t from
    this.mono fun _ hn t => hn t
  refine eventually_all.mpr fun t => ?_
  by_cases h : p ∈ I t
  · exact Eventually.of_forall fun _ _ => h
  have lose := empirical_selection p (I t) (good trueModel p hp) (compact t) (present t)
    (good t) h c totals support converges
  apply lose.mono
  intro n hn win
  obtain ⟨_,_,eq,best⟩ :=
    profile_attained (I trueModel) (compact trueModel) (present trueModel) (c n)
  exact (hn.not_ge ((best p hp).trans (eq.le.trans (win trueModel)))).elim

end CoupledQuartets
