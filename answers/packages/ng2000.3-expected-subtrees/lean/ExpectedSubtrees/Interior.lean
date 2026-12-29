module

public import ExpectedSubtrees.QueryIdentity

@[expose] public section

namespace ExpectedSubtrees

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem canonical_guard {m : Nat} (bits : Fin m → Bool) (i : Fin m) (x : Label m)
    (hx : ¬ (trueTree i).Mem x) :
    (canonical bits).Displays (guarded i x) ↔ (canonical bits).Displays (trueTree i) := by
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  refine ⟨fun h => h.1, fun hd => ⟨hd, canonical_full bits x, ?_, ?_⟩⟩
  · intro a b c ha hb hc hab
    change c = x at hc
    subst c
    obtain ⟨p,rfl⟩ := (mem_trueTree i a).mp ha
    obtain ⟨q,rfl⟩ := (mem_trueTree i b).mp hb
    have hne : p ≠ q := fun h => hab (congrArg (lab i) h)
    cases x with
    | none => exact canonical_anchor_trip bits i p q hne
    | some z =>
      have hij : i ≠ z.1 := by
        intro he
        apply hx
        exact (mem_trueTree i _).mpr ⟨z.2, by rw [he]; rfl⟩
      exact canonical_separated bits i z.1 hij p q z.2 hne
  · intro a b c ha hb _ hab
    exact (hab (Eq.trans (show a = x from ha) (show b = x from hb).symm)).elim

theorem interior_guard {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (xs : Atoms K (TargetTree n)) (hl : InteriorLift E a xs)
    (i : Fin (3*n+1)) (p : K) (h : Query E a (trueTree i) p) (hp : p ≠ 1)
    (x : Label (3*n+1)) (hx : ¬ (trueTree i).Mem x) :
    AlmostSure xs (fun T => T.Displays (trueTree i) → T.Displays (guarded i x)) := by
  apply event_inclusion_of_equal_mass xs hl.1.1
  rw [hl.2.2 _ _ (.keep _ _ h hp), ← hl.2.2 _ _ (.guard _ _ _ h hp hx)]
  apply mass_congr
  intro z _
  exact ⟨fun pair => pair.2, fun hg => ⟨hg.1, hg⟩⟩

theorem interior_pair_mass {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (xs : Atoms K (TargetTree n)) (hl : InteriorLift E a xs)
    (i j : Fin (3*n+1)) (hij : i ≠ j)
    (p q : K) (hi : Query E a (trueTree i) p) (hj : Query E a (trueTree j) q)
    (hp : p ≠ 1) (hq : q ≠ 1) :
    mass xs (fun T => truth T i ∧ truth T j) =
      mass xs (fun T => T.Displays (pairTree i j)) := by
  apply mass_congr_ae xs hl.1.1
  intro z hz hw
  change (_ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
  rw [← display_single, ← display_single]
  refine ⟨?_, fun h => ⟨h.1,h.2.1⟩⟩
  rintro ⟨si,sj⟩
  refine ⟨si,sj,?_,?_⟩
  · intro u v w hu hv hw' huv
    obtain ⟨r,rfl⟩ := (mem_trueTree j _).mp hw'
    have hx : ¬ (trueTree i).Mem (lab j r) := by simp [lab,hij.symm]
    exact (interior_guard E a xs hl i p hi hp _ hx z hz hw si).2.2.1 u v _ hu hv rfl huv
  · intro u v w hu hv hw' huv
    obtain ⟨r,rfl⟩ := (mem_trueTree i _).mp hw'
    have hx : ¬ (trueTree j).Mem (lab i r) := by simp [lab,hij]
    exact (interior_guard E a xs hl j q hj hq _ hx z hz hw sj).2.2.1 u v _ hu hv rfl huv

theorem interior_reduction {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (∃ xs : Atoms K (TargetTree n), InteriorLift E a xs) ↔ ThreeColorable E := by
  have hb : beta a < 1 := by unfold beta; linarith
  constructor
  · rintro ⟨xs,hl⟩
    apply gate_marginals_colorable xs hl.1 E a ha1
      (fun T => truth T (gateIndex n)) (fun T v c => truth T (variableIndex v c))
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [display_single] using hl.2.2 _ _ (.keep _ _ .gate ha1.ne)
    · intro v c
      simpa only [display_single] using hl.2.2 _ _ (.keep _ _ (.single v c) hb.ne)
    · intro v c
      rw [interior_pair_mass E a xs hl _ _ (Ne.symm (variable_ne_gate v c))
        _ _ .gate (.single v c) ha1.ne hb.ne]
      exact hl.2.2 _ _ (.keep _ _ (.gatePair v c) ha1.ne)
    · intro v c d hcd
      have hij : variableIndex v c ≠ variableIndex v d :=
        fun h => hcd (variableIndex_injective v v c d h).2
      rw [interior_pair_mass E a xs hl _ _ hij _ _ (.single v c) (.single v d) hb.ne hb.ne]
      exact hl.2.2 _ _ (.keep _ _ (.vertexPair v c d hcd) ha1.ne)
    · intro u v huv c
      have hij : variableIndex u c ≠ variableIndex v c := by
        intro he
        have he' := (variableIndex_injective u v c c he).1
        subst v
        exact hloop u huv
      rw [interior_pair_mass E a xs hl _ _ hij _ _ (.single u c) (.single v c) hb.ne hb.ne]
      exact hl.2.2 _ _ (.keep _ _ (.edgePair u v huv c) ha1.ne)
  · rintro ⟨color,hc⟩
    have h := coloring_lift E a ha0 ha1.le color hc
    refine ⟨witnessLaw a color,h.1,h.2.1,?_⟩
    intro q p hq
    cases hq with
    | keep q p hq _ => exact h.2.2 q p hq
    | guard i p x hq _ hx =>
      rw [← h.2.2 _ _ hq]
      apply mass_congr
      intro z hz
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
      exact canonical_guard _ i x hx

theorem interior_promises {n : Nat} (E : Fin n → Fin n → Prop)
    (hloop : ∀ v, ¬ E v v) (a : K) (ha1 : a < 1)
    (q : TargetTree n) (p : K) (hq : InteriorQuery E a q p) :
    a ≤ p ∧ p < 1 ∧ (p = a ∨ p = beta a) ∧ q.Unique ∧
    (q.leafCount = 3 ∨ q.leafCount = 4 ∨ q.leafCount = 6) ∧ (allTrueTree n).Displays q := by
  have values : ∀ t : TargetTree n, Query E a t p → p ≠ 1 →
      a ≤ p ∧ p < 1 ∧ (p = a ∨ p = beta a) := by
    intro t h hp
    rcases query_three_probabilities E a t p h with he | he | he
    · exact ⟨he.ge, he.symm ▸ ha1, .inl he⟩
    · have hb : beta a < 1 := by unfold beta; linarith
      exact ⟨(beta_bounds a ha1.le).1.trans he.ge, he.symm ▸ hb, .inr he⟩
    · exact (hp he).elim
  cases hq with
  | keep q p hq hp =>
    obtain ⟨h1,h2,h3⟩ := values q hq hp
    refine ⟨h1,h2,h3,query_unique E hloop a q p hq,?_,queries_jointly_compatible E hloop a q p hq⟩
    exact (query_small E a q p hq).imp_right Or.inr
  | guard i p x hq hp hx =>
    obtain ⟨h1,h2,h3⟩ := values _ hq hp
    refine ⟨h1,h2,h3,?_,.inr (.inl rfl),?_⟩
    · refine ⟨query_unique E hloop a _ p hq, trivial, ?_⟩
      intro u hu he
      exact hx ((show u = x from he) ▸ hu)
    · exact (canonical_guard _ i x hx).mpr (queries_jointly_compatible E hloop a _ p hq)

theorem interior_active {n : Nat} (E : Fin n → Fin n → Prop) (a : K) (ha : a < 1)
    (x : Label (3*n+1)) : ∃ q p, InteriorQuery E a q p ∧ q.Mem x := by
  cases x with
  | none =>
    exact ⟨guarded (gateIndex n) none,a,.guard _ _ _ .gate ha.ne (by simp [lab]),.inr rfl⟩
  | some ip =>
    obtain ⟨i,p⟩ := ip
    rcases index_cases i with hi | ⟨v,c,hi⟩
    · subst i
      exact ⟨trueTree (gateIndex n),a,.keep _ _ .gate ha.ne,(mem_trueTree _ _).mpr ⟨p,rfl⟩⟩
    · subst i
      have hb : beta a < 1 := by unfold beta; linarith
      exact ⟨trueTree (variableIndex v c),beta a,.keep _ _ (.single v c) hb.ne,
        (mem_trueTree _ _).mpr ⟨p,rfl⟩⟩

theorem guarded_same {m : Nat} (i j : Fin m) (x y : Label m)
    (h : BTree.Same (guarded i x) (guarded j y)) : BTree.Same (trueTree i) (trueTree j) := by
  cases h with
  | fork hl _ => exact hl
  | swap hl _ =>
    have bad := hl.leafCount
    simp [trueTree,BTree.leafCount] at bad

omit [IsStrictOrderedRing K] in
theorem interior_unordered {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (q s : TargetTree n) (p r : K) (hp : InteriorQuery E a q p) (hr : InteriorQuery E a s r)
    (he : BTree.Same q s) : p = r := by
  cases hp with
  | keep q p hq _ =>
    cases hr with
    | keep s r hs _ => exact query_values_same E a _ _ p r hq hs he
    | guard i r x _ _ _ =>
      have h : q.leafCount = 4 := he.leafCount
      rcases query_small E a q p hq with h3 | h6 <;> omega
  | guard i p x hq _ _ =>
    cases hr with
    | keep s r hs _ =>
      have h : s.leafCount = 4 := he.leafCount.symm
      rcases query_small E a s r hs with h3 | h6 <;> omega
    | guard j r y hs _ _ => exact query_values_same E a _ _ p r hq hs (guarded_same _ _ _ _ he)

end ExpectedSubtrees
