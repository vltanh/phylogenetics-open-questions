module

public import StrictSupernetwork.OrderDefs
public import StrictSupernetwork.Internal

@[expose] public section

namespace StrictSupernetwork

variable {α : Type*} [DecidableEq α] {U : Finset α}
  {s : List (Split α)} {P : List (InputTree α)}

theorem frozen (U : Finset α) (s : List (Split α)) (ms : List (Move α))
    (w : Within U s) (h : ValidTrace s ms)
    (f : ∀ p ∈ s, Internal p → FullOn U p) :
    ∀ p, Internal p → (Contains (runTrace s ms) p ↔ Contains s p) := by
  induction ms generalizing s with
  | nil => exact fun _ _ => Iff.rfl
  | cons m ms ih =>
    obtain ⟨hm,hms⟩ := h
    have fa (p : Split α) (hp : Contains s p) (i : Internal p) : FullOn U p := by
      obtain ⟨q,hq,he⟩ := hp
      exact he.dom.trans (f q hq (he.internal.mp i))
    rcases hm.internal with ⟨ip,iq⟩|e
    · have fp := fa _ hm.present.1 ip
      have fq := fa _ hm.present.2 iq
      obtain ⟨_,_,_,_,hz,h1,h2,hch⟩ := hm.rule
      rw [full_first_persists U _ _ fp fq.subset hz] at h1
      rw [full_second_persists U _ _ fp.subset fq hz] at h2
      exact False.elim (hch.elim (fun e => e h1) (fun e => e h2))
    · have fn (p : Split α) (hp : p ∈ applyMove s m) (i : Internal p) : FullOn U p :=
        fa p ((e p i).mp ⟨p,hp,same_refl _⟩) i
      intro p i
      exact (ih _ (hm.bounded w) hms fn p i).trans (e p i)

theorem initial_agree (P : List (InputTree α)) (s t : List (Split α)) (h : InitialEncoding P s)
    (k : InitialEncoding P t) (p : Split α) (a : Contains s p) : Contains t p := by
  obtain ⟨q,hq,he⟩ := a
  obtain ⟨T,hT,u,hu,hqu⟩ := h.1 q hq
  exact Contains.change (k.2 T hT u hu) (he.trans hqu).symm

theorem enabled {p q : Split α} (hp : Contains s p) (hq : Contains s q)
    (ne : ¬SameSplit p q) (vp : ValidSplit p) (vq : ValidSplit q)
    (va : ValidSplit (zFirst p q)) (vb : ValidSplit (zSecond p q)) (hz : RawZ p q)
    (ch : ¬SameSplit (zFirst p q) p ∨ ¬SameSplit (zSecond p q) q) : ¬ AtRest s := by
  obtain ⟨i,hi,he⟩ := hp.index
  obtain ⟨j,hj,hf⟩ := hq.index
  have hn : i ≠ j := by
    intro h
    subst j
    exact ne (he.symm.trans hf)
  intro rest
  apply rest ⟨i,j,p,q,zFirst p q,zSecond p q⟩
  refine ⟨hi,hj,hn,?_,?_,vp,vq,va,vb,hz,same_refl _,same_refl _,ch⟩
  · dsimp only
    rw [List.getD_eq_getElem _ _ hi]
    exact he
  · dsimp only
    rw [List.getD_eq_getElem _ _ hj]
    exact hf

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

set_option synthInstance.maxSize 2048 in
theorem internal_choices :
    (∀ p ∈ initial, Internal p → p ∈ coreQuartets ∧ flip p ∈ coreQuartets) ∧
    (∀ p ∈ coreQuartets, ∀ q ∈ coreQuartets, RawZ p q →
      SameSplit (zFirst p q) firstTarget ∨ SameSplit (zFirst p q) secondTarget ∨
      SameSplit (zSecond p q) firstTarget ∨ SameSplit (zSecond p q) secondTarget) := by
  decide +kernel

theorem two_full : FullOn «universe» firstTarget ∧ FullOn «universe» secondTarget ∧
    Internal firstTarget ∧ Internal secondTarget := by decide +kernel

theorem inevitable (s : List (Split Taxon)) (ms : List (Move Taxon))
    (h : ValidTrace s ms) (w : Within «universe» s)
    (k : ∀ p, Internal p → (Contains s p ↔ Contains initial p))
    (a : AtRest (runTrace s ms)) :
    Contains (runTrace s ms) firstTarget ∨ Contains (runTrace s ms) secondTarget := by
  induction ms generalizing s with
  | nil =>
    have l : Contains s (splitOf [0,3] [1,2]) := (k _ (by decide +kernel)).mpr (by decide +kernel)
    have r : Contains s (splitOf [0,1] [2,4]) := (k _ (by decide +kernel)).mpr (by decide +kernel)
    exact False.elim (enabled l r (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) a)
  | cons m ms ih =>
    obtain ⟨hm,hms⟩ := h
    rcases hm.internal with ⟨ip,iq⟩|e
    · have mem (p : Split Taxon) (i : Internal p) (hp : Contains s p) : p ∈ coreQuartets := by
        obtain ⟨u,hu,he⟩ := (k p i).mp hp
        have pair := internal_choices.1 u hu (he.internal.mp i)
        rcases he with rfl|rfl
        · exact pair.1
        · exact pair.2
      have step := internal_choices.2 m.p (mem _ ip hm.present.1) m.q (mem _ iq hm.present.2)
        hm.rule.2.2.2.2.1
      have keep := (trace_persistence _ _ _ (hm.bounded w) hms).2
      rcases step with e|e|e|e
      · exact .inl (keep _ (hm.outcomes.1.change e) two_full.1)
      · exact .inr (keep _ (hm.outcomes.1.change e) two_full.2.1)
      · exact .inl (keep _ (hm.outcomes.2.change e) two_full.1)
      · exact .inr (keep _ (hm.outcomes.2.change e) two_full.2.1)
    · exact ih _ hms (hm.bounded w) (fun p i => (e p i).trans (k p i)) a

theorem quartet_profile : ValidProfile «universe» profile :=
  fun t ht => ⟨(input_trees_valid.1 t ht).1,Finset.subset_univ _⟩

theorem terminal_choice (s : List (Split Taxon)) (ms : List (Move Taxon))
    (hs : InitialEncoding profile s) (h : ValidTrace s ms) (a : AtRest (runTrace s ms)) :
    StrictOccurs «universe» profile (runTrace s ms) firstTarget ∨
    StrictOccurs «universe» profile (runTrace s ms) secondTarget := by
  have e := input_trees_valid.2.1
  have core (p : Split Taxon) (_ : Internal p) : Contains s p ↔ Contains initial p :=
    ⟨initial_agree _ _ _ hs e p,initial_agree _ _ _ e hs p⟩
  rcases inevitable s ms h (initial_within quartet_profile hs) core a with
    ⟨q,hq,hp⟩|⟨q,hq,hp⟩
  · exact .inl ⟨.inl ⟨q,hq,hp.dom.symm.trans two_full.1,hp⟩,strict_counterexample.1.2⟩
  · exact .inr ⟨.inl ⟨q,hq,hp.dom.symm.trans two_full.2.1,hp⟩,strict_counterexample.2.1.2⟩

theorem classify_unanimous (p : Split Taxon) (vp : ValidSplit p) (fp : FullOn «universe» p)
    (u : Unanimous profile p) (i : Internal p) :
    SameSplit p firstTarget ∨ SameSplit p secondTarget := by
  have tbl : ∀ q ∈ orientedCuts, Unanimous profile q → Internal q →
      SameSplit q firstTarget ∨ SameSplit q secondTarget := by decide +kernel
  apply tbl _ _ u i
  refine Finset.mem_image.mpr ⟨p.1, Finset.mem_powerset.mpr (Finset.subset_univ _),
    Prod.ext rfl ?_⟩
  change «universe» \ p.1 = p.2
  rw [← fp]
  exact Finset.union_sdiff_cancel_left vp.2.2

theorem profile_outputs (s : List (Split Taxon)) (ms : List (Move Taxon))
    (hs : InitialEncoding profile s) (h : ValidTrace s ms) (p : Split Taxon)
    (i : Internal p) :
    StrictOccurs «universe» profile (runTrace s ms) p ↔
      (SameSplit p firstTarget ∧ Contains (runTrace s ms) firstTarget) ∨
      (SameSplit p secondTarget ∧ Contains (runTrace s ms) secondTarget) := by
  constructor
  · intro hp
    obtain ⟨a,b⟩ := internal_output hp.1 i
    have v := (a.bounds (trace_persistence _ _ _ (initial_within quartet_profile hs) h).1).1
    rcases classify_unanimous p v b hp.2 i with e|e
    · exact .inl ⟨e,a.change e⟩
    · exact .inr ⟨e,a.change e⟩
  · rintro (⟨e,⟨q,hq,he⟩⟩|⟨e,⟨q,hq,he⟩⟩)
    · refine ⟨.inl ⟨q,hq,he.dom.symm.trans two_full.1,e.trans he⟩,?_⟩
      rcases e with rfl|rfl <;> decide +kernel
    · refine ⟨.inl ⟨q,hq,he.dom.symm.trans two_full.2.1,e.trans he⟩,?_⟩
      rcases e with rfl|rfl <;> decide +kernel


theorem single_order (pre : List (Move Taxon)) (p q : Split Taxon)
    (vp : ValidTrace initial pre)
    (h : ∀ x ∈ runTrace initial pre, Internal x → FullOn «universe» x)
    (hp : Contains (runTrace initial pre) p) (hq : ¬ Contains (runTrace initial pre) q)
    (fp : FullOn «universe» p) (u : Unanimous profile p) (i : Internal q) :
    ∃ ms, ValidTrace initial ms ∧ AtRest (runTrace initial ms) ∧
      singleChoice (runTrace initial ms) p q := by
  have w := (trace_persistence _ _ _ (initial_within quartet_profile input_trees_valid.2.1) vp).1
  obtain ⟨rest,vr,ha,_⟩ := finish_after _ _ w
  obtain ⟨he,hv⟩ := trace_append initial pre rest
  refine ⟨pre ++ rest,hv.mpr ⟨vp,vr⟩,?_⟩
  rw [he]
  obtain ⟨x,hx,e⟩ := (trace_persistence _ _ _ w vr).2 _ hp fp
  refine ⟨ha,⟨.inl ⟨x,hx,e.dom.symm.trans fp,e⟩,u⟩,?_⟩
  intro bad
  exact hq ((frozen _ _ _ w vr h q i).mp (internal_output bad.1 i).1)

theorem all_choices :
    (∃ ms, ValidTrace initial ms ∧ AtRest (runTrace initial ms) ∧
      singleChoice (runTrace initial ms) firstTarget secondTarget) ∧
    (∃ ms, ValidTrace initial ms ∧ AtRest (runTrace initial ms) ∧
      singleChoice (runTrace initial ms) secondTarget firstTarget) ∧
    ValidTrace initial witnessTrace ∧ AtRest terminal ∧ runTrace initial witnessTrace = terminal ∧
      StrictOccurs «universe» profile terminal firstTarget ∧
      StrictOccurs «universe» profile terminal secondTarget := by
  refine ⟨single_order prefixP _ _ ?_ ?_ ?_ ?_ two_full.1 strict_counterexample.1.2 two_full.2.2.2,
    single_order prefixQ _ _ ?_ ?_ ?_ ?_ two_full.2.1 strict_counterexample.2.1.2 two_full.2.2.1,
    source_algorithm_trace.1, stationary_full _ _ source_algorithm_trace.2.2.2,
    source_algorithm_trace.2.2.1, strict_counterexample.1,strict_counterexample.2.1⟩ <;>
    decide +kernel

theorem universal_pendants (s : List (Split Taxon)) :
    ∀ x : Taxon, StrictOccurs «universe» profile s ({x},«universe».erase x) ∧
      StrictOccurs «universe» profile s («universe».erase x,{x}) := by
  have support : ∀ x : Taxon, Unanimous profile ({x},«universe».erase x) ∧
      Unanimous profile («universe».erase x,{x}) := by decide +kernel
  intro x
  have h : ({x},«universe».erase x) ∈ pendantSplits «universe» :=
    Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  exact ⟨⟨.inr ⟨_,h,same_refl _⟩,(support x).1⟩,
    ⟨.inr ⟨_,h,.inr rfl⟩,(support x).2⟩⟩

end StrictSupernetwork
