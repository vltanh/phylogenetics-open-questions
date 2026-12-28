module

public import MinimalParents.Defs

@[expose] public noncomputable section

namespace MinimalParents

open scoped Classical BigOperators

theorem privateCriterion {n s : ℕ} (a : Taxon n) (p : Inputs n s) (t : System n) :
    minimal a p t ↔ topology a t ∧ displays p t ∧ ∀ c ∈ t, ∃ j, sole p t c j := by
  constructor
  · rintro ⟨ht, hdisplay, hminimal⟩
    refine ⟨ht, hdisplay, ?_⟩
    intro c hc
    have hfailure := hminimal (t.erase c) (Finset.erase_ssubset hc)
    change ¬ (∀ j, ∃ d ∈ t.erase c, extendsSplit d (p j)) at hfailure
    push Not at hfailure
    obtain ⟨j, hmissing⟩ := hfailure
    have unique : ∀ d ∈ t, extendsSplit d (p j) → c = d := by
      intro d hd hmatch
      by_contra hne
      exact hmissing d (Finset.mem_erase.mpr ⟨Ne.symm hne, hd⟩) hmatch
    obtain ⟨d, hd, hmatch⟩ := hdisplay j
    exact ⟨j, by rwa [unique d hd hmatch], unique⟩
  · rintro ⟨ht, hdisplay, hprivate⟩
    refine ⟨ht, hdisplay, ?_⟩
    intro u hu hsubdisplay
    obtain ⟨c, hct, hcu⟩ := Finset.exists_of_ssubset hu
    obtain ⟨j, _, hsole⟩ := hprivate c hct
    obtain ⟨d, hdu, hmatch⟩ := hsubdisplay j
    apply hcu
    rwa [hsole d (hu.1 hdu) hmatch]

theorem edgeBound {n s : ℕ} (a : Taxon n) (p : Inputs n s) (t : System n)
    (h : minimal a p t) : t.card ≤ s := by
  have hprivate := ((privateCriterion a p t).1 h).2.2
  have hexists : ∀ c : ↑t, ∃ j, sole p t c.1 j := fun c => hprivate c.1 c.2
  choose selected hselected using hexists
  have hinjective : Function.Injective selected := by
    intro c d hsame
    apply Subtype.ext
    have hmatch := (hselected d).1
    rw [← hsame] at hmatch
    exact (hselected c).2 d.1 d.2 hmatch
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective selected hinjective

theorem oneSplit_minimal_iff {n : ℕ} (a : Taxon n) (A B : Side n) (t : System n)
    (ha : a ∈ A) (hdis : Disjoint A B) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    minimal a (fun _ : Fin 1 => (A, B)) t ↔
      ∃ free : Side n, free ⊆ Finset.univ \ (A ∪ B) ∧ t = {B ∪ free} := by
  constructor
  · intro hm
    have hone := edgeBound a _ t hm
    obtain ⟨c, hc, hmatch⟩ := hm.2.1 0
    have htc : t = {c} := by
      ext d
      simp only [Finset.mem_singleton]
      exact ⟨fun hd => Finset.card_le_one.mp hone d hd c hc, fun h => h.symm ▸ hc⟩
    have hna := (hm.1.1 c hc).1
    have hreverse : B ⊆ c ∧ Disjoint A c := hmatch.resolve_left fun h => hna (h.1 ha)
    refine ⟨c \ B, ?_, htc.trans (by rw [Finset.union_sdiff_of_subset hreverse.1])⟩
    intro x hx
    obtain ⟨hxc, hxB⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      (Finset.mem_union.mp h).elim (fun hxA => Finset.disjoint_left.mp hreverse.2 hxA hxc) hxB⟩
  · rintro ⟨free, hfree, rfl⟩
    have hAc : Disjoint A (B ∪ free) := by
      apply Finset.disjoint_left.mpr
      intro x hxA hx
      rcases Finset.mem_union.mp hx with hxB | hxfree
      · exact Finset.disjoint_left.mp hdis hxA hxB
      · exact (Finset.mem_sdiff.mp (hfree hxfree)).2 (Finset.mem_union_left _ hxA)
    have hBc : B ⊆ B ∪ free := Finset.subset_union_left
    have hAother : A ⊆ Finset.univ \ (B ∪ free) := fun _ hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hAc hx⟩
    have hmatch : extendsSplit (B ∪ free) (A, B) := Or.inr ⟨hBc, hAc⟩
    apply (privateCriterion a _ _).2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      exact ⟨Finset.disjoint_left.mp hAc ha, hB.trans (Finset.card_le_card hBc),
        hA.trans (Finset.card_le_card hAother)⟩
    · intro c hc d hd
      rw [Finset.mem_singleton.mp hc, Finset.mem_singleton.mp hd]
      exact Or.inl (fun _ hx => hx)
    · intro j
      exact ⟨B ∪ free, Finset.mem_singleton_self _, hmatch⟩
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      exact ⟨0, hmatch, fun d hd _ => (Finset.mem_singleton.mp hd).symm⟩

theorem oneSplit_count {n : ℕ} (a : Taxon n) (A B : Side n)
    (ha : a ∈ A) (hdis : Disjoint A B) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    (Finset.univ.filter (fun t : System n => minimal a (fun _ : Fin 1 => (A, B)) t)).card =
      2 ^ (Finset.univ \ (A ∪ B)).card := by
  let free : Side n := Finset.univ \ (A ∪ B)
  let attach : Side n → System n := fun u => {B ∪ u}
  have himage : free.powerset.image attach =
      Finset.univ.filter (fun t : System n => minimal a (fun _ : Fin 1 => (A, B)) t) := by
    ext t
    simp [attach, free, eq_comm, oneSplit_minimal_iff a A B t ha hdis hA hB]
  have hinj : Set.InjOn attach (free.powerset : Set (Side n)) := by
    intro u hu v hv h
    have heq : B ∪ u = B ∪ v := Finset.singleton_injective h
    have removeB (z : Side n) (hz : z ∈ free.powerset) : (B ∪ z) \ B = z := by
      ext x
      have hzb : x ∈ z → x ∉ B := fun h =>
        fun hb => (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hz) h)).2 (Finset.mem_union_right _ hb)
      simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn, fun h => ⟨Or.inr h, hzb h⟩⟩
    rw [← removeB u hu, ← removeB v hv, heq]
  rw [← himage, Finset.card_image_of_injOn hinj, Finset.card_powerset]

theorem acceptedLists_iff {n s : ℕ} (a : Taxon n) (p : Inputs n s) (g : Frame s)
    (taxa : List (Taxon n)) (h : HullState s) (choices : List (Vertex s)) :
    choices ∈ acceptedLists a p g taxa h ↔ acceptedTrace a p g taxa h choices := by
  induction taxa generalizing h choices with
  | nil =>
    cases choices <;> by_cases hc : ∀ j, h j = (.done, .done) <;>
      simp [acceptedLists, acceptedTrace, hc]
  | cons x xs ih =>
    rw [acceptedLists, Finset.mem_biUnion]
    constructor
    · rintro ⟨loc, _, hloc⟩
      by_cases hok : allowed a p g x loc
      · rw [ite_eq_left hok, Finset.mem_image] at hloc
        obtain ⟨tail, htail, rfl⟩ := hloc
        exact ⟨hok, (ih _ _).mp htail⟩
      · simp [hok] at hloc
    · intro htrace
      cases choices with
      | nil => exact htrace.elim
      | cons loc tail =>
        obtain ⟨hok, htail⟩ := htrace
        exact ⟨loc, hok.1, by
          rw [ite_eq_left hok, Finset.mem_image]
          exact ⟨tail, (ih _ _).mpr htail, rfl⟩⟩

theorem completions_card {n s : ℕ} (a : Taxon n) (p : Inputs n s) (g : Frame s)
    (taxa : List (Taxon n)) (h : HullState s) :
    completions a p g taxa h = (acceptedLists a p g taxa h).card := by
  induction taxa generalizing h with
  | nil => by_cases hc : ∀ j, h j = (.done, .done) <;> simp [completions, acceptedLists, hc]
  | cons x xs ih =>
    rw [completions, acceptedLists, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro loc _
      by_cases hok : allowed a p g x loc
      · rw [ite_eq_left hok, ite_eq_left hok, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
        exact ih _
      · simp [hok]
    · intro loc _ other _ hne
      apply Finset.disjoint_left.mpr
      intro path hl ho
      by_cases hlo : allowed a p g x loc
      · by_cases hoth : allowed a p g x other
        · simp only [ite_eq_left hlo, Finset.mem_image] at hl
          simp only [ite_eq_left hoth, Finset.mem_image] at ho
          obtain ⟨l, _, hl⟩ := hl
          obtain ⟨r, _, hr⟩ := ho
          exact hne ((List.cons.inj (hl.trans hr.symm)).1)
        · simp [hoth] at ho
      · simp [hlo] at hl

theorem frame_trace_sum {n s : ℕ} (a : Taxon n) (p : Inputs n s) :
    countParents a p = ∑ g : Frame s, if goodFrame g then
      (acceptedLists a p g (List.ofFn id) (fun _ => (.empty, .empty))).card else 0 := by
  unfold countParents
  apply Finset.sum_congr rfl
  intro g _
  rw [completions_card]

private theorem hull_end_agrees {n s : ℕ} (e : Encoding n s) (c tip : Vertex s)
    (side : Side n) (hc : c ∈ edgeSet e.1) (hit : hullHit e.1 e.2 side tip)
    {q : Prop} (uniform : ∀ x ∈ side, below e.1 c (e.2 x) ↔ q) :
    below e.1 c tip ↔ q := by
  obtain ⟨x, hx, y, hy, path⟩ := hit
  have hn : ¬ cuts e.1 c (e.2 x) (e.2 y) := fun h =>
    h ((uniform x hx).trans (uniform y hy).symm)
  have hs : below e.1 c (e.2 x) ↔ below e.1 c tip := not_not.mp (path c hc hn)
  exact hs.symm.trans (uniform x hx)

theorem accepted_edge_extends_iff {n s : ℕ} (a : Taxon n) (p : Inputs n s)
    (e : Encoding n s) (h : accepted a p e) (j : Fin s) (c : Vertex s)
    (hc : c ∈ edgeSet e.1) :
    extendsSplit (splitSide e c) (p j) ↔
      c ∈ pathEdges e.1 (e.1.ends j).1 (e.1.ends j).2 := by
  let u := (e.1.ends j).1
  let v := (e.1.ends j).2
  have hm (x : Taxon n) : x ∈ splitSide e c ↔ below e.1 c (e.2 x) := by
    simp [splitSide]
  have hcut_swap : cuts e.1 c v u ↔ cuts e.1 c u v := by
    unfold cuts
    exact not_congr ⟨Iff.symm, Iff.symm⟩
  constructor
  · intro hmatch
    have go (sideA sideB : Side n) (tipA tipB : Vertex s)
        (hitA : hullHit e.1 e.2 sideA tipA) (hitB : hullHit e.1 e.2 sideB tipB)
        (hsA : sideA ⊆ splitSide e c) (hsB : Disjoint sideB (splitSide e c)) :
        cuts e.1 c tipA tipB := by
      have hu := hull_end_agrees e c tipA sideA hc hitA (q := True)
        (fun x hx => iff_true_intro ((hm x).mp (hsA hx)))
      have hv := hull_end_agrees e c tipB sideB hc hitB (q := False)
        (fun x hx => iff_false_intro (fun hbelow =>
          Finset.disjoint_left.mp hsB hx ((hm x).mpr hbelow)))
      exact fun he => hv.mp (he.mp (hu.mpr trivial))
    obtain ⟨hitA, hitB⟩ := h.2.2 j
    apply Finset.mem_filter.mpr
    rcases hmatch with ⟨hA, hB⟩ | ⟨hB, hA⟩
    · exact ⟨hc, go (p j).1 (p j).2 u v hitA hitB hA hB⟩
    · exact ⟨hc, hcut_swap.mp (go (p j).2 (p j).1 v u hitB hitA hB hA)⟩
  · intro hp
    have hcut : cuts e.1 c u v := (Finset.mem_filter.mp hp).2
    have hpRev : c ∈ pathEdges e.1 v u := Finset.mem_filter.mpr ⟨hc, hcut_swap.mpr hcut⟩
    have hsideA (x : Taxon n) (hx : x ∈ (p j).1) : below e.1 c u ↔ below e.1 c (e.2 x) :=
      not_not.mp ((h.2.1 x).2.2 j |>.1 hx c hp)
    have hsideB (x : Taxon n) (hx : x ∈ (p j).2) : below e.1 c v ↔ below e.1 c (e.2 x) :=
      not_not.mp ((h.2.1 x).2.2 j |>.2 hx c hpRev)
    by_cases hu : below e.1 c u
    · have hv : ¬ below e.1 c v := fun hv => hcut ⟨fun _ => hv, fun _ => hu⟩
      exact Or.inl ⟨fun x hx => (hm x).mpr ((hsideA x hx).mp hu),
        Finset.disjoint_left.mpr (fun x hx hmem => hv ((hsideB x hx).mpr ((hm x).mp hmem)))⟩
    · have hv : below e.1 c v := by
        by_contra hv
        exact hcut ⟨fun hn => (hu hn).elim, fun hn => (hv hn).elim⟩
      exact Or.inr ⟨fun x hx => (hm x).mpr ((hsideB x hx).mp hv),
        Finset.disjoint_left.mpr (fun x hx hmem => hu ((hsideA x hx).mpr ((hm x).mp hmem)))⟩

private theorem root_iterate {s : ℕ} (g : Frame s) (hroot : g.pred 0 = 0) (i : ℕ) :
    (g.pred^[i]) 0 = 0 := Function.iterate_fixed hroot i

private theorem land_at_root {s : ℕ} (g : Frame s) (hroot : g.pred 0 = 0) (v : Vertex s)
    (hstops : (g.pred^[s]) v = 0) {i : ℕ} (hi : s ≤ i) : (g.pred^[i]) v = 0 := by
  obtain ⟨extra, h⟩ := Nat.exists_eq_add_of_le hi
  rw [h, Nat.add_comm s, Function.iterate_add_apply, hstops, root_iterate g hroot]

private theorem cycle_at_root {s : ℕ} (g : Frame s) (hroot : g.pred 0 = 0) (v : Vertex s)
    (hstops : (g.pred^[s]) v = 0) (k : ℕ) (hk : 0 < k)
    (hcycle : (g.pred^[k]) v = v) : v = 0 := by
  have hrepeat (j : ℕ) : (g.pred^[k*j]) v = v := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, Function.iterate_add_apply, hcycle, ih]
  exact (hrepeat s).symm.trans (land_at_root g hroot v hstops (Nat.le_mul_of_pos_left _ hk))

private theorem below_antisymm {s : ℕ} (g : Frame s) (hroot : g.pred 0 = 0)
    (u v : Vertex s) (hstops : (g.pred^[s]) u = 0)
    (hu : below g u v) (hv : below g v u) : u = v := by
  obtain ⟨i, _, hi⟩ := hu
  obtain ⟨j, _, hj⟩ := hv
  by_cases hz : i = 0
  · simpa [hz] using hi.symm
  · have hcycle : (g.pred^[i+j]) u = u := by rw [Function.iterate_add_apply, hj, hi]
    have hzero := cycle_at_root g hroot u hstops (i+j) (by omega) hcycle
    rw [hzero, root_iterate g hroot] at hj
    exact hzero.trans hj

theorem goodFrame_paths_nonempty {s : ℕ} (g : Frame s) (hg : goodFrame g) (j : Fin s) :
    (pathEdges g (g.ends j).1 (g.ends j).2).Nonempty := by
  obtain ⟨_, hroot, _, hstops, hends, _, _⟩ := hg
  let u := (g.ends j).1
  let v := (g.ends j).2
  obtain ⟨hu, hv, hne⟩ := hends j
  have hself (x : Vertex s) : below g x x := ⟨0, Nat.zero_le _, rfl⟩
  have useV (hn : ¬ below g v u) : v ∈ pathEdges g u v := by
    have hv0 : v ≠ 0 := by
      intro h
      apply hn
      exact ⟨s, le_rfl, (hstops u hu).2.trans h.symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv0, hv⟩, fun he => hn (he.mpr (hself v))⟩
  by_cases huv : below g u v
  · exact ⟨v, useV (fun hvu => hne (below_antisymm g hroot u v (hstops u hu).2 huv hvu))⟩
  · have hu0 : u ≠ 0 := by
      intro h
      apply huv
      exact ⟨s, le_rfl, (hstops v hv).2.trans h.symm⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu0, hu⟩, fun he => huv (he.mp (hself u))⟩⟩

private theorem below_trans_to_edge {s : ℕ} (g : Frame s) (hroot : g.pred 0 = 0)
    (u v z : Vertex s) (hstops : (g.pred^[s]) z = 0) (hu0 : u ≠ 0)
    (hUV : below g u v) (hVZ : below g v z) : below g u z := by
  obtain ⟨i, _, hi⟩ := hUV
  obtain ⟨j, _, hj⟩ := hVZ
  have hreach : (g.pred^[i+j]) z = u := by rw [Function.iterate_add_apply, hj, hi]
  refine ⟨i+j, ?_, hreach⟩
  by_contra h
  have hi' : s ≤ i+j := by omega
  exact hu0 (hreach.symm.trans (land_at_root g hroot z hstops hi'))

theorem accepted_decode_minimal {n s : ℕ} (a : Taxon n) (p : Inputs n s)
    (hp : properInputs p) (e : Encoding n s) (h : accepted a p e) : minimal a p (decode e) := by
  have hpSize := hp.1
  have hframe := h.1
  obtain ⟨_, hroot, _, hstops, _, hsingle, _⟩ := hframe
  have hsplit (c : Vertex s) (hc : c ∈ edgeSet e.1) : ∃ j, c = j.succ ∧
      pathEdges e.1 (e.1.ends j).1 (e.1.ends j).2 = {c} := by
    obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.mp hc).1
    exact ⟨j, hj, by simpa only [singlePath, ← hj] using hsingle j (hj ▸ (Finset.mem_erase.mp hc).2)⟩
  have hanchor (c : Vertex s) (hc : c ∈ edgeSet e.1) : a ∉ splitSide e c := by
    intro hmem
    have ha0 := (h.2.1 a).2.1 rfl
    have hb : below e.1 c (e.2 a) := by simpa [splitSide] using hmem
    obtain ⟨i, _, hi⟩ := hb
    rw [ha0, root_iterate e.1 hroot] at hi
    exact (Finset.mem_erase.mp hc).1 hi.symm
  have hlower (c : Vertex s) (hc : c ∈ edgeSet e.1) :
      2 ≤ (splitSide e c).card ∧ 2 ≤ (Finset.univ \ splitSide e c).card := by
    obtain ⟨j, _, hsingle⟩ := hsplit c hc
    have hj : c ∈ pathEdges e.1 (e.1.ends j).1 (e.1.ends j).2 := by simp [hsingle]
    have hmatch := (accepted_edge_extends_iff a p e h j c hc).mpr hj
    obtain ⟨_, hA, hB⟩ := hpSize j
    have complement {U C : Side n} (hd : Disjoint U C) : U ⊆ Finset.univ \ C :=
      fun _ hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hd hx⟩
    rcases hmatch with ⟨hsub, hdis⟩ | ⟨hsub, hdis⟩
    · exact ⟨hA.trans (Finset.card_le_card hsub), hB.trans (Finset.card_le_card (complement hdis))⟩
    · exact ⟨hB.trans (Finset.card_le_card hsub), hA.trans (Finset.card_le_card (complement hdis))⟩
  have hlaminar (c d : Vertex s) (hc : c ∈ edgeSet e.1) (hd : d ∈ edgeSet e.1) :
      splitSide e c ⊆ splitSide e d ∨ splitSide e d ⊆ splitSide e c ∨
        Disjoint (splitSide e c) (splitSide e d) := by
    by_cases hdis : Disjoint (splitSide e c) (splitSide e d)
    · exact Or.inr (Or.inr hdis)
    · rw [Finset.disjoint_left] at hdis
      push Not at hdis
      obtain ⟨x, hxC, hxD⟩ := hdis
      have hh (z : Taxon n) (k : Vertex s) : z ∈ splitSide e k ↔ below e.1 k (e.2 z) := by
        simp [splitSide]
      obtain ⟨i, hI, hi⟩ := (hh x c).mp hxC
      obtain ⟨j, hJ, hj⟩ := (hh x d).mp hxD
      have subset_from_below (u v : Vertex s) (hu : u ∈ edgeSet e.1) (hb : below e.1 u v) :
          splitSide e v ⊆ splitSide e u := by
        intro y hy
        exact (hh y u).mpr (below_trans_to_edge e.1 hroot u v (e.2 y)
          (hstops _ (h.2.1 y).1).2 (Finset.mem_erase.mp hu).1 hb ((hh y v).mp hy))
      rcases le_total i j with hle | hge
      · have hreach : (e.1.pred^[j-i]) c = d := by
          conv_rhs => rw [← hj, show j = (j-i)+i by omega, Function.iterate_add_apply, hi]
        exact Or.inl (subset_from_below d c hd ⟨j-i, by omega, hreach⟩)
      · have hreach : (e.1.pred^[i-j]) d = c := by
          conv_rhs => rw [← hi, show i = (i-j)+j by omega, Function.iterate_add_apply, hj]
        exact Or.inr (Or.inl (subset_from_below c d hc ⟨i-j, by omega, hreach⟩))
  apply (privateCriterion a p (decode e)).mpr
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro C hC
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨hanchor c hc, hlower c hc⟩
  · intro C hC D hD
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
    exact hlaminar c d hc hd
  · intro j
    obtain ⟨c, hc⟩ := goodFrame_paths_nonempty e.1 h.1 j
    have hedge := (Finset.mem_filter.mp hc).1
    exact ⟨splitSide e c, Finset.mem_image.mpr ⟨c, hedge, rfl⟩,
      (accepted_edge_extends_iff a p e h j c hedge).mpr hc⟩
  · intro C hC
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨j, _, hj⟩ := hsplit c hc
    refine ⟨j, (accepted_edge_extends_iff a p e h j c hc).mpr (by simp [hj]), ?_⟩
    intro D hD hmatch
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
    have hm := (accepted_edge_extends_iff a p e h j d hd).mp hmatch
    rw [hj, Finset.mem_singleton] at hm
    rw [hm]

theorem accepted_splitSide_injOn {n s : ℕ} (a : Taxon n) (p : Inputs n s)
    (e : Encoding n s) (h : accepted a p e) :
    Set.InjOn (splitSide e) (edgeSet e.1 : Set (Vertex s)) := by
  intro c hc d hd hsides
  have hframe := h.1
  obtain ⟨_, _, _, _, _, hsingle, _⟩ := hframe
  obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.mp hc).1
  have hcPath : pathEdges e.1 (e.1.ends j).1 (e.1.ends j).2 = {c} := by
    simpa only [singlePath, ← hj] using hsingle j (hj ▸ (Finset.mem_erase.mp hc).2)
  have hcExt := (accepted_edge_extends_iff a p e h j c hc).mpr (by simp [hcPath])
  have hdPath := (accepted_edge_extends_iff a p e h j d hd).mp (hsides ▸ hcExt)
  rw [hcPath, Finset.mem_singleton] at hdPath
  exact hdPath.symm

end MinimalParents
