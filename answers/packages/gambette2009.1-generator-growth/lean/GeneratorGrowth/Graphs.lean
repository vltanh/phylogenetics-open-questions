module

public import GeneratorGrowth.Defs

@[expose] public section
noncomputable section

namespace GeneratorGrowth
attribute [local instance] Classical.propDecidable
open Finset
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem Walk.trans {A : Type*} {R : A → A → Prop} {u v w : A}
    (huv : Walk R u v) (hvw : Walk R v w) : Walk R u w := by
  induction hvw with
  | refl => exact huv
  | append _ h ih => exact ih.append h

theorem Walk.map {A B : Type*} {R : A → A → Prop} {S : B → B → Prop}
    (f : A → B) (hf : ∀ u v, R u v → S (f u) (f v))
    {u v : A} (h : Walk R u v) : Walk S (f u) (f v) := by
  induction h with
  | refl => exact .refl _
  | append _ hedge ih => exact ih.append (hf _ _ hedge)

theorem Walk.preserves {A : Type*} {R : A → A → Prop} (P : A → Prop)
    (hstep : ∀ u v, P u → R u v → P v)
    {u v : A} (h : Walk R u v) (hu : P u) : P v := by
  induction h with
  | refl => exact hu
  | append _ hedge ih => exact hstep _ _ ih hedge

theorem Walk.reverse {A : Type*} {R : A → A → Prop}
    (hsym : ∀ u v, R u v → R v u) {u v : A} (h : Walk R u v) :
    Walk R v u := by
  induction h with
  | refl => exact .refl _
  | append _ hedge ih => exact ((Walk.refl _).append (hsym _ _ hedge)).trans ih

omit [Fintype V] [DecidableEq V] in
theorem away_symmetric (G : Raw V) (c u v : V) :
    AwayEdge G c u v → AwayEdge G c v u := by
  rintro ⟨hu, hv, h⟩
  exact ⟨hv, hu, h.symm⟩

theorem sum_one_support (f : V → ℕ) (h : ∑ v, f v = 1) :
    ∃ p, f p = 1 ∧ ∀ v, v ≠ p → f v = 0 := by
  classical
  have hp : ∃ p, 0 < f p := by
    by_contra hn
    push Not at hn
    have hz : ∀ p, f p = 0 := fun p => Nat.eq_zero_of_le_zero (hn p)
    simp [hz] at h
  obtain ⟨p, hp⟩ := hp
  have hle : f p ≤ ∑ v, f v := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p)
  have he : f p = 1 := by omega
  refine ⟨p, he, ?_⟩
  intro v hv
  have hsum := sum_erase_add (univ : Finset V) f (mem_univ p)
  have hz : ∑ x ∈ (univ : Finset V).erase p, f x = 0 := by omega
  have hbound : f v ≤ ∑ x ∈ (univ : Finset V).erase p, f x :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hv, mem_univ v⟩)
  omega

omit [DecidableEq V] in
theorem positive_sum_witness (f : V → ℕ) (h : 0 < ∑ v, f v) :
    ∃ v, 0 < f v := by
  by_contra hn
  push Not at hn
  have hz : ∀ v, f v = 0 := fun v => Nat.eq_zero_of_le_zero (hn v)
  simp [hz] at h

theorem root_unique {G : Raw V} {r : V} (h : RootPattern G r)
    {v : V} (hv : indegree G v = 0) : v = r := by
  by_contra hvr
  rcases h.2.2 v hvr with h | h | h <;> omega

theorem root_reaches {G : Raw V} {r : V}
    (hr : RootPattern G r) (hdag : Ranked G) (v : V) : Walk (Edge G) r v := by
  obtain ⟨rank, horder⟩ := hdag
  suffices ∀ n, ∀ v, rank v = n → Walk (Edge G) r v from this _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv
    by_cases he : v = r
    · subst v
      exact .refl _
    · have hin : 0 < indegree G v := by
        rcases hr.2.2 v he with h | h | h <;> omega
      obtain ⟨u, hu⟩ := positive_sum_witness (fun u => (G u v).val) hin
      exact (ih (rank u) (by have := horder u v hu; omega) u rfl).append hu

omit [Fintype V] [DecidableEq V] in
theorem ranked_no_loop {G : Raw V} (h : Ranked G) (v : V) : (G v v).val = 0 := by
  obtain ⟨rank, h⟩ := h
  by_contra hn
  have := h v v (Nat.pos_of_ne_zero hn)
  omega

/-- The ordinary leaves permitted in the source definition cannot occur in a generator. -/
theorem no_ordinary_leaf {k : ℕ} {G : Raw V} (h : SourceGood k G)
    (v : V) : ¬(indegree G v = 1 ∧ outdegree G v = 0) := by
  classical
  rintro ⟨hin, hout⟩
  obtain ⟨r, hr⟩ := h.1
  obtain ⟨p, hp, hparent⟩ := sum_one_support (fun u => (G u v).val) hin
  have hvr : v ≠ r := by
    intro he
    subst v
    exact (Nat.zero_ne_one (hr.1.symm.trans hin))
  have hpv : p ≠ v := by
    intro he
    subst p
    have := ranked_no_loop h.2.1 v
    omega
  have outgoing_zero (w : V) : (G v w).val = 0 := by
    have hb : (G v w).val ≤ ∑ z, (G v z).val :=
      single_le_sum (f := fun z => (G v z).val) (fun _ _ => Nat.zero_le _) (mem_univ w)
    change outdegree G v = 0 at hout
    unfold outdegree at hout
    omega
  have hex : ∃ w, w ≠ p ∧ w ≠ v := by
    by_cases hpr : p = r
    · subst p
      have hsum := sum_erase_add (univ : Finset V) (fun z => (G r z).val) (mem_univ v)
      have hs : 0 < ∑ z ∈ (univ : Finset V).erase v, (G r z).val := by
        have := hr.2.1
        unfold outdegree at this
        omega
      obtain ⟨w, hw, hpw⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs
      refine ⟨w, ?_, (mem_erase.mp hw).1⟩
      intro he
      subst w
      have := ranked_no_loop h.2.1 r
      omega
    · exact ⟨r, Ne.symm hpr, Ne.symm hvr⟩
  obtain ⟨w, hwp, hwv⟩ := hex
  have closed : ∀ a b, a = v → AwayEdge G p a b → b = v := by
    intro a b ha hab
    subst a
    rcases hab.2.2 with hedge | hedge
    · unfold Edge at hedge
      rw [outgoing_zero b] at hedge
      exact False.elim ((Nat.lt_irrefl 0) hedge)
    · unfold Edge at hedge
      rw [hparent b hab.2.1] at hedge
      exact False.elim ((Nat.lt_irrefl 0) hedge)
  have reach := h.2.2.1 p v w (Ne.symm hpv) hwp
  exact hwv (reach.preserves (fun x => x = v) closed rfl)

noncomputable def vertexKind (G : Raw V) (v : V) : Kind :=
  if indegree G v = 0 then .root else
  if indegree G v = 1 then .split else
  if outdegree G v = 0 then .sink else .through

theorem vertexKind_degrees {k : ℕ} {G : Raw V} (h : SourceGood k G) (v : V) :
    (vertexKind G v).input = indegree G v ∧
      (vertexKind G v).output = outdegree G v := by
  obtain ⟨r, hr⟩ := h.1
  by_cases hv : v = r
  · subst v
    simp [vertexKind, hr.1, hr.2.1, Kind.input, Kind.output]
  · rcases hr.2.2 v hv with hs | hh | hl
    · simp [vertexKind, hs.1, hs.2, Kind.input, Kind.output]
    · by_cases ho : outdegree G v = 0
      · simp [vertexKind, hh.1, ho, Kind.input, Kind.output]
      · have ho' : outdegree G v = 1 := by omega
        simp [vertexKind, hh.1, ho', Kind.input, Kind.output]
    · exact False.elim (no_ordinary_leaf h v hl)

omit [DecidableEq V] in
theorem degree_balance (G : Raw V) : ∑ v, indegree G v = ∑ v, outdegree G v := by
  simp only [indegree, outdegree]
  exact sum_comm

theorem source_dimensions {k : ℕ} {G : Raw V} (h : SourceGood k G) :
    arcs G + 1 = Fintype.card V + k ∧ Fintype.card V < 3 * k := by
  classical
  let t := vertexKind G
  let s := (univ.filter (fun v => t v = Kind.sink)).card
  obtain ⟨r, hr⟩ := h.1
  have hroot : (univ.filter (fun v => t v = Kind.root)).card = 1 := by
    have he : univ.filter (fun v => t v = Kind.root) = {r} := by
      ext v
      have ht := vertexKind_degrees h v
      constructor
      · intro hv
        have hv' := (mem_filter.mp hv).2
        have hz : indegree G v = 0 := by simpa [t, hv', Kind.input] using ht.1.symm
        exact mem_singleton.mpr (root_unique hr hz)
      · intro hv
        have heq := mem_singleton.mp hv
        subst v
        simp [t, vertexKind, hr.1]
    simp [he]
  have hret : ∑ v, (t v).retic = k := by
    have he : ∀ v, (t v).retic = if indegree G v = 2 then 1 else 0 := by
      intro v
      have ht := (vertexKind_degrees h v).1
      change (t v).input = indegree G v at ht
      cases hv : t v <;> simp [Kind.input, Kind.retic, hv] at ht ⊢ <;> omega
    simp_rw [he]
    rw [sum_boole]
    exact h.2.2.2
  have hsle : s ≤ k := by
    have hsub : univ.filter (fun v => t v = Kind.sink) ⊆
        univ.filter (fun v => indegree G v = 2) := by
      intro v hv
      have ht := (vertexKind_degrees h v).1
      have hk := (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨mem_univ _, by simpa [t, hk, Kind.input] using ht.symm⟩
    simpa [s, h.2.2.2] using card_le_card hsub
  have hfirst : ∀ v, indegree G v + (if t v = Kind.root then 1 else 0) =
      1 + (t v).retic := by
    intro v
    rw [← (vertexKind_degrees h v).1]
    change (t v).input + _ = _
    cases t v <;> rfl
  have hsecond : ∀ v, outdegree G v + 2 * (t v).retic +
      (if t v = Kind.sink then 1 else 0) =
      indegree G v + 1 + (if t v = Kind.root then 1 else 0) := by
    intro v
    rw [← (vertexKind_degrees h v).1, ← (vertexKind_degrees h v).2]
    change (t v).output + 2 * (t v).retic + (if t v = Kind.sink then 1 else 0) =
      (t v).input + 1 + (if t v = Kind.root then 1 else 0)
    cases t v <;> rfl
  have h₁ : (∑ v, indegree G v) + 1 = Fintype.card V + k := by
    simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      Nat.cast_id, mul_one, sum_boole, hroot, hret] using
      (sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => hfirst v))
  have h₂ : (∑ v, outdegree G v) + 2 * k + s =
      (∑ v, indegree G v) + Fintype.card V + 1 := by
    simpa only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
      Nat.cast_id, mul_one, sum_boole, hroot, hret, s] using
      (sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => hsecond v))
  have hbal := degree_balance G
  change (∑ v, outdegree G v) + 1 = Fintype.card V + k ∧ Fintype.card V < 3 * k
  constructor
  · omega
  · omega

omit [DecidableEq V] [DecidableEq W] in
theorem iso_degrees {G : Raw V} {H : Raw W} (e : V ≃ W)
    (he : ∀ u v, G u v = H (e u) (e v)) (v : V) :
    indegree G v = indegree H (e v) ∧ outdegree G v = outdegree H (e v) := by
  constructor
  · simp only [indegree, he]
    exact Equiv.sum_comp e (fun u => (H u (e v)).val)
  · simp only [outdegree, he]
    exact Equiv.sum_comp e (fun w => (H (e v) w).val)

omit [DecidableEq V] in
theorem sourceGood_iso {k : ℕ} {G : Raw V} {H : Raw W}
    (hG : SourceGood k G) (e : V ≃ W) (he : ∀ u v, G u v = H (e u) (e v)) :
    SourceGood k H := by
  classical
  obtain ⟨r, hr⟩ := hG.1
  refine ⟨⟨e r, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨by simpa using (iso_degrees e he r).1.symm.trans hr.1,
      by simpa using (iso_degrees e he r).2.symm.trans hr.2.1, ?_⟩
    intro v hv
    have hvr : e.symm v ≠ r := by
      intro hr
      apply hv
      rw [← hr, Equiv.apply_symm_apply]
    have hd := iso_degrees e he (e.symm v)
    have hleft : indegree G (e.symm v) = indegree H v := by
      simpa only [Equiv.apply_symm_apply] using hd.1
    have hright : outdegree G (e.symm v) = outdegree H v := by
      simpa only [Equiv.apply_symm_apply] using hd.2
    simpa only [hleft, hright] using hr.2.2 (e.symm v) hvr
  · obtain ⟨rank, horder⟩ := hG.2.1
    refine ⟨fun v => rank (e.symm v), ?_⟩
    intro u v huv
    apply horder
    simpa [Edge, he] using huv
  · intro c u v huc hvc
    have hu : e.symm u ≠ e.symm c := fun h => huc (e.symm.injective h)
    have hv : e.symm v ≠ e.symm c := fun h => hvc (e.symm.injective h)
    have path := hG.2.2.1 (e.symm c) (e.symm u) (e.symm v) hu hv
    have hp := path.map (S := AwayEdge H c) e (fun a b hab => by
      rcases hab with ⟨ha, hb, hab⟩
      refine ⟨?_, ?_, ?_⟩
      · intro h; apply ha; exact e.injective (by simpa using h)
      · intro h; apply hb; exact e.injective (by simpa using h)
      · simpa only [Edge, he] using hab)
    simpa using hp
  · have hset : (univ.filter (fun v => indegree G v = 2)).image e =
        univ.filter (fun v => indegree H v = 2) := by
      ext v
      constructor
      · rintro hv
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
        exact mem_filter.mpr ⟨mem_univ _, ((iso_degrees e he u).1 ▸ (mem_filter.mp hu).2)⟩
      · intro hv
        refine mem_image.mpr ⟨e.symm v, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        simpa only [(iso_degrees e he (e.symm v)).1, Equiv.apply_symm_apply]
          using (mem_filter.mp hv).2
    rw [← hset, card_image_of_injective _ e.injective]
    exact hG.2.2.2

end GeneratorGrowth
