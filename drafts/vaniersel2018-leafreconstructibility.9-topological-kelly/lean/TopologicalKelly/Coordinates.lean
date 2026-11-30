import TopologicalKelly.Counting

/-!
Explicit changes of edge coordinates.  Endpoint equalities are the sole
geometric input; all support, degree, and topological transport below is
derived from those equalities.  This module is deliberately separate from the
finite double-counting calculation.
-/

namespace TopologicalKelly

variable {E J : Type*} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]

theorem edgeBag_eq_sum (ends : E → ℕ × ℕ) (s : E → Bool) :
    edgeBag ends s = ∑ e, if s e then ({ends e} : EdgeBag) else 0 := by
  have h : (∑ e ∈ Finset.univ.filter (fun e => s e = true), ({ends e} : EdgeBag)) =
      edgeBag ends s := by
    simpa [edgeBag, Finset.sum, Multiset.map_map, Function.comp_def] using
      Multiset.sum_map_singleton
        ((Finset.univ.filter (fun e => s e = true)).val.map ends)
  rw [← h, Finset.sum_filter]

theorem degree_reindex (index : E ≃ J) (host : E → ℕ × ℕ)
    (localEnds : J → ℕ × ℕ)
    (h : ∀ e, SameEdge (host e) (localEnds (index e))) (s : E → Bool) (v : ℕ) :
    degree host s v = degree localEnds (fun j => s (index.symm j)) v := by
  apply Fintype.sum_equiv index
  intro e
  rcases h e with he | he <;>
    simp [he, hit, Nat.add_comm]

private theorem orientation_aux (X : Finset ℕ) (f g : E → ℕ × ℕ)
    (h : ∀ e, SameEdge (f e) (g e)) (A : Finset E) (C : EdgeBag) :
    Topological X (C + ∑ e ∈ A, ({f e} : EdgeBag))
      (C + ∑ e ∈ A, ({g e} : EdgeBag)) := by
  induction A using Finset.induction_on generalizing C with
  | empty => simpa using Topological.refl (X := X) C
  | @insert e A he ih =>
      rw [Finset.sum_insert he, Finset.sum_insert he]
      have hf : Topological X
          ((C + ∑ j ∈ A, ({f j} : EdgeBag)) + {f e})
          ((C + ∑ j ∈ A, ({f j} : EdgeBag)) + {g e}) := by
        rcases h e with hh | hh
        · rw [hh]
          exact Topological.refl _
        · rw [hh]
          exact Topological.flip _ (g e).2 (g e).1
      exact Topological.trans
        (by simpa [add_assoc, add_left_comm, add_comm] using hf)
        (by simpa [add_assoc, add_left_comm, add_comm] using ih (C + {g e}))

theorem edgeBag_orientation (X : Finset ℕ) (f g : E → ℕ × ℕ)
    (h : ∀ e, SameEdge (f e) (g e)) (s : E → Bool) :
    Topological X (edgeBag f s) (edgeBag g s) := by
  have hf : (∑ e ∈ Finset.univ.filter (fun e => s e = true), ({f e} : EdgeBag)) =
      edgeBag f s := by
    rw [edgeBag_eq_sum, Finset.sum_filter]
  have hg : (∑ e ∈ Finset.univ.filter (fun e => s e = true), ({g e} : EdgeBag)) =
      edgeBag g s := by
    rw [edgeBag_eq_sum, Finset.sum_filter]
  simpa [hf, hg] using
    orientation_aux X f g h (Finset.univ.filter (fun e => s e = true)) 0

theorem edgeBag_reindex (index : E ≃ J) (f : J → ℕ × ℕ) (s : E → Bool) :
    edgeBag (fun e => f (index e)) s = edgeBag f (fun j => s (index.symm j)) := by
  rw [edgeBag_eq_sum, edgeBag_eq_sum]
  apply Fintype.sum_equiv index
  intro e
  simp

theorem edgeBag_coordinates (X : Finset ℕ) (index : E ≃ J)
    (host : E → ℕ × ℕ) (localEnds : J → ℕ × ℕ)
    (h : ∀ e, SameEdge (host e) (localEnds (index e))) (s : E → Bool) :
    Topological X (edgeBag host s) (edgeBag localEnds (fun j => s (index.symm j))) := by
  rw [← edgeBag_reindex index localEnds s]
  exact edgeBag_orientation X host (fun e => localEnds (index e)) h s

def unpackSeries {A : Type*} : ((A ⊕ Fin 3) → Bool) ≃ SeriesSupport A where
  toFun f := (fun a => f (.inl a), f (.inr 0), f (.inr 1), f (.inr 2))
  invFun s := Sum.elim s.1 (fun i => ![s.2.1, s.2.2.1, s.2.2.2] i)
  left_inv f := by
    funext j
    cases j with
    | inl a => rfl
    | inr i => fin_cases i <;> rfl
  right_inv s := by
    rcases s with ⟨s, l, r, t⟩
    rfl

def unpackPlain {A : Type*} : ((A ⊕ Unit) → Bool) ≃ CardSupport A where
  toFun f := (fun a => f (.inl a), f (.inr ()))
  invFun s := Sum.elim s.1 (fun _ => s.2)
  left_inv f := by
    funext j
    cases j with
    | inl a => rfl
    | inr u => cases u; rfl
  right_inv s := by
    rcases s with ⟨s, t⟩
    rfl

def seriesCoordinates {A : Type*} (index : E ≃ A ⊕ Fin 3) :
    (E → Bool) ≃ SeriesSupport A :=
  (Equiv.arrowCongr index (Equiv.refl Bool)).trans unpackSeries

def plainCoordinates {A : Type*} (index : E ≃ A ⊕ Unit) :
    (E → Bool) ≃ CardSupport A :=
  (Equiv.arrowCongr index (Equiv.refl Bool)).trans unpackPlain

theorem degree_seriesEnds (base : E → ℕ × ℕ) (a b p x : ℕ)
    (s : (E ⊕ Fin 3) → Bool) (v : ℕ) :
    degree (seriesEnds base a b p x) s v =
      seriesDegree base a b p x (unpackSeries s) v := by
  simp [degree, seriesEnds, seriesDegree, unpackSeries, Fintype.sum_sum_type,
    Fin.sum_univ_succ, Nat.add_assoc]

theorem degree_plainEnds (base : E → ℕ × ℕ) (p x : ℕ)
    (s : (E ⊕ Unit) → Bool) (v : ℕ) :
    degree (plainEnds base p x) s v = plainDegree base p x (unpackPlain s) v := by
  simp [degree, plainEnds, plainDegree, unpackPlain, Fintype.sum_sum_type]

theorem bag_seriesEnds (base : E → ℕ × ℕ) (a b p x : ℕ)
    (s : (E ⊕ Fin 3) → Bool) :
    edgeBag (seriesEnds base a b p x) s =
      seriesBag base a b p x (unpackSeries s) := by
  simp [edgeBag_eq_sum, seriesEnds, seriesBag, unpackSeries,
    Fintype.sum_sum_type, Fin.sum_univ_succ, add_assoc] <;>
    by_cases h0 : s (.inr 0) = true <;> by_cases h1 : s (.inr 1) = true <;>
    by_cases h2 : s (.inr 2) = true <;>
    simp [h0, h1, h2]

theorem bag_plainEnds (base : E → ℕ × ℕ) (p x : ℕ)
    (s : (E ⊕ Unit) → Bool) :
    edgeBag (plainEnds base p x) s =
      edgeBag base (unpackPlain s).1 +
        (if (unpackPlain s).2 then {(p, x)} else 0) := by
  simp [edgeBag_eq_sum, plainEnds, unpackPlain, Fintype.sum_sum_type] <;>
    by_cases h : s (.inr ()) = true <;> simp [h]

theorem series_degree_x {X : Finset ℕ} {base : E → ℕ × ℕ} {a b p x : ℕ}
    (g : SeriesGeometry X base a b p x) (s : SeriesSupport E) :
    seriesDegree base a b p x s x = bit s.2.2.2 := by
  have hz := degree_zero_of_fresh (ends := base) s.1 x g.fresh_x
  simp [seriesDegree, hit, hz, g.a_ne_x, g.b_ne_x, g.p_ne_x]

theorem plain_degree_x {X : Finset ℕ} {base : E → ℕ × ℕ} {p x : ℕ}
    (g : PlainGeometry X base p x) (s : CardSupport E) :
    plainDegree base p x s x = bit s.2 := by
  have hz := degree_zero_of_fresh (ends := base) s.1 x g.fresh_x
  simp [plainDegree, hit, hz, g.p_ne_x]

theorem series_avoid_iff {X : Finset ℕ} {base : E → ℕ × ℕ} {a b p x : ℕ}
    (g : SeriesGeometry X base a b p x) (s : SeriesSupport E) :
    x ∉ used X (seriesDegree base a b p x s) ↔ s.2.2.2 = false := by
  rw [used, Finset.mem_filter]
  simp only [g.leaf_mem, true_and, series_degree_x g s]
  cases s.2.2.2 <;> simp [bit]

theorem plain_avoid_iff {X : Finset ℕ} {base : E → ℕ × ℕ} {p x : ℕ}
    (g : PlainGeometry X base p x) (s : CardSupport E) :
    x ∉ used X (plainDegree base p x s) ↔ s.2 = false := by
  rw [used, Finset.mem_filter]
  simp only [g.leaf_mem, true_and, plain_degree_x g s]
  cases s.2 <;> simp [bit]

theorem topology_iff_right {X : Finset ℕ} {H B C : EdgeBag}
    (h : Topological X B C) : Topological X H B ↔ Topological X H C :=
  ⟨fun hH => Topological.trans hH h,
    fun hH => Topological.trans hH (Topological.symm h)⟩

theorem raw_series_match_iff (X : Finset ℕ) (host : E → ℕ × ℕ)
    (m : ℕ) (index : E ≃ Fin m ⊕ Fin 3) (base : Fin m → ℕ × ℕ)
    (a b p x : ℕ) (g : SeriesGeometry X base a b p x)
    (hends : ∀ e, SameEdge (host e) (seriesEnds base a b p x (index e)))
    (H : EdgeBag) (k : ℕ) (s : E → Bool) :
    RawAvoidMatch X host H k x s ↔
      SeriesMatch (X := X) (ends := base) (a := a) (b := b) (p := p) (x := x)
        H k (seriesCoordinates index s) := by
  have hd : degree host s = seriesDegree base a b p x (seriesCoordinates index s) := by
    funext v
    rw [degree_reindex index host (seriesEnds base a b p x) hends,
      degree_seriesEnds]
    rfl
  have hb : Topological X (edgeBag host s)
      (seriesBag base a b p x (seriesCoordinates index s)) := by
    have hb := edgeBag_coordinates X index host (seriesEnds base a b p x) hends s
    rw [bag_seriesEnds] at hb
    exact hb
  unfold RawAvoidMatch RawMatch SeriesMatch seriesGood
  rw [hd, series_avoid_iff g, topology_iff_right hb]
  tauto

theorem plain_used {X : Finset ℕ} {base : E → ℕ × ℕ} {p x : ℕ}
    (g : PlainGeometry X base p x) (s : E → Bool) :
    used X (plainDegree base p x (s, false)) = used (X.erase x) (degree base s) := by
  have hx := degree_zero_of_fresh (ends := base) s x g.fresh_x
  ext v
  by_cases hv : v = x
  · subst v
    simp [used, plainDegree, bit, hx]
  · simp [used, plainDegree, bit, hv]

def PlainMatch {X : Finset ℕ} {base : E → ℕ × ℕ} {p x : ℕ}
    (H : EdgeBag) (k : ℕ) (s : CardSupport E) : Prop :=
  plainGood X base p x s ∧
    (used X (plainDegree base p x s)).card = k ∧
    Topological X H (edgeBag base s.1 + (if s.2 then {(p, x)} else 0))

theorem raw_plain_match_iff (X : Finset ℕ) (host : E → ℕ × ℕ)
    (m : ℕ) (index : E ≃ Fin m ⊕ Unit) (base : Fin m → ℕ × ℕ)
    (p x : ℕ) (g : PlainGeometry X base p x)
    (hends : ∀ e, SameEdge (host e) (plainEnds base p x (index e)))
    (H : EdgeBag) (k : ℕ) (s : E → Bool) :
    RawAvoidMatch X host H k x s ↔
      PlainMatch (X := X) (base := base) (p := p) (x := x)
        H k (plainCoordinates index s) := by
  have hd : degree host s = plainDegree base p x (plainCoordinates index s) := by
    funext v
    rw [degree_reindex index host (plainEnds base p x) hends, degree_plainEnds]
    rfl
  have hb : Topological X (edgeBag host s)
      (edgeBag base (plainCoordinates index s).1 +
        (if (plainCoordinates index s).2 then {(p, x)} else 0)) := by
    have hb := edgeBag_coordinates X index host (plainEnds base p x) hends s
    rw [bag_plainEnds] at hb
    exact hb
  unfold RawAvoidMatch RawMatch PlainMatch plainGood
  rw [hd, plain_avoid_iff g, topology_iff_right hb]
  tauto

noncomputable def plainMatchingEquiv {X : Finset ℕ} {base : E → ℕ × ℕ} {p x : ℕ}
    (g : PlainGeometry X base p x) (H : EdgeBag) (k : ℕ) :
    {s : CardSupport E // PlainMatch (X := X) (base := base) (p := p) (x := x) H k s} ≃
    {s : E → Bool // Supported (X.erase x) (degree base s) ∧
      (used (X.erase x) (degree base s)).card = k ∧ Topological X H (edgeBag base s)} where
  toFun s := ⟨s.1.1, by
    have ht : s.1.2 = false := s.2.1.2
    have hsGood : Supported X (plainDegree base p x (s.1.1, false)) := by
      have hs := s.2.1.1
      change Supported X (plainDegree base p x (s.1.1, s.1.2)) at hs
      simpa only [ht] using hs
    have hsCount : (used X (plainDegree base p x (s.1.1, false))).card = k := by
      have hs := s.2.2.1
      change (used X (plainDegree base p x (s.1.1, s.1.2))).card = k at hs
      simpa only [ht] using hs
    refine ⟨(plain_supported_iff g s.1.1).mp hsGood, ?_, ?_⟩
    · simpa only [plain_used g s.1.1] using hsCount
    · simpa [ht] using s.2.2.2⟩
  invFun s := ⟨(s.1, false), by
    refine ⟨⟨(plain_supported_iff g s.1).mpr s.2.1, rfl⟩, ?_, ?_⟩
    · simpa only [plain_used g s.1] using s.2.2.1
    · simpa using s.2.2.2⟩
  left_inv s := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact s.2.1.2.symm
  right_inv s := by
    apply Subtype.ext
    rfl

/-- The count in the independently constructed card is exactly the number
of host copies avoiding the removed leaf. -/
theorem chart_count {X : Finset ℕ} {host : E → ℕ × ℕ} {x : ℕ}
    (chart : DeletionChart X host x) (H : EdgeBag) (k : ℕ) :
    Nat.card {s : E → Bool // RawAvoidMatch X host H k x s} =
      deletionCardCount chart H k := by
  cases chart with
  | series m index base a b p g hends =>
      exact Nat.card_congr
        (((seriesCoordinates index).subtypeEquiv
          (raw_series_match_iff X host m index base a b p x g hends H k)).trans
          (matchingEquiv g H k))
  | plain m index base p g hends =>
      exact Nat.card_congr
        (((plainCoordinates index).subtypeEquiv
          (raw_plain_match_iff X host m index base p x g hends H k)).trans
          (plainMatchingEquiv g H k))

end TopologicalKelly
