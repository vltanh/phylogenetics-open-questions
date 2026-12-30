module

public import HeadComponents.LiteralDefs

@[expose] public section

namespace HeadComponents.Literal

variable {V I : Type*}

@[simp] theorem adjacent_fresh (E : Digraph V) (a b x : V) :
    adjacent (subdivide E a b) (some x) none ↔ x = a ∨ x = b := by
  simp [adjacent, subdivide]

theorem adjacent_old (E : Digraph V) (a b x y : V)
    (hxa : x ≠ a) (hxb : x ≠ b) :
    adjacent (subdivide E a b) (some x) (some y) ↔ adjacent E x y := by
  simp [adjacent, subdivide, deleteArc, hxa, hxb]

/-- Exact radius criterion in a literal subdivided graph; no coordinate model is
    used in its hypotheses. -/
theorem radius_iff (E : Digraph V) (v p h a b : V)
    (hn : ∀ x, adjacent E v x ↔ x = p ∨ x = h) :
    withinTwo (subdivide E a b) (some v) none ↔
      v = a ∨ v = b ∨ p = a ∨ p = b ∨ h = a ∨ h = b := by
  by_cases hva : v = a
  · exact iff_of_true (Or.inr (Or.inl ((adjacent_fresh E a b v).mpr (Or.inl hva))))
      (Or.inl hva)
  by_cases hvb : v = b
  · exact iff_of_true (Or.inr (Or.inl ((adjacent_fresh E a b v).mpr (Or.inr hvb))))
      (Or.inr (Or.inl hvb))
  constructor
  · rintro (he | he | ⟨z, hvz, hzn⟩)
    · cases he
    · exact False.elim (((adjacent_fresh E a b v).mp he).elim hva hvb)
    · cases z with
      | none => exact False.elim (((adjacent_fresh E a b v).mp hvz).elim hva hvb)
      | some x =>
        have hx := (hn x).mp ((adjacent_old E a b v x hva hvb).mp hvz)
        have ht := (adjacent_fresh E a b x).mp hzn
        rcases hx with rfl | rfl <;> rcases ht with ht | ht <;> simp_all
  · intro he
    simp only [hva, hvb, false_or] at he
    rcases he with he | he | he | he
    · refine Or.inr (Or.inr ⟨some p, ?_, ?_⟩)
      · exact (adjacent_old E a b v p hva hvb).mpr ((hn p).mpr (Or.inl rfl))
      · exact (adjacent_fresh E a b p).mpr (Or.inl he)
    · refine Or.inr (Or.inr ⟨some p, ?_, ?_⟩)
      · exact (adjacent_old E a b v p hva hvb).mpr ((hn p).mpr (Or.inl rfl))
      · exact (adjacent_fresh E a b p).mpr (Or.inr he)
    · refine Or.inr (Or.inr ⟨some h, ?_, ?_⟩)
      · exact (adjacent_old E a b v h hva hvb).mpr ((hn h).mpr (Or.inr rfl))
      · exact (adjacent_fresh E a b h).mpr (Or.inl he)
    · refine Or.inr (Or.inr ⟨some h, ?_, ?_⟩)
      · exact (adjacent_old E a b v h hva hvb).mpr ((hn h).mpr (Or.inr rfl))
      · exact (adjacent_fresh E a b h).mpr (Or.inr he)

theorem deleted_neighbors (E : Digraph V) (u v p h : V)
    (huv : u ≠ v) (hpu : p ≠ u)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    ∀ x, adjacent (deleteArc E u v) v x ↔ x = p ∨ x = h := by
  intro x
  simp only [adjacent, deleteArc, hin, hout]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, hxu⟩)
    · exact Or.inr hx
    · rcases hx with hx | hx
      · exact False.elim (hxu ⟨hx, True.intro⟩)
      · exact Or.inl hx
  · rintro (rfl | hx)
    · exact Or.inr ⟨Or.inr rfl, fun he => hpu he.1⟩
    · exact Or.inl ⟨hx, fun he => huv he.1.symm⟩

/-- Definition 7's local-radius condition forces the target arc to meet the old
    head, its other parent, or its child.  The reticulation degrees imply this. -/
theorem head_target_exhaustion (E : Digraph V) (u v p h a b : V)
    (huv : u ≠ v) (hpu : p ≠ u)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    withinTwo (subdivide (deleteArc E u v) a b) (some v) none ↔
      v = a ∨ v = b ∨ p = a ∨ p = b ∨ h = a ∨ h = b :=
  radius_iff _ v p h a b (deleted_neighbors E u v p h huv hpu hin hout)

theorem reuse_injective [DecidableEq V] (v : V) : Function.Injective (reuse v) := by
  intro x y he
  by_cases hx : x = v <;> by_cases hy : y = v <;> simp_all [reuse]

theorem reuse_avoids_old [DecidableEq V] (v x : V) : reuse v x ≠ some v := by
  by_cases hx : x = v <;> simp [reuse, hx]

/-- Reuse covers exactly the vertices remaining after the old head is removed. -/
theorem reuse_range [DecidableEq V] (v : V) (z : Option V) :
    (∃ x, reuse v x = z) ↔ z ≠ some v := by
  constructor
  · rintro ⟨x, rfl⟩
    exact reuse_avoids_old v x
  · intro hz
    cases z with
    | none => exact ⟨v, by simp [reuse]⟩
    | some x =>
      have hx : x ≠ v := fun he => hz (congrArg some he)
      exact ⟨x, by simp [reuse, hx]⟩

/-- Reusing the name of the suppressed head realizes the subdivision on the original vertex type. -/
theorem literal_rewire_eq [DecidableEq V] (E : Digraph V) (u v p h a b : V)
    (huv : u ≠ v) (hpv : p ≠ v) (hhv : h ≠ v) (hav : a ≠ v) (hbv : b ≠ v)
    (hin : ∀ x, E x v ↔ x = u ∨ x = p)
    (hout : ∀ y, E v y ↔ y = h) :
    (fun x y => finished E u v p h a b (reuse v x) (reuse v y)) =
      headRewire E u v p h a b := by
  funext x y
  apply propext
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst x; subst y
    simp [finished, suppress, subdivide, deleteArc, reuse, headRewire, hout, Ne.symm hhv,
      Ne.symm huv, Ne.symm hpv, Ne.symm hav, Ne.symm hbv]
  · subst x
    simp [finished, suppress, subdivide, deleteArc, reuse, headRewire, hy, hout, Ne.symm hpv]
  · subst y
    simp [finished, suppress, subdivide, deleteArc, reuse, headRewire, hx, hin, Ne.symm hhv, or_comm]
    tauto
  · simp [finished, suppress, subdivide, deleteArc, reuse, headRewire, hx, hy]

/-- Every edge whose source lies outside the edited source set is unchanged. -/
theorem exterior_unchanged (E : Digraph V) (u v p h a b x y : V)
    (hxu : x ≠ u) (hxp : x ≠ p) (hxv : x ≠ v) (hxa : x ≠ a) :
    headRewire E u v p h a b x y ↔ E x y := by
  simp [headRewire, deleteArc, hxu, hxp, hxv, hxa]

theorem outDegree_transport (E F : Digraph V) (x : V) (e : V ≃ V)
    (he : ∀ y, F x y ↔ E x (e y)) : outDegree F x = outDegree E x :=
  Nat.card_congr (e.subtypeEquiv he)

theorem inDegree_transport (E F : Digraph V) (x : V) (e : V ≃ V)
    (he : ∀ y, F y x ↔ E (e y) x) : inDegree F x = inDegree E x :=
  Nat.card_congr (e.subtypeEquiv he)

/-- The ranking excludes every nonempty directed closed walk. -/
theorem ranked_no_cycle (E : Digraph V) (hr : Ranked E) (x : V) :
    ¬ Relation.TransGen E x x := by
  obtain ⟨r, hr⟩ := hr
  have path_lt : ∀ {a b}, Relation.TransGen E a b → r a < r b := by
    intro a b hab
    induction hab with
    | single he => exact hr _ _ he
    | tail _ he ih => exact lt_trans ih (hr _ _ he)
  intro hx
  exact (Nat.lt_irrefl (r x)) (path_lt hx)

/-- A precedence constraint is feasible exactly when there is no reverse path. -/
theorem precedence_iff (E : Digraph V) (hr : Ranked E) (x y : V) :
    (∃ r : V → ℕ, (∀ i j, E i j → r i < r j) ∧ r x < r y) ↔
      ¬ Relation.ReflTransGen E y x := by
  classical
  constructor
  · rintro ⟨r, he, hxy⟩ h
    have mono : ∀ z, Relation.ReflTransGen E y z → r y ≤ r z := by
      intro z hz
      induction hz with
      | refl => exact le_rfl
      | tail _ e ih => exact ih.trans (he _ _ e).le
    exact hxy.not_ge (mono x h)
  · intro h
    obtain ⟨r, he⟩ := hr
    let s := fun i => if Relation.ReflTransGen E y i then r i + r x + 1 else r i
    refine ⟨s, ?_, ?_⟩
    · intro i j hij
      have lt := he i j hij
      by_cases hi : Relation.ReflTransGen E y i
      · simp only [s, ite_eq_left hi, ite_eq_left (hi.tail hij)]
        omega
      · simp only [s, ite_eq_right hi]
        split <;> omega
    · simp only [s, ite_eq_right h, ite_eq_left (Relation.ReflTransGen.refl : Relation.ReflTransGen E y y)]
      omega

namespace Rooted

variable {A : Type*}

/-- The intrinsic ranking and binary degrees imply that every vertex is
    reached from the designated root; reachability is not an assumed field. -/
theorem root_reaches (G : Rooted V A) (v : V) (hG : G.IsTierOne v) (x : V) :
    Relation.ReflTransGen G.edge G.root x := by
  obtain ⟨⟨r, hr⟩, hs⟩ := hG
  rcases hs with ⟨hrv, hlabelRoot, hlabelV, hinRoot, houtRoot, hinV, houtV, hrest, hlabels⟩
  have predecessor : ∀ y, y ≠ G.root → ∃ z, G.edge z y := by
    intro y hy
    have hpos : 0 < inDegree G.edge y := by
      by_cases hyv : y = v
      · simp [hyv, hinV]
      · rw [(hrest y hy hyv).1]
        decide
    have hcard : 0 < Nat.card {z // G.edge z y} := hpos
    obtain ⟨⟨z, hz⟩⟩ := (Nat.card_pos_iff.mp hcard).1
    exact ⟨z, hz⟩
  have reaches : ∀ n, ∀ y, r y = n → Relation.ReflTransGen G.edge G.root y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hy
      by_cases hyr : y = G.root
      · subst y
        exact .refl
      · obtain ⟨z, hz⟩ := predecessor y hyr
        have hlt : r z < n := by simpa [hy] using hr z y hz
        exact (ih (r z) hlt z rfl).tail hz
  exact reaches (r x) x rfl

theorem shape_withEdges (G : Rooted V A) (F : Digraph V) (v : V)
    (hd : ∀ x, inDegree F x = inDegree G.edge x ∧ outDegree F x = outDegree G.edge x) :
    (G.withEdges F).Shape v ↔ G.Shape v := by
  have hi : ∀ x, inDegree F x = inDegree G.edge x := fun x => (hd x).1
  have ho : ∀ x, outDegree F x = outDegree G.edge x := fun x => (hd x).2
  simp [Shape, withEdges, hi, ho]

end Rooted

namespace Port

variable (K : Digraph (Port I))

/-- The neighborhoods of the focus and the head determine the split patch. -/
theorem split_extract (E : Digraph (Port I))
    (hinv : ∀ x, E x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, E v y ↔ y = h)
    (hinh : ∀ x, E x h ↔ x = v)
    (houth : ∀ y, E h y ↔ y = a ∨ y = b) :
    E = splitBefore E := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp [splitBefore, splitContext, hinv, houtv, hinh, houth]

/-- The local neighborhoods determine the swap patch. -/
theorem swap_extract (E : Digraph (Port I))
    (hinv : ∀ x, E x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, E v y ↔ y = h)
    (houtp : ∀ y, E p y ↔ y = v ∨ y = a) :
    E = swapBefore E := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp [swapBefore, swapContext, hinv, houtv, houtp]

/-- A focus split is exactly one literal head rewiring in arbitrary background. -/
theorem split_rewire :
    headRewire (splitBefore K) u v p h h b = splitAfter K := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp [headRewire, deleteArc, splitBefore, splitAfter, splitContext]

/-- Interchanging the adjacent pendant and focus is exactly one head rewiring. -/
theorem swap_rewire :
    headRewire (swapBefore K) u v p h p a = swapAfter K := by
  funext x y
  apply propext
  cases x <;> cases y <;>
    simp [headRewire, deleteArc, swapBefore, swapAfter, swapContext]

theorem split_literal [DecidableEq I] :
    (fun x y => finished (splitBefore K) u v p h h b (reuse v x) (reuse v y)) =
      splitAfter K := by
  rw [literal_rewire_eq]
  · exact split_rewire K
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro x; cases x <;> simp [splitBefore, splitContext]
  · intro y; cases y <;> simp [splitBefore, splitContext]

theorem swap_literal [DecidableEq I] :
    (fun x y => finished (swapBefore K) u v p h p a (reuse v x) (reuse v y)) =
      swapAfter K := by
  rw [literal_rewire_eq]
  · exact swap_rewire K
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro x; cases x <;> simp [swapBefore, swapContext]
  · intro y; cases y <;> simp [swapBefore, swapContext]

theorem split_radius :
    withinTwo (subdivide (deleteArc (splitBefore K) u v) h b) (some v) none := by
  refine Or.inr (Or.inr ⟨some h, ?_, ?_⟩)
  · simp [adjacent, subdivide, deleteArc, splitBefore, splitContext]
  · simp

theorem swap_radius :
    withinTwo (subdivide (deleteArc (swapBefore K) u v) p a) (some v) none := by
  refine Or.inr (Or.inr ⟨some p, ?_, ?_⟩)
  · simp [adjacent, subdivide, deleteArc, swapBefore, swapContext]
  · simp

theorem split_ranked [DecidableEq I] (hr : Ranked (splitBefore K)) :
    Ranked (splitAfter K) := by
  obtain ⟨r, hr⟩ := hr
  have huv := hr u v (by simp [splitBefore])
  have hpv := hr p v (by simp [splitBefore])
  have hvh := hr v h (by simp [splitBefore])
  have hha := hr h a (by simp [splitBefore])
  have hhb := hr h b (by simp [splitBefore])
  let s := Equiv.swap (v : Port I) h
  refine ⟨fun x => r (s x), ?_⟩
  intro x y he
  rcases he with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hx : s x = x := Equiv.swap_apply_of_ne_of_ne he.2.1 he.2.2.1
    have hy : s y = y := Equiv.swap_apply_of_ne_of_ne he.2.2.2.1 he.2.2.2.2
    simpa [hx, hy] using hr x y (Or.inl he)
  · simpa [s, Equiv.swap_apply_def] using lt_trans huv hvh
  · simpa [s, Equiv.swap_apply_def] using hpv
  · simpa [s, Equiv.swap_apply_def] using hvh
  · simpa [s, Equiv.swap_apply_def] using lt_trans hvh hha
  · simpa [s, Equiv.swap_apply_def] using hhb

/-- The swap preserves a ranking that puts the head before the pendant root. -/
theorem swap_ranked (r : Port I → ℕ)
    (hr : ∀ x y, swapBefore K x y → r x < r y) (hva : r v < r a) :
    Ranked (swapAfter K) := by
  refine ⟨r, ?_⟩
  intro x y he
  rcases he with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hr x y (Or.inl he)
  · exact hr u v (by simp [swapBefore])
  · exact hr p v (by simp [swapBefore])
  · exact lt_trans (hr p v (by simp [swapBefore])) (hr v h (by simp [swapBefore]))
  · exact hva

theorem split_out_transport [DecidableEq I] (x y : Port I) :
    splitAfter K x y ↔ splitBefore K x (splitOutPerm x y) := by
  cases x <;> cases y <;>
    simp [splitAfter, splitBefore, splitContext, splitOutPerm, Equiv.swap_apply_def]

theorem split_in_transport [DecidableEq I] (x y : Port I) :
    splitAfter K y x ↔ splitBefore K (splitInPerm x y) x := by
  cases x <;> cases y <;>
    simp [splitAfter, splitBefore, splitContext, splitInPerm, Equiv.swap_apply_def]

theorem swap_out_transport [DecidableEq I] (x y : Port I) :
    swapAfter K x y ↔ swapBefore K x (swapOutPerm x y) := by
  cases x <;> cases y <;>
    simp [swapAfter, swapBefore, swapContext, swapOutPerm, Equiv.swap_apply_def]

theorem swap_in_transport [DecidableEq I] (x y : Port I) :
    swapAfter K y x ↔ swapBefore K (swapInPerm x y) x := by
  cases x <;> cases y <;>
    simp [swapAfter, swapBefore, swapContext, swapInPerm, Equiv.swap_apply_def]

/-- The realization preserves every vertex's incoming and outgoing degrees. -/
theorem split_degrees [DecidableEq I] (x : Port I) :
    inDegree (splitAfter K) x = inDegree (splitBefore K) x ∧
      outDegree (splitAfter K) x = outDegree (splitBefore K) x :=
  ⟨inDegree_transport _ _ x (splitInPerm x) (split_in_transport K x),
    outDegree_transport _ _ x (splitOutPerm x) (split_out_transport K x)⟩

theorem swap_degrees [DecidableEq I] (x : Port I) :
    inDegree (swapAfter K) x = inDegree (swapBefore K) x ∧
      outDegree (swapAfter K) x = outDegree (swapBefore K) x :=
  ⟨inDegree_transport _ _ x (swapInPerm x) (swap_in_transport K x),
    outDegree_transport _ _ x (swapOutPerm x) (swap_out_transport K x)⟩

theorem split_exterior (x y : Port I) (hxp : x ≠ p) (hxv : x ≠ v) (hxh : x ≠ h) :
    splitAfter K x y ↔ splitBefore K x y := by
  cases x <;> cases y <;> simp_all [splitAfter, splitBefore, splitContext]

theorem swap_exterior (x y : Port I) (hxp : x ≠ p) (hxv : x ≠ v) :
    swapAfter K x y ↔ swapBefore K x y := by
  cases x <;> cases y <;> simp_all [swapAfter, swapBefore, swapContext]

/-- A split realizes a legal literal distance-1 head move of actual finite
    binary rooted graphs, preserving the fixed root and every leaf label. -/
theorem split_headMove {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hE : G.edge = splitBefore K) (hG : G.IsTierOne v) :
    Rooted.HeadMove G (G.withEdges (splitAfter K)) := by
  have hd : ∀ x, inDegree (splitAfter K) x = inDegree G.edge x ∧
      outDegree (splitAfter K) x = outDegree G.edge x := by
    simpa [hE] using split_degrees K
  have hH : (G.withEdges (splitAfter K)).IsTierOne v := by
    refine ⟨split_ranked K ?_, (Rooted.shape_withEdges G _ v hd).mpr hG.2⟩
    simpa [hE] using hG.1
  refine ⟨rfl, rfl, u, v, p, h, h, b, hG, hH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [hE, deleteArc, splitBefore, splitContext]
  · intro x; cases x <;> simp [hE, splitBefore, splitContext]
  · intro y; cases y <;> simp [hE, splitBefore, splitContext]
  · simpa [Rooted.withEdges, hE] using (split_literal K).symm
  · simpa [hE] using split_radius K

/-- The adjacent-side swap realizes a legal move under an explicit increasing
    ranking that places both pendant roots below the reticulation. -/
theorem swap_headMove {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hE : G.edge = swapBefore K) (hG : G.IsTierOne v)
    (r : Port I → ℕ) (hr : ∀ x y, G.edge x y → r x < r y) (hva : r v < r a) :
    Rooted.HeadMove G (G.withEdges (swapAfter K)) := by
  have hd : ∀ x, inDegree (swapAfter K) x = inDegree G.edge x ∧
      outDegree (swapAfter K) x = outDegree G.edge x := by
    simpa [hE] using swap_degrees K
  have hH : (G.withEdges (swapAfter K)).IsTierOne v := by
    refine ⟨swap_ranked K r ?_ hva, (Rooted.shape_withEdges G _ v hd).mpr hG.2⟩
    simpa [hE] using hr
  refine ⟨rfl, rfl, u, v, p, h, p, a, hG, hH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [hE, deleteArc, swapBefore, swapContext]
  · intro x; cases x <;> simp [hE, swapBefore, swapContext]
  · intro y; cases y <;> simp [hE, swapBefore, swapContext]
  · simpa [Rooted.withEdges, hE] using (swap_literal K).symm
  · simpa [hE] using swap_radius K

/-- Raw-graph split soundness with neighborhood hypotheses, rather than an
    assumed normal-form/graph correspondence. -/
theorem split_from_neighborhood {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (hinh : ∀ x, G.edge x h ↔ x = v)
    (houth : ∀ y, G.edge h y ↔ y = a ∨ y = b) :
    Rooted.HeadMove G (G.withEdges (splitAfter G.edge)) :=
  split_headMove G.edge G (split_extract G.edge hinv houtv hinh houth) hG

/-- Raw-graph swap soundness with the explicit pendant-frontier ranking. -/
theorem swap_from_neighborhood {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (houtp : ∀ y, G.edge p y ↔ y = v ∨ y = a)
    (r : Port I → ℕ) (hr : ∀ x y, G.edge x y → r x < r y) (hva : r v < r a) :
    Rooted.HeadMove G (G.withEdges (swapAfter G.edge)) :=
  swap_headMove G.edge G (swap_extract G.edge hinv houtv houtp) hG r hr hva

/-- Reachability from the pendant root decides the literal swap. -/
theorem swap_iff_no_path {A : Type*} [Fintype I] [DecidableEq I]
    (G : Rooted (Port I) A) (hG : G.IsTierOne v)
    (hinv : ∀ x, G.edge x v ↔ x = u ∨ x = p)
    (houtv : ∀ y, G.edge v y ↔ y = h)
    (houtp : ∀ y, G.edge p y ↔ y = v ∨ y = a) :
    Rooted.HeadMove G (G.withEdges (swapAfter G.edge)) ↔
      ¬ Relation.ReflTransGen G.edge a v := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, hout, _⟩
    obtain ⟨r, hr⟩ := hG.1
    obtain ⟨s, hs⟩ : Ranked (swapAfter G.edge) := hout.1
    have hpa := hr p a ((houtp a).2 (Or.inr rfl))
    have hva := hs v a (by simp [swapAfter])
    have path : ∀ y, Relation.ReflTransGen G.edge a y → r a ≤ r y ∧ s v < s y := by
      intro y hy
      induction hy with
      | refl => exact ⟨le_rfl, hva⟩
      | @tail x y _ e ih =>
        have xp : x ≠ p := fun eq => hpa.not_ge (eq ▸ ih.1)
        have xv : x ≠ v := fun eq => (Nat.lt_irrefl (s v)) (eq ▸ ih.2)
        have move : swapAfter G.edge x y := by
          by_cases yv : y = v
          · subst y
            exact Or.inr (Or.inl ⟨((hinv x).mp e).resolve_right xp, rfl⟩)
          · exact Or.inl ⟨e, xp, xv, yv⟩
        exact ⟨ih.1.trans (hr x y e).le, ih.2.trans (hs x y move)⟩
    exact fun hv => (Nat.lt_irrefl (s v)) (path v hv).2
  · intro no
    obtain ⟨r, hr, hva⟩ := (precedence_iff G.edge hG.1 v a).mpr no
    exact swap_from_neighborhood G hG hinv houtv houtp r hr hva

end Port
end HeadComponents.Literal
