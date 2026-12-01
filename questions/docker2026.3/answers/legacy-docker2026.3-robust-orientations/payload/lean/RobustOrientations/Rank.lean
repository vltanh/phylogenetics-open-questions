import RobustOrientations.Subdivision
import RobustOrientations.Path

namespace RobustOrientations

variable {V E : Type} (G : Graph V E) (n : ℕ)

/-- A replacement path constrains its endpoints only when every edge has the same direction. -/
def Constraints (b : SubEdge E n → Bool) (r : V → ℚ) : Prop :=
  ∀ e, ((∀ i : Fin (n + 1), b (e, i) = false) → r (G.left e) < r (G.right e)) ∧
    ((∀ i : Fin (n + 1), b (e, i) = true) → r (G.right e) < r (G.left e))

theorem ranked_subdivide_iff (b : SubEdge E n → Bool) :
    Ranked (subdivide G n) b ↔ ∃ r : V → ℚ, Constraints G n b r := by
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨fun v => R (Sum.inl v), fun e => ⟨?_, ?_⟩⟩
    · intro hF
      have h := endpoint_lt (n + 1) (by omega) (fun i => R (vertex G n e i)) (by
        intro i hi
        simpa [Graph.tail, Graph.head, subdivide, hF ⟨i, hi⟩] using hR (e, ⟨i, hi⟩))
      simpa using h
    · intro hB
      have h := endpoint_lt (n + 1) (by omega) (fun i => -R (vertex G n e i)) (by
        intro i hi
        have hh := hR (e, ⟨i, hi⟩)
        simpa [Graph.tail, Graph.head, subdivide, hB ⟨i, hi⟩] using hh)
      simpa using h
  · rintro ⟨r, hr⟩
    have hp : ∀ e, ∃ p : ℕ → ℚ, p 0 = r (G.left e) ∧ p (n + 1) = r (G.right e) ∧
        ∀ i, (hi : i < n + 1) → Step (b (e, ⟨i, hi⟩)) (p i) (p (i + 1)) := by
      intro e
      let bits : ℕ → Bool := fun i => if hi : i < n + 1 then b (e, ⟨i, hi⟩) else false
      obtain ⟨p, hp0, hpend, hps⟩ := interpolate (n + 1) (by omega) bits
        (r (G.left e)) (r (G.right e))
        (by intro h; apply (hr e).1; intro i; simpa [bits, i.isLt] using h i.val i.isLt)
        (by intro h; apply (hr e).2; intro i; simpa [bits, i.isLt] using h i.val i.isLt)
      refine ⟨p, hp0, hpend, ?_⟩
      intro i hi
      simpa [bits, hi] using hps i hi
    let p : E → ℕ → ℚ := fun e => Classical.choose (hp e)
    have hp0 (e : E) : p e 0 = r (G.left e) := (Classical.choose_spec (hp e)).1
    have hpend (e : E) : p e (n + 1) = r (G.right e) :=
      (Classical.choose_spec (hp e)).2.1
    have hps (e : E) (i : ℕ) (hi : i < n + 1) :
        Step (b (e, ⟨i, hi⟩)) (p e i) (p e (i + 1)) :=
      (Classical.choose_spec (hp e)).2.2 i hi
    let R : SubVertex V E n → ℚ := Sum.elim r (fun ej => p ej.1 (ej.2.val + 1))
    have hvertex : ∀ e i, i ≤ n + 1 → R (vertex G n e i) = p e i := by
      intro e i hi
      unfold vertex
      split
      · rename_i h0
        subst i
        exact (hp0 e).symm
      · rename_i h0
        split
        · change p e (i - 1 + 1) = p e i
          congr 1
          omega
        · rename_i hn
          have he : i = n + 1 := by omega
          subst i
          exact (hpend e).symm
    refine ⟨R, ?_⟩
    rintro ⟨e, i⟩
    have h := hps e i.val i.isLt
    cases hb : b (e, i)
    · simpa [Graph.tail, Graph.head, subdivide, hb, Step,
        hvertex e i.val (by omega), hvertex e (i.val + 1) (by omega)] using h
    · simpa [Graph.tail, Graph.head, subdivide, hb, Step,
        hvertex e i.val (by omega), hvertex e (i.val + 1) (by omega)] using h

theorem ranked_lift_iff (d : E → Bool) : Ranked (subdivide G n) (lift d n) ↔ Ranked G d := by
  rw [ranked_subdivide_iff]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, fun e => ?_⟩
    cases hd : d e
    · simpa [Graph.tail, Graph.head, hd] using (hr e).1 (by simp [lift, hd])
    · simpa [Graph.tail, Graph.head, hd] using (hr e).2 (by simp [lift, hd])
  · rintro ⟨r, hr⟩
    refine ⟨r, fun e => ⟨?_, ?_⟩⟩
    · intro h
      have hd : d e = false := h 0
      simpa [Graph.tail, Graph.head, hd] using hr e
    · intro h
      have hd : d e = true := h 0
      simpa [Graph.tail, Graph.head, hd] using hr e

variable [Fintype E] [DecidableEq E]

@[simp] theorem mem_fullPaths (F : Finset (SubEdge E n)) (e : E) :
    e ∈ fullPaths n F ↔ ∀ i : Fin (n + 1), (e, i) ∈ F := by
  simp [fullPaths]

theorem fullPaths_card (F : Finset (SubEdge E n)) :
    (fullPaths n F).card * (n + 1) ≤ F.card := by
  have hsub : (fullPaths n F) ×ˢ (Finset.univ : Finset (Fin (n + 1))) ⊆ F := by
    intro p hp
    exact (mem_fullPaths n F p.1).mp (Finset.mem_product.mp hp).1 p.2
  simpa using Finset.card_le_card hsub

theorem flip_fullPaths_of_uniform (d : E → Bool) (F : Finset (SubEdge E n))
    (e : E) (c : Bool) (h : ∀ i : Fin (n + 1), flip (lift d n) F (e, i) = c) :
    flip d (fullPaths n F) e = c := by
  classical
  by_cases hf : e ∈ fullPaths n F
  · have hi := (mem_fullPaths n F e).mp hf 0
    simpa [flip, lift, hf, hi] using h 0
  · have hi : ∃ i : Fin (n + 1), (e, i) ∉ F := by
      simpa only [mem_fullPaths, not_forall] using hf
    obtain ⟨i, hi⟩ := hi
    simpa [flip, lift, hf, hi] using h i

/-- A partially reversed path cannot itself force a cycle; only wholly reversed paths matter. -/
theorem ranked_partial_flip (d : E → Bool) (F : Finset (SubEdge E n))
    (h : Ranked G (flip d (fullPaths n F))) :
    Ranked (subdivide G n) (flip (lift d n) F) := by
  apply (ranked_subdivide_iff G n _).mpr
  rcases h with ⟨r, hr⟩
  refine ⟨r, fun e => ⟨?_, ?_⟩⟩
  · intro hF
    have hdir := flip_fullPaths_of_uniform n d F e false hF
    simpa [Graph.tail, Graph.head, hdir] using hr e
  · intro hB
    have hdir := flip_fullPaths_of_uniform n d F e true hB
    simpa [Graph.tail, Graph.head, hdir] using hr e

end RobustOrientations
