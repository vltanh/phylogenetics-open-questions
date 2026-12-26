import BookMedian.Walks

noncomputable section
open scoped BigOperators
namespace BookMedian.Global

variable {E I : Type*} [Fintype E] [Fintype I]
variable {bad : E → E → Prop} {data : I → Vec E} {M : Vec E} {L : ℕ}
variable {z : Masks E I L} {s : State E I L}

def feasibleWalk (h : Feasible bad data M L z s) (i : I) : Walk bad L where
  vertex := node s i
  nonneg := fun t e => (h.bounded (.inr (.inl (i, t, e)))).1
  compatible := by
    intro t e f hef
    rcases h.masks i t e f hef with he | hf
    · left
      have hl := h.left i t e
      have hr := h.right i t e
      simp only [maskCap, he, Bool.false_eq_true, ↓reduceIte] at hl hr
      exact ⟨le_antisymm hl ((h.bounded (.inr (.inl (i, t.castSucc, e)))).1),
        le_antisymm hr ((h.bounded (.inr (.inl (i, t.succ, e)))).1)⟩
    · right
      have hl := h.left i t f
      have hr := h.right i t f
      simp only [maskCap, hf, Bool.false_eq_true, ↓reduceIte] at hl hr
      exact ⟨le_antisymm hl ((h.bounded (.inr (.inl (i, t.castSucc, f)))).1),
        le_antisymm hr ((h.bounded (.inr (.inl (i, t.succ, f)))).1)⟩

theorem feasible_center_inBox (h : Feasible bad data M L z s) : InBox M (center s) :=
  fun e => h.bounded (.inl e)

theorem feasible_center_admissible [Nonempty I] (hL : 0 < L)
    (h : Feasible bad data M L z s) : Admissible bad (center s) := by
  refine ⟨fun e => (h.bounded (.inl e)).1, ?_⟩
  intro e f hef
  let i : I := Classical.choice inferInstance
  have hc := (feasibleWalk h i).compatible ⟨0, hL⟩ e f hef
  change (node s i 0 e = 0 ∧ _) ∨ (node s i 0 f = 0 ∧ _) at hc
  rw [h.first i] at hc
  exact hc.elim (fun he => Or.inl he.1) (fun hf => Or.inr hf.1)

theorem program_sound {weight : I → ℝ} (hw : ∀ i, 0 ≤ weight i)
    (h : Feasible bad data M L z s) :
    medianLoss bad data weight (center s) ≤ objective weight s := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have hd := intrinsic_le_walk (feasibleWalk h i)
  have h0 : (feasibleWalk h i).start = center s := h.first i
  have h1 : (feasibleWalk h i).finish = data i := h.last i
  rw [h0, h1] at hd
  exact hd.trans (Finset.sum_le_sum fun t _ => h.soc i t)

/-- Endpoint-preserving coordinate clipping retains the exact geodesic
length: metric soundness supplies the reverse inequality. -/
theorem bounded_geodesic (short : ShortGeodesics bad L)
    (hM : ∀ e, 0 ≤ M e) {x y : Vec E}
    (hx : Admissible bad x) (hy : Admissible bad y)
    (hxb : InBox M x) (hyb : InBox M y) :
    ∃ p : Walk bad L, p.start = x ∧ p.finish = y ∧
      p.length = intrinsic bad x y ∧ ∀ t, InBox M (p.vertex t) := by
  obtain ⟨q, hq0, hq1, hql⟩ := short x y hx hy
  let p := clipWalk M hM q
  have hp0 : p.start = x := by
    change clip M q.start = x
    rw [hq0, clip_fixed hxb]
  have hp1 : p.finish = y := by
    change clip M q.finish = y
    rw [hq1, clip_fixed hyb]
  refine ⟨p, hp0, hp1, le_antisymm ?_ ?_, ?_⟩
  · exact (clip_walk_length M hM q).trans_eq hql
  · have h := intrinsic_le_walk p
    simpa only [hp0, hp1] using h
  · exact fun t => clip_inBox hM (q.nonneg t)

def stateFromWalks (x : Vec E) (p : I → Walk bad L) : State E I L
  | .inl e => x e
  | .inr (.inl (i, t, e)) => (p i).vertex t e
  | .inr (.inr (i, t)) => eNorm ((p i).vertex t.succ - (p i).vertex t.castSucc)

def masksFromWalks (p : I → Walk bad L) : Masks E I L := by
  classical
  exact fun i t e => decide ((p i).vertex t.castSucc e ≠ 0 ∨ (p i).vertex t.succ e ≠ 0)

theorem walks_model_feasible {x : Vec E} (hxb : InBox M x)
    (p : I → Walk bad L) (hp0 : ∀ i, (p i).start = x)
    (hp1 : ∀ i, (p i).finish = data i)
    (hpb : ∀ i t, InBox M ((p i).vertex t)) :
    Feasible bad data M L (masksFromWalks p) (stateFromWalks x p) := by
  classical
  constructor
  · intro v
    rcases v with e | v
    · exact hxb e
    · rcases v with ⟨i, t, e⟩ | ⟨i, t⟩
      · exact hpb i t e
      · exact ⟨eNorm_nonneg _, eNorm_box_bound (hpb i t.castSucc) (hpb i t.succ)⟩
  · intro i t e f hef
    rcases (p i).compatible t e f hef with he | hf
    · left
      simp [masksFromWalks, he.1, he.2]
    · right
      simp [masksFromWalks, hf.1, hf.2]
  · exact hp0
  · exact hp1
  · intro i t e
    change (p i).vertex t.castSucc e ≤
      if decide ((p i).vertex t.castSucc e ≠ 0 ∨ (p i).vertex t.succ e ≠ 0) then M e else 0
    by_cases he : (p i).vertex t.castSucc e = 0
    · by_cases hf : (p i).vertex t.succ e = 0
      · simp [he, hf]
      · simpa [he, hf] using (hpb i t.castSucc e).1.trans (hpb i t.castSucc e).2
    · simpa [he] using (hpb i t.castSucc e).2
  · intro i t e
    change (p i).vertex t.succ e ≤
      if decide ((p i).vertex t.castSucc e ≠ 0 ∨ (p i).vertex t.succ e ≠ 0) then M e else 0
    by_cases hf : (p i).vertex t.succ e = 0
    · by_cases he : (p i).vertex t.castSucc e = 0
      · simp [he, hf]
      · simpa [he, hf] using (hpb i t.succ e).1.trans (hpb i t.succ e).2
    · simpa [hf] using (hpb i t.succ e).2
  · intro i t
    exact le_rfl

/-- Exact lift of every bounded median competitor; no optimizer is supplied
as a hypothesis.  The only metric background is `ShortGeodesics`. -/
theorem program_complete (short : ShortGeodesics bad L)
    (hM : ∀ e, 0 ≤ M e) (hd : ∀ i, Admissible bad (data i))
    (hdb : ∀ i, InBox M (data i)) (x : Vec E)
    (hx : Admissible bad x) (hxb : InBox M x) (weight : I → ℝ) :
    ∃ z s, Feasible bad data M L z s ∧ center s = x ∧
      objective weight s = medianLoss bad data weight x := by
  classical
  have hp := fun i => bounded_geodesic short hM hx (hd i) hxb (hdb i)
  choose p hp0 hp1 hpl hpb using hp
  refine ⟨masksFromWalks p, stateFromWalks x p,
    walks_model_feasible hxb p hp0 hp1 hpb, rfl, ?_⟩
  change (∑ i, weight i * (p i).length) =
    ∑ i, weight i * intrinsic bad x (data i)
  exact Finset.sum_congr rfl fun i _ => congrArg (weight i * ·) (hpl i)

theorem zero_cap_coordinates (h : Feasible bad data M L z s) (e : E)
    (he : M e = 0) : center s e = 0 ∧ ∀ i t, node s i t e = 0 := by
  constructor
  · have hb := h.bounded (.inl e)
    change 0 ≤ center s e ∧ center s e ≤ M e at hb
    rw [he] at hb
    exact le_antisymm hb.2 hb.1
  · intro i t
    have hb := h.bounded (.inr (.inl (i, t, e)))
    change 0 ≤ node s i t e ∧ node s i t e ≤ M e at hb
    rw [he] at hb
    exact le_antisymm hb.2 hb.1

end BookMedian.Global
end
