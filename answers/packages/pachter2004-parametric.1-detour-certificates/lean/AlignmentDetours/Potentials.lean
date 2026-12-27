module
public import AlignmentDetours.Separation

public section

namespace AlignmentDetours

theorem coordinate_arc_telescopes {J V : Type} [Fintype J]
    (edge : V → V → Prop) (label : V → V → Summary J) (w : J → ℝ)
    (s : V) (j : J) (L : ℕ) (p : V × ℕ → ℝ)
    (hnonneg : ∀ u v, edge u v → 0 ≤ label u v j)
    (hp : ∀ u v, Relation.ReflTransGen (coordinateArc edge label j L) (s,0) u →
      coordinateArc edge label j L u v → p v ≤ p u + cost w (liftedLabel label u v))
    (start t : V) (h : List V) (n : ℕ)
    (walk : AlignmentPath edge start t (start :: h))
    (reach : Relation.ReflTransGen (coordinateArc edge label j L) (s,0) (start,n))
    (bound : (n : ℤ) + pathCount label (start :: h) j ≤ L) :
    let terminal := (t, ((n : ℤ) + pathCount label (start :: h) j).toNat)
    Relation.ReflTransGen (coordinateArc edge label j L) (s,0) terminal ∧
      p terminal ≤ p (start,n) + cost w (pathCount label (start :: h)) := by
  induction h generalizing start n with
  | nil =>
      have ht : start = t := Option.some.inj (by simpa using walk.2.1)
      subst t
      simpa [pathCount, cost] using reach
  | cons nxt tail ih =>
      obtain ⟨hedge, hwalk⟩ := walk.2.2
      have ha : 0 ≤ label start nxt j := hnonneg start nxt hedge
      have nonneg (u : V) (suffix : List V) (h : Walk edge (u::suffix)) :
          0 ≤ pathCount label (u::suffix) j := by
        induction suffix generalizing u with
        | nil => simp [pathCount]
        | cons v tail ih =>
            have ⟨he, hl⟩ := h
            change 0 ≤ label u v j + pathCount label (v::tail) j
            exact add_nonneg (hnonneg u v he) (ih v hl)
      have rest := nonneg nxt tail hwalk
      let nn := ((n : ℤ) + label start nxt j).toNat
      have hnn : (nn : ℤ) = (n : ℤ) + label start nxt j :=
        Int.toNat_of_nonneg (by omega)
      change (n : ℤ) + (label start nxt j + pathCount label (nxt::tail) j) ≤ L at bound
      have step : coordinateArc edge label j L (start,n) (nxt,nn) :=
        ⟨hedge,hnn,by omega⟩
      have hb : (nn : ℤ) + pathCount label (nxt::tail) j ≤ L := by omega
      have hpath : AlignmentPath edge nxt t (nxt::tail) := ⟨rfl, by simpa using walk.2.1, hwalk⟩
      obtain ⟨hr, he⟩ := ih nxt nn hpath (reach.tail step) hb
      have eq : ((nn : ℤ) + pathCount label (nxt::tail) j).toNat =
          ((n : ℤ) + pathCount label (start::nxt::tail) j).toNat := by
        congr 1
        change (nn : ℤ) + _ = (n : ℤ) + (label start nxt j + _)
        omega
      refine ⟨eq ▸ hr, ?_⟩
      change p (t, _) ≤ p (start,n) + cost w (label start nxt + pathCount label (nxt::tail))
      rw [← eq, cost_add]
      have hf := hp (start,n) (nxt,nn) reach step
      change p (nxt,nn) ≤ p (start,n) + cost w (label start nxt) at hf
      linarith

theorem coordinate_potentials_imply_margin {J V : Type} [Fintype J]
    (edge : V → V → Prop) (label : V → V → Summary J) (w : J → ℝ)
    (s t : V) (chosen : List V) (L : ℕ)
    (hnonneg : ∀ u v j, edge u v → 0 ≤ label u v j)
    (hbounded : ∀ h j, AlignmentPath edge s t h → pathCount label h j ≤ (L : ℤ))
    (hpot : ∀ j, ∃ p : V × ℕ → ℝ, p (s, 0) = 0 ∧
      (∀ u v, Relation.ReflTransGen (coordinateArc edge label j L) (s, 0) u →
        coordinateArc edge label j L u v → p v ≤ p u + cost w (liftedLabel label u v)) ∧
      (∀ k, Relation.ReflTransGen (coordinateArc edge label j L) (s, 0) (t, k) →
        (k : ℤ) ≠ pathCount label chosen j → cost w (pathCount label chosen) + 1 ≤ p (t,k))) :
    ∀ h, AlignmentPath edge s t h → pathCount label h ≠ pathCount label chosen →
      cost w (pathCount label chosen) + 1 ≤ cost w (pathCount label h) := by
  intro h hv hd
  have hex : ∃ j, pathCount label h j ≠ pathCount label chosen j := by
    by_contra! e
    exact hd (funext e)
  obtain ⟨j,hj⟩ := hex
  obtain ⟨p,hs,ha,hw⟩ := hpot j
  cases h with
  | nil => simp [AlignmentPath] at hv
  | cons u h =>
      have hu : u = s := Option.some.inj (by simpa using hv.1)
      subst u
      have hn (v : V) (path : List V) (h : Walk edge (v::path)) :
          0 ≤ pathCount label (v::path) j := by
        induction path generalizing v with
        | nil => simp [pathCount]
        | cons v' tail ih =>
            exact add_nonneg (hnonneg _ _ _ h.1) (ih _ h.2)
      have h0 := hn s h hv.2.2
      obtain ⟨hr,hc⟩ := coordinate_arc_telescopes edge label w s j L p
        (fun u v hv => hnonneg u v j hv) ha s t h 0 hv .refl (by simpa using hbounded _ _ hv)
      simp only [Int.natCast_zero, zero_add, hs] at hr hc
      have hl := hw _ hr (by rw [Int.toNat_of_nonneg h0]; exact hj)
      exact hl.trans hc

end AlignmentDetours
