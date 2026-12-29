import IntegerPAM.Dominance

noncomputable section
namespace IntegerPAM

/-- The complete canonical alignment graph is one instance: each nonempty column
advances the consumed-residue count, and pairwise affine history is part of V. -/
structure PolynomialDAG.{u} (V : Type u) where
  edge : V → V → ExpPoly → Prop
  terminal : V → Prop
  rank : V → ℕ
  descends : ∀ {v u w}, edge v u w → rank u < rank v

inductive Path.{u} {V : Type u} (G : PolynomialDAG V) : V → Type u
  | nil (v : V) (h : G.terminal v) : Path G v
  | cons {v u : V} (w : ExpPoly) (h : G.edge v u w) (p : Path G u) : Path G v

 def pathPoly.{u} {V : Type u} {G : PolynomialDAG V} {v : V} : Path G v → ExpPoly
  | .nil _ _ => 1
  | .cons w _ p => w * pathPoly p

 def TightPath.{u} {V : Type u} {G : PolynomialDAG V} (F : V → ExpPoly) {v : V} :
    Path G v → Prop
  | .nil _ _ => True
  | @Path.cons _ _ v u w _ p => w * F u = F v ∧ TightPath F p

 def ScalarTightPath.{u} {V : Type u} {G : PolynomialDAG V} (F : V → ExpPoly)
    (n : ℕ) {v : V} : Path G v → Prop
  | .nil _ _ => True
  | @Path.cons _ _ v u w _ p =>
      eval w n * eval (F u) n = eval (F v) n ∧ ScalarTightPath F n p

 theorem bellman_bound {V : Type*} (G : PolynomialDAG V) (F : V → ExpPoly) (n : ℕ)
    (ht : ∀ v, G.terminal v → eval (F v) n = 1)
    (hw : ∀ v u w, G.edge v u w → 0 ≤ eval w n)
    (hl : ∀ v u w, G.edge v u w → eval w n * eval (F u) n ≤ eval (F v) n)
    {v : V} (p : Path G v) : eval (pathPoly p) n ≤ eval (F v) n := by
  induction p with
  | nil v hv => simp [pathPoly, ht v hv]
  | @cons v u w he p ih =>
      simp only [pathPoly, eval_mul]
      exact (mul_le_mul_of_nonneg_left ih (hw v u w he)).trans (hl v u w he)

/-- Strictly positive edges, not merely nonnegative edges, preserve all ties. -/
 theorem bellman_equality {V : Type*} (G : PolynomialDAG V) (F : V → ExpPoly) (n : ℕ)
    (ht : ∀ v, G.terminal v → eval (F v) n = 1)
    (hw : ∀ v u w, G.edge v u w → 0 < eval w n)
    (hl : ∀ v u w, G.edge v u w → eval w n * eval (F u) n ≤ eval (F v) n)
    {v : V} (p : Path G v) :
    eval (pathPoly p) n = eval (F v) n ↔ ScalarTightPath F n p := by
  induction p with
  | nil v hv => simp [pathPoly, ScalarTightPath, ht v hv]
  | @cons v u w he p ih =>
      simp only [pathPoly, eval_mul, ScalarTightPath]
      have hpos := hw v u w he
      have hb := bellman_bound G F n ht (fun v u w he => (hw v u w he).le) hl p
      have hedeg := hl v u w he
      constructor
      · intro heq
        have hmul := mul_le_mul_of_nonneg_left hb hpos.le
        have htight : eval w n * eval (F u) n = eval (F v) n := by linarith
        have hchild : eval (pathPoly p) n = eval (F u) n := by nlinarith
        exact ⟨htight, ih.mp hchild⟩
      · rintro ⟨htight, htail⟩
        rw [ih.mpr htail]
        exact htight

/-- A terminal value and one symbolic tight successor at every other state give
an actual realizing path; attainment is not assumed as an oracle. -/
 theorem bellman_attainment {V : Type*} (G : PolynomialDAG V) (F : V → ExpPoly)
    (ht : ∀ v, G.terminal v → F v = 1)
    (next : ∀ v, ¬G.terminal v → ∃ u w, G.edge v u w ∧ w * F u = F v)
    (v : V) : ∃ p : Path G v, pathPoly p = F v := by
  have h : ∀ k : ℕ, ∀ v : V, G.rank v = k → ∃ p : Path G v, pathPoly p = F v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro v hv
        by_cases hvterm : G.terminal v
        · exact ⟨.nil v hvterm, (ht v hvterm).symm⟩
        · obtain ⟨u, w, he, heq⟩ := next v hvterm
          have hless : G.rank u < k := by simpa only [hv] using G.descends he
          obtain ⟨p, hp⟩ := ih (G.rank u) hless u rfl
          exact ⟨.cons w he p, by simpa [pathPoly, hp] using heq⟩
  exact h (G.rank v) v rfl

/-- A local margin is zero as a polynomial, or is certified strictly positive. -/
 def MarginCertified (f : ExpPoly) (N : ℕ) : Prop :=
  f = 0 ∨ ∃ c : TailCertificate f, c.start ≤ N ∧ 0 < f.coeff c.root

 theorem margin_sound (f : ExpPoly) (N n : ℕ) (h : MarginCertified f N) (hn : N ≤ n) :
    0 ≤ eval f n ∧ (eval f n = 0 ↔ f = 0) := by
  rcases h with hz | ⟨c, hc, ha⟩
  · simp [hz]
  · have hp : 0 < eval f n := (tail_sign f c n (hc.trans hn)).1.mpr ha
    have hf : f ≠ 0 := by
      intro hz
      simpa [hz] using ha
    exact ⟨hp.le, iff_of_false (ne_of_gt hp) hf⟩

/-- The checker conditions imply the complete optimal-path description after N. -/
 theorem tail_bellman {V : Type*} (G : PolynomialDAG V) (F : V → ExpPoly) (N : ℕ)
    (ht : ∀ v, G.terminal v → F v = 1)
    (next : ∀ v, ¬G.terminal v → ∃ u w, G.edge v u w ∧ w * F u = F v)
    (hw : ∀ n, N ≤ n → ∀ v u w, G.edge v u w → 0 < eval w n)
    (hm : ∀ v u w, G.edge v u w → MarginCertified (F v - w * F u) N)
    (n : ℕ) (hn : N ≤ n) (v : V) :
    (∃ p : Path G v, eval (pathPoly p) n = eval (F v) n) ∧
    (∀ p : Path G v, eval (pathPoly p) n ≤ eval (F v) n) ∧
    (∀ p : Path G v, eval (pathPoly p) n = eval (F v) n ↔ TightPath F p) := by
  have htval : ∀ v, G.terminal v → eval (F v) n = 1 := by
    intro v hv
    simp [ht v hv]
  have hlocal : ∀ v u w, G.edge v u w →
      eval w n * eval (F u) n ≤ eval (F v) n := by
    intro v u w he
    have h := (margin_sound _ N n (hm v u w he) hn).1
    simpa only [eval_sub, eval_mul, sub_nonneg] using h
  have heq : ∀ v u w, G.edge v u w →
      (eval w n * eval (F u) n = eval (F v) n ↔ w * F u = F v) := by
    intro v u w he
    have h := (margin_sound _ N n (hm v u w he) hn).2
    rw [eval_sub, eval_mul, sub_eq_zero, sub_eq_zero] at h
    exact ⟨fun heq => (h.mp heq.symm).symm, fun heq => (h.mpr heq.symm).symm⟩
  obtain ⟨p, hp⟩ := bellman_attainment G F ht next v
  refine ⟨⟨p, congrArg (fun f => eval f n) hp⟩,
    fun p => bellman_bound G F n htval (fun v u w he => (hw n hn v u w he).le) hlocal p, ?_⟩
  clear p hp
  intro p
  rw [bellman_equality G F n htval (hw n hn) hlocal p]
  induction p with
  | nil v hv => rfl
  | @cons v u w he p ih =>
      exact and_congr (heq v u w he) ih

end IntegerPAM
