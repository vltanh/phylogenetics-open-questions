import IncrementHardness.Defs

namespace IncrementHardness

open Taxon

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

theorem lower_symmetric (C : Formula I J) : Symmetric (lower C) := by
  classical
  intro x y
  cases x <;> cases y <;> simp [lower, eq_comm, and_comm]

theorem lower_range (C : Formula I J) (x y : Taxon I J) :
    0 ≤ lower C x y ∧ lower C x y ≤ 20 := by
  classical
  cases x <;> cases y <;> simp only [lower] <;> (try split_ifs) <;> norm_num

theorem lower_diagonal (C : Formula I J) (x : Taxon I J) : lower C x x = 0 := by
  classical
  cases x <;> simp [lower]

theorem shift_fits {V : Type*} [DecidableEq V] (M D : V → V → ℝ) (s δ : ℝ) :
    Fits (shift s M) (shift s D) δ ↔ Fits M D δ := by
  constructor <;> intro h x y <;> specialize h x y <;>
    by_cases e : x = y <;> simp only [shift, e, if_true, if_false] at h ⊢ <;>
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem shift_symm {V : Type*} [DecidableEq V] {D : V → V → ℝ}
    (h : Symmetric D) (s : ℝ) : Symmetric (shift s D) := by
  intro x y
  by_cases e : x = y
  · subst y; rfl
  · simp [shift, e, Ne.symm e, h x y]

theorem shift_four {V : Type*} [DecidableEq V] {D : V → V → ℝ}
    (h : FourPoint D) (s : ℝ) : FourPoint (shift s D) := by
  intro a b c d hd
  rcases hd with ⟨hab,hac,had,hbc,hbd,hcd⟩
  have h' := h a b c d ⟨hab,hac,had,hbc,hbd,hcd⟩
  simp only [shift, hab, hac, had, hbc, hbd, hcd, if_false] 
  rcases le_max_iff.mp h' with h' | h'
  · exact le_max_iff.mpr (Or.inl (by linarith))
  · exact le_max_iff.mpr (Or.inr (by linarith))

-- Lemma 1 of the paper: the maximum-distance pair of false literals
-- forces a clause point to be close to the third false literal.
theorem clause_obstruction {V : Type*} (D : V → V → ℝ)
    (hs : Symmetric D) (h4 : FourPoint D) {a b c p q : V} {δ : ℝ}
    (hδ : δ < 1/2)
    (hpa : D p a ≤ 11+δ) (hpb : D p b ≤ 11+δ)
    (hqa : D q a ≤ 11+δ) (hqc : D q c ≤ 11+δ)
    (habac : D a c ≤ D a b) (habbc : D b c ≤ D a b)
    (hac : 22-2*δ ≤ D a c) (hpq : 2 ≤ D p q)
    (h₁ : Distinct4 p c a b) (h₂ : Distinct4 p q a c) : False := by
  have hpc : D p c ≤ 11+δ := by
    have h := h4 p c a b h₁
    rw [hs c b, hs c a] at h
    rcases le_max_iff.mp h with h | h <;> linarith
  have h := h4 p q a c h₂
  rcases le_max_iff.mp h with h | h <;> linarith

-- Theorem 1 (soundness): all matrices satisfying the distinct-label
-- four-point inequalities and the one-sided bounds at slack δ < 1/2
-- encode a satisfying assignment. No metric or nonnegativity hypothesis
-- is used on D.
theorem soundness (C : Formula I J) (hC : DistinctVars C)
    (D : Taxon I J → Taxon I J → ℝ) (δ : ℝ) (hδ : δ < 1/2)
    (hs : Symmetric D) (h4 : FourPoint D) (hf : Fits (lower C) D δ) :
    Satisfiable C := by
  classical
  have hvh (i : I) : 1 ≤ D root (hub i) := by
    simpa [lower] using (hf root (hub i)).1
  have hvx (i : I) (b : Bool) : D root (lit (i,b)) ≤ 11+δ := by
    have h := (hf root (lit (i,b))).2
    simp [lower] at h
    linarith
  have hhx (i : I) (b : Bool) : D (hub i) (lit (i,b)) ≤ 10+δ := by
    have h := (hf (hub i) (lit (i,b))).2
    simp [lower] at h
    linarith
  have hxx (i : I) : 20 ≤ D (lit (i,false)) (lit (i,true)) := by
    simpa [lower] using (hf (lit (i,false)) (lit (i,true))).1
  have hhh (i j : I) (hij : i ≠ j) : 2 ≤ D (hub i) (hub j) := by
    simpa [lower, hij] using (hf (hub i) (hub j)).1
  have vh_upper (i : I) : D root (hub i) ≤ 1+2*δ := by
    have h := h4 root (hub i) (lit (i,false)) (lit (i,true))
      (by simp [Distinct4])
    rcases le_max_iff.mp h with h | h
    · linarith [hvx i false, hhx i true, hxx i]
    · linarith [hvx i true, hhx i false, hxx i]
  have ex_false (i : I) : ∃ b : Bool,
      D root (lit (i,b)) ≥ D root (hub i)+10-δ := by
    have h := h4 root (hub i) (lit (i,false)) (lit (i,true))
      (by simp [Distinct4])
    rcases le_max_iff.mp h with h | h
    · exact ⟨false, by linarith [hhx i true, hxx i]⟩
    · exact ⟨true, by linarith [hhx i false, hxx i]⟩
  choose bad hb using ex_false
  let f : I → Taxon I J := fun i => lit (i,bad i)
  have cross (i j : I) (hij : i ≠ j) :
      D (f i) (hub j) ≥ D (hub i) (hub j)+10-δ := by
    have h := h4 (f i) root (hub i) (hub j) (by simp [Distinct4, f, hij])
    rw [hs (f i) root, hs (f i) (hub i)] at h
    rcases le_max_iff.mp h with h | h
    · exfalso
      have hbi := hb i
      change D root (f i) ≥ D root (hub i)+10-δ at hbi
      have hhi := hhx i (bad i)
      change D (hub i) (f i) ≤ 10+δ at hhi
      linarith [hvh i, hhh i j hij, vh_upper j]
    · have hbi := hb i
      change D root (f i) ≥ D root (hub i)+10-δ at hbi
      linarith
  have sep (i j : I) (hij : i ≠ j) :
      22-2*δ ≤ D (f i) (f j) := by
    have h := h4 (f i) (hub j) (f j) (hub i)
      (by simp [Distinct4, f, hij, Ne.symm hij])
    rw [hs (hub j) (hub i), hs (f i) (hub i)] at h
    have h₁ := cross i j hij
    have h₂ := cross j i (Ne.symm hij)
    rw [hs (hub j) (hub i)] at h₂
    have hi := hhx i (bad i)
    have hj := hhx j (bad j)
    change D (hub i) (f i) ≤ 10+δ at hi
    change D (hub j) (f j) ≤ 10+δ at hj
    rcases le_max_iff.mp h with h | h
    · linarith [hhh i j hij]
    · exfalso
      linarith [hhh i j hij]
  refine ⟨bad, ?_⟩
  intro j
  by_contra! hn
  let x : Fin 3 → Taxon I J := fun k => lit (C j k)
  let q : Fin 3 → Taxon I J := fun k => cl j k
  have hx (k : Fin 3) : x k = f (C j k).1 := by
    exact congrArg lit (Prod.ext rfl (hn k))
  have xs (k l : Fin 3) (hkl : k ≠ l) : 22-2*δ ≤ D (x k) (x l) := by
    rw [hx, hx]
    exact sep _ _ (hC j k l hkl)
  have qx (k l : Fin 3) (hkl : k ≠ l) : D (q k) (x l) ≤ 11+δ := by
    have ht : Target C j k (C j l) := ⟨l, Ne.symm hkl, rfl⟩
    have h := (hf (q k) (x l)).2
    simp [q, x, lower, ht] at h
    linarith
  have qs (k l : Fin 3) (hkl : k ≠ l) : 2 ≤ D (q k) (q l) := by
    simpa [q, lower, hkl] using (hf (q k) (q l)).1
  have xne (k l : Fin 3) (hkl : k ≠ l) : x k ≠ x l := by
    intro he
    have he' : C j k = C j l := by simpa [x] using he
    exact hC j k l hkl (congrArg Prod.fst he')
  have qne (k l : Fin 3) (hkl : k ≠ l) : q k ≠ q l := by
    simp [q, hkl]
  have qxne (k l : Fin 3) : q k ≠ x l := by simp [q, x]
  have impossible (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hmax₁ : D (x a) (x c) ≤ D (x a) (x b))
      (hmax₂ : D (x b) (x c) ≤ D (x a) (x b)) : False := by
    exact clause_obstruction D hs h4 hδ
      (qx c a (Ne.symm hac)) (qx c b (Ne.symm hbc))
      (qx b a (Ne.symm hab)) (qx b c hbc)
      hmax₁ hmax₂ (xs a c hac) (qs c b (Ne.symm hbc))
      ⟨qxne c c, qxne c a, qxne c b, xne c a (Ne.symm hac),
       xne c b (Ne.symm hbc), xne a b hab⟩
      ⟨qne c b (Ne.symm hbc), qxne c a, qxne c c,
       qxne b a, qxne b c, xne a c hac⟩
  by_cases h01_02 : D (x 0) (x 2) ≤ D (x 0) (x 1)
  · by_cases h01_12 : D (x 1) (x 2) ≤ D (x 0) (x 1)
    · exact impossible 0 1 2 (by decide) (by decide) (by decide) h01_02 h01_12
    · apply impossible 1 2 0 (by decide) (by decide) (by decide)
      · rw [hs (x 1) (x 0)]; linarith
      · rw [hs (x 2) (x 0)]; linarith
  · by_cases h02_12 : D (x 1) (x 2) ≤ D (x 0) (x 2)
    · apply impossible 0 2 1 (by decide) (by decide) (by decide)
      · linarith
      · rw [hs (x 2) (x 1)]; exact h02_12
    · apply impossible 1 2 0 (by decide) (by decide) (by decide)
      · rw [hs (x 1) (x 0)]; linarith
      · rw [hs (x 2) (x 0)]; linarith

theorem other_spec (p k : Fin 3) (h : p ≠ k) :
    other p k ≠ p ∧ other p k ≠ k := by
  fin_cases p <;> fin_cases k <;> simp_all [other]

theorem other_unique (p k t : Fin 3) (h : p ≠ k) (htp : t ≠ p) (htk : t ≠ k) :
    t = other p k := by
  fin_cases p <;> fin_cases k <;> fin_cases t <;> simp_all [other]

theorem other_injective (p k l : Fin 3) (hk : k ≠ p) (hl : l ≠ p) (hkl : k ≠ l) :
    other p k ≠ other p l := by
  fin_cases p <;> fin_cases k <;> fin_cases l <;> simp_all [other]

theorem star_symmetric (a b : Point I) : starDist a b = starDist b a := by
  unfold starDist
  by_cases h : a.1 = b.1
  · simp [h, abs_sub_comm]
  · simp [h, Ne.symm h, add_comm]

theorem star_aux (a b : Point I) (ha : 0 ≤ a.2 ∧ a.2 ≤ 2)
    (hb : 0 ≤ b.2 ∧ b.2 ≤ 2) : 0 ≤ starDist a b ∧ starDist a b ≤ 4 := by
  unfold starDist
  split_ifs
  · exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩⟩
  · exact ⟨by linarith [ha.1,hb.1], by linarith [ha.2,hb.2]⟩

-- A star of rays is a tree: a direct four-point arithmetic proof.
theorem star_four (a b c d : Point I)
    (ha : 0 ≤ a.2) (hb : 0 ≤ b.2) (hc : 0 ≤ c.2) (hd : 0 ≤ d.2) :
    starDist a b + starDist c d ≤
      max (starDist a c + starDist b d) (starDist a d + starDist b c) := by
  -- Partition the four rays by equality. On a common ray, split by
  -- the signs of coordinate differences. Every remaining goal is linear.
  unfold starDist
  by_cases h₁ : a.1 = b.1 <;> by_cases h₂ : a.1 = c.1 <;>
    by_cases h₃ : a.1 = d.1 <;> by_cases h₄ : b.1 = c.1 <;>
    by_cases h₅ : b.1 = d.1 <;> by_cases h₆ : c.1 = d.1 <;>
    simp_all only [if_pos, if_neg] <;> try (exfalso; aesop (config := { terminal := true }))
  all_goals
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith

-- Theorem 2 (completeness): the explicit star layout fits every
-- matrix entry with slack at most four.
theorem completeness_layout (C : Formula I J) (hC : DistinctVars C)
    (bad : I → Bool) (pivot : J → Fin 3)
    (hp : ∀ j, (C j (pivot j)).2 ≠ bad (C j (pivot j)).1) :
    Fits (lower C) (witness C bad pivot) 0 := by
  classical
  let P := point C bad pivot
  let W := witness C bad pivot
  have sym : Symmetric W := fun x y => star_symmetric (P x) (P y)
  have bound_sym (x y : Taxon I J)
      (h : lower C x y ≤ W x y ∧ W x y ≤ lower C x y+4+0) :
      lower C y x ≤ W y x ∧ W y x ≤ lower C y x+4+0 := by
    rw [lower_symmetric C y x, sym y x]
    exact h
  have crad (j : J) (k : Fin 3) : 0 ≤ (P (cl j k)).2 ∧ (P (cl j k)).2 ≤ 2 := by
    simp only [P, point]
    split_ifs <;> norm_num
  have root_cl (j : J) (k : Fin 3) :
      lower C root (cl j k) ≤ W root (cl j k) ∧
        W root (cl j k) ≤ lower C root (cl j k)+4+0 := by
    simpa [lower, W, witness, P] using
      (star_aux (P root) (P (cl j k)) (by norm_num [P, point]) (crad j k))
  have hub_cl (i : I) (j : J) (k : Fin 3) :
      lower C (hub i) (cl j k) ≤ W (hub i) (cl j k) ∧
        W (hub i) (cl j k) ≤ lower C (hub i) (cl j k)+4+0 := by
    simpa [lower, W, witness, P] using
      (star_aux (P (hub i)) (P (cl j k)) (by norm_num [P, point]) (crad j k))
  have hub_lit (i : I) (l : Literal I) :
      lower C (hub i) (lit l) ≤ W (hub i) (lit l) ∧
        W (hub i) (lit l) ≤ lower C (hub i) (lit l)+4+0 := by
    rcases l with ⟨j,b⟩
    by_cases e : i = j
    · subst j
      cases b <;> cases hi : bad i <;>
        norm_num [lower, W, witness, point, starDist, hi]
    · by_cases hb : b = bad j <;>
        norm_num [lower, W, witness, point, starDist, e, hb]
  have lit_lit (l m : Literal I) :
      lower C (lit l) (lit m) ≤ W (lit l) (lit m) ∧
        W (lit l) (lit m) ≤ lower C (lit l) (lit m)+4+0 := by
    rcases l with ⟨i,b⟩
    rcases m with ⟨j,c⟩
    by_cases e : i = j
    · subst j
      cases b <;> cases c <;> cases hi : bad i <;>
        norm_num [lower, W, witness, point, starDist, hi]
    · by_cases hb : b = bad i <;> by_cases hc : c = bad j <;>
        norm_num [lower, W, witness, point, starDist, e, hb, hc]
  have cl_lit (j : J) (k : Fin 3) (l : Literal I) :
      lower C (cl j k) (lit l) ≤ W (cl j k) (lit l) ∧
        W (cl j k) (lit l) ≤ lower C (cl j k) (lit l)+4+0 := by
    by_cases hk : k = pivot j
    · subst k
      by_cases ht : Target C j (pivot j) l <;> by_cases hl : l.2 = bad l.1 <;>
        norm_num [lower, W, witness, point, starDist, ht, hl]
    · let t := other (pivot j) k
      have hts := other_spec (pivot j) k (Ne.symm hk)
      have htk : t ≠ k := hts.2
      have htp : t ≠ pivot j := hts.1
      by_cases he : C j t = l
      · have ht : Target C j k l := ⟨t,htk,he⟩
        by_cases hl : l.2 = bad l.1 <;>
          norm_num [lower, W, witness, point, starDist, hk, ht, hl, show other (pivot j) k = t from rfl, he]
      · by_cases ht : Target C j k l
        · obtain ⟨u,huk,hu⟩ := ht
          have hup : u = pivot j := by
            by_contra h
            have hu' := other_unique (pivot j) k u (Ne.symm hk) h huk
            exact he (by simpa [t, ← hu'] using hu)
          have hl : l.2 ≠ bad l.1 := by
            rw [← hu, hup]
            exact hp j
          norm_num [lower, W, witness, point, starDist, hk,
            show Target C j k l from ⟨u,huk,hu⟩, hl,
            show other (pivot j) k = t from rfl, he]
        · by_cases hl : l.2 = bad l.1 <;>
            norm_num [lower, W, witness, point, starDist, hk, ht, hl,
              show other (pivot j) k = t from rfl, he]
  have cl_cl (j j' : J) (k l : Fin 3) :
      lower C (cl j k) (cl j' l) ≤ W (cl j k) (cl j' l) ∧
        W (cl j k) (cl j' l) ≤ lower C (cl j k) (cl j' l)+4+0 := by
    by_cases e : j = j'
    · subst j'
      by_cases hkl : k = l
      · subst l
        simp [lower, W, witness, starDist]
      · by_cases hk : k = pivot j
        · have hl : l ≠ pivot j := by simpa [← hk] using Ne.symm hkl
          norm_num [lower, W, witness, point, starDist, hkl, hk, hl, Ne.symm hl]
        · by_cases hl : l = pivot j
          · norm_num [lower, W, witness, point, starDist, hkl, hk, hl]
          · have ho := other_injective (pivot j) k l hk hl hkl
            have hne : C j (other (pivot j) k) ≠ C j (other (pivot j) l) := by
              intro h
              exact hC j _ _ ho (congrArg Prod.fst h)
            norm_num [lower, W, witness, point, starDist, hkl, hk, hl, hne]
    · simpa [lower, e, W, witness, P] using
        (star_aux (P (cl j k)) (P (cl j' l)) (crad j k) (crad j' l))
  intro x y
  change lower C x y ≤ W x y ∧ W x y ≤ lower C x y+4+0
  cases x <;> cases y
  case root.root => norm_num [lower, W, witness, point, starDist]
  case root.hub i => norm_num [lower, W, witness, point, starDist]
  case root.lit l =>
    by_cases hb : l.2 = bad l.1 <;> norm_num [lower, W, witness, point, starDist, hb]
  case root.cl j k => exact root_cl j k
  case hub.root i => exact bound_sym _ _ (by norm_num [lower, W, witness, point, starDist])
  case hub.hub i j =>
    by_cases h : i = j
    · subst j; norm_num [lower, W, witness, point, starDist]
    · norm_num [lower, W, witness, point, starDist, h]
  case hub.lit i l => exact hub_lit i l
  case hub.cl i j k => exact hub_cl i j k
  case lit.root l =>
    apply bound_sym
    by_cases hb : l.2 = bad l.1 <;> norm_num [lower, W, witness, point, starDist, hb]
  case lit.hub l i => exact bound_sym _ _ (hub_lit i l)
  case lit.lit l m => exact lit_lit l m
  case lit.cl l j k => exact bound_sym _ _ (cl_lit j k l)
  case cl.root j k => exact bound_sym _ _ (root_cl j k)
  case cl.hub j k i => exact bound_sym _ _ (hub_cl i j k)
  case cl.lit j k l => exact cl_lit j k l
  case cl.cl j k j' l => exact cl_cl j j' k l

theorem witness_nonneg_radius (C : Formula I J) (bad : I → Bool) (p : J → Fin 3)
    (x : Taxon I J) : 0 ≤ (point C bad p x).2 := by
  cases x <;> simp only [point] <;> (try split_ifs) <;> norm_num

theorem witness_four (C : Formula I J) (bad : I → Bool) (p : J → Fin 3) :
    FourPoint (witness C bad p) := by
  intro a b c d _
  exact star_four _ _ _ _ (witness_nonneg_radius C bad p a)
    (witness_nonneg_radius C bad p b) (witness_nonneg_radius C bad p c)
    (witness_nonneg_radius C bad p d)

-- Theorem 3: fixed gap, and it remains valid after any uniform shift.
-- This is the exact combinatorial content of the NP-completeness and
-- inapproximability reduction (complexity bookkeeping is in the paper).
theorem gap (C : Formula I J) (hC : DistinctVars C) (s : ℝ) :
    (Satisfiable C →
      ∃ D : Taxon I J → Taxon I J → ℝ,
        Fits (shift s (lower C)) D 0 ∧ Symmetric D ∧ FourPoint D) ∧
    (∀ D : Taxon I J → Taxon I J → ℝ, ∀ δ : ℝ, δ < 1/2 →
      Fits (shift s (lower C)) D δ → Symmetric D → FourPoint D → Satisfiable C) := by
  constructor
  · rintro ⟨bad, hb⟩
    choose p hp using hb
    let W := witness C bad p
    refine ⟨shift s W, (shift_fits _ _ _ _).mpr
      (completeness_layout C hC bad p hp), shift_symm (fun x y => star_symmetric _ _) s,
      shift_four (witness_four C bad p) s⟩
  · intro D δ hδ hf hs h4
    have hs' := shift_symm hs (-s)
    have h4' := shift_four h4 (-s)
    have hh : Fits (lower C) (shift (-s) D) δ := by
      intro x y
      have h := hf x y
      by_cases e : x = y <;> simp [shift, e] at h ⊢
      · exact h
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact soundness C hC _ δ hδ hs' h4' hh

end IncrementHardness
