module
public import MetricPieces.Join
@[expose] public noncomputable section
namespace MetricPieces
open Finset

theorem combine {X : Type} [DecidableEq X] (m : Distance X) (s t : Finset X) (f : X → X)
    (B L : ℝ) (p : Projection s t f) (g : Fits m t B)
    (q : ∀ i ∈ t, Fits m (fibre s f i) L)
    (cost : ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y →
      L * (m.d x (f x) + m.d y (f y)) + B * m.d (f x) (f y) ≤ L * m.d x y) :
    Fits m s L := by
  obtain ⟨u,gu,bu⟩ := g
  have ex (i : X) : ∃ a, i ∈ t → TreeOn (fibre s f i) a ∧
      ∀ x ∈ fibre s f i, ∀ y ∈ fibre s f i, m.d x y ≤ a x y ∧ a x y ≤ L*m.d x y := by
    by_cases h : i ∈ t
    · obtain ⟨a,w⟩ := q i h
      exact ⟨a,fun _ => w⟩
    exact ⟨fun _ _ => 0,fun e => (h e).elim⟩
  choose a ha using ex
  refine ⟨_,tree_join s t f u a p gu (fun i h => (ha i h).1),?_⟩
  intro x hx y hy
  have bx := (ha _ (p.maps x hx)).2 x (mem_filter.mpr ⟨hx,rfl⟩)
  unfold join
  split
  · next h => exact bx y (mem_filter.mpr ⟨hy,h.symm⟩)
  · next h =>
    have ax := bx _ (home p _ (p.maps x hx))
    have ay := (ha _ (p.maps y hy)).2 y (mem_filter.mpr ⟨hy,rfl⟩) _ (home p _ (p.maps y hy))
    have au := bu _ (p.maps x hx) _ (p.maps y hy)
    constructor
    · linarith only [ax.1,ay.1,au.1,m.route x y (f x) (f y)]
    · linarith only [ax.2,ay.2,au.2,cost x hx y hy h]

theorem exact_join {X : Type} [DecidableEq X] (m : Distance X) (s t : Finset X)
    (f : X → X) (L : ℝ) (p : Projection s t f) (g : Fits m t L)
    (q : ∀ i ∈ t, Fits m (fibre s f i) L)
    (route : ∀ x ∈ s, ∀ y ∈ s, f x ≠ f y →
      m.d x y = m.d x (f x) + m.d y (f y) + m.d (f x) (f y)) : Fits m s L := by
  apply combine m s t f L L p g q
  intro x hx y hy h
  rw [route x hx y hy h,← mul_add]

theorem spread {X : Type} (m : Distance X) (s t : Finset X) (β D δ P : ℝ)
    (h : Approx m s β) (b : 0 ≤ β) (c : 0 ≤ P) (i : t ⊆ s) (d : 0 ≤ D)
    (diam : ∀ x ∈ t, ∀ y ∈ t, m.d x y ≤ D) (sep : Separated m t δ)
    (bound : D ≤ δ*P) : Fits m t (1 + β*P) := by
  obtain ⟨a,g,u⟩ := h t i D diam d
  refine ⟨a,g,?_⟩
  intro x hx y hy
  have e := u x hx y hy
  refine ⟨e.1,?_⟩
  by_cases v : x = y
  · rw [v,g.diag _ hy,m.diag,mul_zero]
  have z := bound.trans (mul_le_mul_of_nonneg_right (sep x hx y hy v) c)
  linarith only [e.2,mul_le_mul_of_nonneg_left z b]

theorem stretch (R B L r a u v : ℝ) (b : 0 ≤ B) (l : B ≤ L)
    (s : B*R ≤ L*(R-2)) (nr : 0 ≤ r)
    (cov : a ≤ r) (far : R*r ≤ u) (tri : u ≤ a + v) : L*a + B*u ≤ L*v := by
  have x : 0 ≤ L := b.trans l
  have y : 0 ≤ L-B := sub_nonneg.mpr l
  linarith only [mul_le_mul_of_nonneg_left tri x,
    mul_le_mul_of_nonneg_left cov x,mul_le_mul_of_nonneg_left far y,
    mul_le_mul_of_nonneg_right s nr]

private theorem parts {X : Type} [DecidableEq X] {s t : Finset X} {f : X → X}
    (p : Projection s t f) (ht : 2 ≤ t.card) (i : X) : fibre s f i ⊂ s := by
  apply (ssubset_iff_of_subset (filter_subset _ s)).mpr
  obtain ⟨x,hx,y,hy,e⟩ := one_lt_card.mp ht
  by_cases h : x = i
  · refine ⟨y,p.sub hy,fun h' => e ?_⟩
    exact h.trans ((p.fix y hy).symm.trans (mem_filter.mp h').2).symm
  exact ⟨x,p.sub hx,fun h' => h ((p.fix x hx).symm.trans (mem_filter.mp h').2)⟩

private theorem diam_exists {X : Type} (m : Distance X) (s : Finset X) (n : 2 ≤ s.card) :
    ∃ D, 0 < D ∧ Diameter m s D := by
  obtain ⟨x,hx,y,hy,h⟩ := one_lt_card.mp n
  have u : (x,y) ∈ s ×ˢ s := mem_product.mpr ⟨hx,hy⟩
  obtain ⟨⟨a,b⟩,hab,z⟩ := exists_max_image _ (fun p : X × X => m.d p.1 p.2) ⟨_,u⟩
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact ⟨_,(m.pos x y h).trans_le (z _ u),⟨a,ha,b,hb,rfl⟩,
    fun i hi j hj => z (i,j) (mem_product.mpr ⟨hi,hj⟩)⟩

theorem reduction {X : Type} (m : Distance X) (s : Finset X) (R B L : ℝ)
    (hR : 2 < R) (b : 0 ≤ B) (l : B ≤ L) (rate : B*R ≤ L*(R-2))
    (local_fit : ∀ t ⊆ s, ∀ δ, 0 < δ → Separated m t δ →
      (∀ x ∈ t, ∀ y ∈ t, m.d x y ≤ δ*(R+1)^(s.card-2)) → Fits m t B) :
    Fits m s L := by
  classical
  suffices goal : ∀ v ⊆ s, Fits m v L from goal _ Subset.rfl
  intro v
  induction v using Finset.strongInductionOn with
  | _ v ih =>
    intro vs
    by_cases n : 2 ≤ v.card
    · obtain ⟨D,d,hd⟩ := diam_exists m v n
      let P := (R+1)^(s.card-2)
      have g : 1 ≤ R+1 := by linarith
      have pos : 0 < P := by unfold P; positivity
      let δ := D/P
      have a : 0 < δ := div_pos d pos
      have eq : δ*P = D := div_mul_cancel₀ _ pos.ne'
      have size := card_le_card vs
      have bud : δ*(R+1)^(v.card-2) ≤ D :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g
          (Nat.sub_le_sub_right size 2)) a.le).trans eq.le
      obtain ⟨t,f,r,p,ht,nr,sep,far,cov⟩ := packing m v δ R D n a (by linarith) hd bud
      have ft := local_fit t (Subset.trans p.sub vs) δ a sep
        (fun x hx y hy => (hd.2 x (p.sub hx) y (p.sub hy)).trans eq.ge)
      refine combine m v t f B L p ft (fun i _ =>
        ih _ (parts p ht i) (Subset.trans (filter_subset _ _) vs)) ?_
      intro x hx y hy h
      apply stretch R B L r _ _ _ b l rate nr (cov x hx y hy h)
        (far _ (p.maps x hx) _ (p.maps y hy) h)
      rw [m.sym x (f x),m.sym y (f y)]
      exact m.route (f x) (f y) x y
    refine ⟨fun _ _ => 0,⟨by simp,by simp,by simp⟩,?_⟩
    intro x hx y hy
    have e : x = y := by
      by_contra neq
      exact n (one_lt_card.mpr ⟨_,hx,_,hy,neq⟩)
    simp [e,m.diag]

theorem universal {X : Type} (m : Distance X) (s : Finset X) (R β : ℝ)
    (hR : 2 < R) (b : 0 ≤ β) (h : Approx m s β) :
    Fits m s ((1+β*(R+1)^(s.card-2))*R/(R-2)) := by
  let P := (R+1)^(s.card-2)
  let B := 1+β*P
  have c : 0 ≤ P := by unfold P; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have z : 0 < R-2 := by linarith
  have g : B ≤ B*R/(R-2) := (le_div_iff₀ z).mpr (by linarith only [hb])
  refine reduction m s R B _ hR hb g (by rw [div_mul_cancel₀ _ z.ne']) ?_
  intro t sub δ d sep dd
  exact spread m s t β _ δ P h b c sub (mul_nonneg d.le c) dd sep le_rfl

end MetricPieces
