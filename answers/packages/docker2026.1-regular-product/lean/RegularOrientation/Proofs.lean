import RegularOrientation.Model

namespace RegularOrientation

private theorem horizontal_adjacency {V W : Type*} {G : Arc V} {H : Arc W}
    (simpleH : simpleUndirected H) (x y : V) (h : W) :
    cartesian G H (x, h) (y, h) ↔ G x y := by
  simp [cartesian, simpleH.2 h]

private theorem vertical_adjacency {V W : Type*} {G : Arc V} {H : Arc W}
    (simpleG : simpleUndirected G) (g : V) (h k : W) :
    cartesian G H (g, h) (g, k) ↔ H h k := by
  simp [cartesian, simpleG.2 g]

private theorem complete_diamond {V : Type*} {D : Arc V}
    (noCycles : acyclic D) (noShortcuts : nontransitive D)
    {a b c d : V} (haD : a ≠ d) (hbD : b ≠ d) (hcD : c ≠ d) (haC : a ≠ c)
    (ab : D a b) (bc : D b c) (ad : D a d ∨ D d a) (dc : D d c ∨ D c d) :
    D a d ∧ D d c := by
  rcases ad with ad | da <;> rcases dc with dc | cd
  · exact ⟨ad, dc⟩
  · exact False.elim (noShortcuts _ _ ad
      (((Relation.TransGen.single ⟨ab, by simp [Prod.mk.injEq, hbD]⟩).tail
        ⟨bc, by simp [Prod.mk.injEq, hcD]⟩).tail
        ⟨cd, by simp [Prod.mk.injEq, Ne.symm haC]⟩))
  · exact False.elim (noShortcuts _ _ dc
      (((Relation.TransGen.single ⟨da, by simp [Prod.mk.injEq, haC]⟩).tail
        ⟨ab, by simp [Prod.mk.injEq, haD]⟩).tail
        ⟨bc, by simp [Prod.mk.injEq, hbD]⟩))
  · exact False.elim (noCycles _
      ((((Relation.TransGen.single da).tail ab).tail bc).tail cd))

theorem square_step_commutation {V W : Type*} (G : Arc V) (H : Arc W)
    (D : Arc (V × W)) (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (oriented : orientation (cartesian G H) D)
    (noCycles : acyclic D) (noShortcuts : nontransitive D)
    {x y : V} {h k : W}
    (horizontalStep : D (x, h) (y, h))
    (verticalStep : D (y, h) (y, k)) :
    D (x, h) (x, k) ∧ D (x, k) (y, k) := by
  have gx := (horizontal_adjacency simpleH x y h).mp ((oriented.1 _ _).mpr (.inl horizontalStep))
  have hk := (vertical_adjacency simpleG y h k).mp ((oriented.1 _ _).mpr (.inl verticalStep))
  have hxy : x ≠ y := fun h => simpleG.2 x (h ▸ gx)
  have hhk : h ≠ k := fun e => simpleH.2 h (e ▸ hk)
  exact complete_diamond noCycles noShortcuts
    (by simp [hhk]) (by simp [hhk]) (by simp [Ne.symm hxy]) (by simp [hxy])
    horizontalStep verticalStep
    ((oriented.1 _ _).mp (.inr ⟨rfl, hk⟩))
    ((oriented.1 _ _).mp (.inl ⟨rfl, gx⟩))

private theorem square_step_commutation_vertical {V W : Type*} (G : Arc V) (H : Arc W)
    (D : Arc (V × W)) (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (oriented : orientation (cartesian G H) D)
    (noCycles : acyclic D) (noShortcuts : nontransitive D)
    {x y : V} {h k : W}
    (verticalStep : D (x, h) (x, k)) (horizontalStep : D (x, k) (y, k)) :
    D (x, h) (y, h) ∧ D (y, h) (y, k) := by
  have gx := (horizontal_adjacency simpleH x y k).mp ((oriented.1 _ _).mpr (.inl horizontalStep))
  have hk := (vertical_adjacency simpleG x h k).mp ((oriented.1 _ _).mpr (.inl verticalStep))
  have hxy : x ≠ y := fun e => simpleG.2 x (e ▸ gx)
  have hhk : h ≠ k := fun e => simpleH.2 h (e ▸ hk)
  exact complete_diamond noCycles noShortcuts
    (by simp [hxy]) (by simp [hxy]) (by simp [Ne.symm hhk]) (by simp [hhk])
    verticalStep horizontalStep
    ((oriented.1 _ _).mp (.inl ⟨rfl, gx⟩))
    ((oriented.1 _ _).mp (.inr ⟨rfl, hk⟩))

theorem source_reaches_vertices {V : Type*} [Finite V] (D : Arc V) (root : V)
    (noCycles : acyclic D) (oneSource : uniqueSource D root) :
    ∀ x, Relation.ReflTransGen D root x := by
  classical
  let r := Relation.TransGen D
  let _ : IsTrans V r := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  let _ : Std.Irrefl r := ⟨noCycles⟩
  intro v
  refine (Finite.wellFounded_of_trans_of_irrefl r).induction v ?_
  intro x ih
  by_cases hs : source D x
  · rw [oneSource.2 x hs]
  · obtain ⟨y, hy⟩ : ∃ y, D y x := by simpa [source, not_forall] using hs
    exact (ih y (.single hy)).tail hy

section Commutation

variable {V W : Type*} {G : Arc V} {H : Arc W} {D : Arc (V × W)}
variable (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
variable (oriented : orientation (cartesian G H) D)
variable (noCycles : acyclic D) (noShortcuts : nontransitive D)

include simpleG simpleH oriented noCycles noShortcuts

private theorem commute_horizontal {x y : V} {h k : W}
    (walk : Relation.ReflTransGen (horizontal D h) x y) :
    D (y, h) (y, k) → D (x, h) (x, k) ∧ Relation.ReflTransGen (horizontal D k) x y := by
  induction walk with
  | refl => exact fun edge => ⟨edge, .refl⟩
  | tail _ step ih =>
    intro edge
    obtain ⟨first, last⟩ := square_step_commutation G H D simpleG simpleH oriented
      noCycles noShortcuts step edge
    obtain ⟨beginning, rest⟩ := ih first
    exact ⟨beginning, rest.tail last⟩

private theorem commute_vertical {x y : V} {h k : W}
    (walk : Relation.ReflTransGen (vertical D x) h k) :
    D (x, k) (y, k) → D (x, h) (y, h) ∧ Relation.ReflTransGen (vertical D y) h k := by
  induction walk with
  | refl => exact fun edge => ⟨edge, .refl⟩
  | tail _ step ih =>
    intro edge
    obtain ⟨first, last⟩ := square_step_commutation_vertical G H D simpleG simpleH oriented
      noCycles noShortcuts step edge
    obtain ⟨beginning, rest⟩ := ih first
    exact ⟨beginning, rest.tail last⟩

private theorem slice_reachability {p q : V × W} (walk : Relation.ReflTransGen D p q) :
    Relation.ReflTransGen (horizontal D q.2) p.1 q.1 ∧
      Relation.ReflTransGen (vertical D q.1) p.2 q.2 := by
  induction walk with
  | refl => exact ⟨.refl, .refl⟩
  | @tail u v _ edge ih =>
    obtain ⟨uG, uH⟩ := u
    obtain ⟨vG, vH⟩ := v
    rcases (oriented.1 _ _).mpr (.inl edge) with ⟨h, _⟩ | ⟨h, _⟩
    · change uH = vH at h
      subst vH
      exact ⟨ih.1.tail edge,
        (commute_vertical simpleG simpleH oriented noCycles noShortcuts ih.2 edge).2⟩
    · change uG = vG at h
      subst vG
      exact ⟨(commute_horizontal simpleG simpleH oriented noCycles noShortcuts ih.1 edge).2,
        ih.2.tail edge⟩

end Commutation

theorem source_slice_reaches_vertices {V W : Type*} [Finite V] [Finite W]
    (G : Arc V) (H : Arc W) (D : Arc (V × W))
    (rootG : V) (rootH : W)
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (oriented : orientation (cartesian G H) D)
    (noCycles : acyclic D) (noShortcuts : nontransitive D)
    (oneSource : uniqueSource D (rootG, rootH)) :
    (∀ h g, Relation.ReflTransGen (horizontal D h) rootG g) ∧
      (∀ g h, Relation.ReflTransGen (vertical D g) rootH h) := by
  have all := source_reaches_vertices D (rootG, rootH) noCycles oneSource
  exact ⟨fun h g => (slice_reachability simpleG simpleH oriented noCycles noShortcuts
    (all (g,h))).1, fun g h => (slice_reachability simpleG simpleH oriented noCycles noShortcuts
    (all (g,h))).2⟩


theorem unique_source_orientation_factors {V W : Type*} [Finite V] [Finite W]
    (G : Arc V) (H : Arc W) (D : Arc (V × W))
    (sG : V) (sH : W)
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (oriented : orientation (cartesian G H) D)
    (noCycles : acyclic D) (noShortcuts : nontransitive D)
    (oneSource : uniqueSource D (sG, sH)) :
    D = cartesian (horizontal D sH) (vertical D sG) := by
  obtain ⟨reachG, reachH⟩ :=
    source_slice_reaches_vertices G H D sG sH simpleG simpleH oriented noCycles noShortcuts oneSource
  have horizontalAll (h : W) (x y : V) (edge : D (x, sH) (y, sH)) : D (x, h) (y, h) := by
    have adj := (horizontal_adjacency simpleH x y sH).mp ((oriented.1 _ _).mpr (.inl edge))
    rcases (oriented.1 _ _).mp (.inl ⟨rfl, adj⟩ : cartesian G H (x,h) (y,h)) with forward | back
    · exact forward
    · have many := commute_vertical simpleG simpleH oriented noCycles noShortcuts (reachH y h) back
      exact False.elim (oriented.2 _ _ edge many.1)
  have verticalAll (g : V) (h k : W) (edge : D (sG, h) (sG, k)) : D (g, h) (g, k) := by
    have adj := (vertical_adjacency simpleG sG h k).mp ((oriented.1 _ _).mpr (.inl edge))
    rcases (oriented.1 _ _).mp (.inr ⟨rfl, adj⟩ : cartesian G H (g,h) (g,k)) with forward | back
    · exact forward
    · have many := commute_horizontal simpleG simpleH oriented noCycles noShortcuts (reachG k g) back
      exact False.elim (oriented.2 _ _ edge many.1)
  have horizontalBase (h : W) (x y : V) (edge : D (x, h) (y, h)) : D (x, sH) (y, sH) := by
    have adj := (horizontal_adjacency simpleH x y h).mp ((oriented.1 _ _).mpr (.inl edge))
    rcases (oriented.1 _ _).mp (.inl ⟨rfl, adj⟩ : cartesian G H (x,sH) (y,sH)) with forward | back
    · exact forward
    · exact False.elim (oriented.2 _ _ edge (horizontalAll h y x back))
  have verticalBase (g : V) (h k : W) (edge : D (g, h) (g, k)) : D (sG, h) (sG, k) := by
    have adj := (vertical_adjacency simpleG g h k).mp ((oriented.1 _ _).mpr (.inl edge))
    rcases (oriented.1 _ _).mp (.inr ⟨rfl, adj⟩ : cartesian G H (sG,h) (sG,k)) with forward | back
    · exact forward
    · exact False.elim (oriented.2 _ _ edge (verticalAll g k h back))
  funext p q
  obtain ⟨x,h⟩ := p
  obtain ⟨y,k⟩ := q
  apply propext
  constructor
  · intro edge
    rcases (oriented.1 _ _).mpr (.inl edge) with ⟨hk, _⟩ | ⟨xy, _⟩
    · change h = k at hk
      subst k
      exact .inl ⟨rfl, horizontalBase h x y edge⟩
    · change x = y at xy
      subst y
      exact .inr ⟨rfl, verticalBase x h k edge⟩
  · rintro (⟨hk, edge⟩ | ⟨xy, edge⟩)
    · change h = k at hk
      subst k
      exact horizontalAll h x y edge
    · change x = y at xy
      subst y
      exact verticalAll x h k edge


private theorem acyclic_step_irrefl {V : Type*} {D : Arc V} (h : acyclic D) (v : V) :
    ¬ D v v :=
  fun step => h v (.single step)

private theorem vertical_projection {V W : Type*} {D : Arc V} {E : Arc W}
    {R : Arc (V × W)} (sub : ∀ a b, R a b → cartesian D E a b)
    {p q : V × W} (walk : Relation.TransGen R p q) :
    Relation.ReflTransGen E p.2 q.2 := by
  induction walk with
  | single step =>
    rcases sub _ _ step with ⟨eq, _⟩ | ⟨_, edge⟩
    · rw [eq]
    · exact .single edge
  | tail _ step ih =>
    rcases sub _ _ step with ⟨eq, _⟩ | ⟨_, edge⟩
    · simpa only [← eq] using ih
    · exact ih.tail edge

private theorem horizontal_path {V W : Type*} {D : Arc V} {E : Arc W}
    {R : Arc (V × W)} (sub : ∀ a b, R a b → cartesian D E a b)
    (noCycles : acyclic E) {p q : V × W} (walk : Relation.TransGen R p q) :
    p.2 = q.2 → Relation.TransGen (horizontal R p.2) p.1 q.1 := by
  induction walk with
  | @single y step =>
    intro h
    cases p
    cases y
    cases h
    exact .single step
  | @tail a b previous last ih =>
    intro equal
    rcases sub _ _ last with ⟨same, _⟩ | ⟨_, up⟩
    · have hp : p.2 = a.2 := equal.trans same.symm
      apply (ih hp).tail
      unfold horizontal
      rw [show (a.1, p.2) = a from Prod.ext rfl hp,
        show (b.1, p.2) = b from Prod.ext rfl equal]
      exact last
    · have prev := vertical_projection sub previous
      have closed : Relation.TransGen E p.2 b.2 := Relation.TransGen.tail' prev up
      exact False.elim (noCycles p.2 (by simpa only [← equal] using closed))

private theorem vertical_path {V W : Type*} {D : Arc V} {E : Arc W}
    {R : Arc (V × W)} (sub : ∀ a b, R a b → cartesian D E a b)
    (noCycles : acyclic D) {p q : V × W} (walk : Relation.TransGen R p q)
    (equal : p.1 = q.1) : Relation.TransGen (vertical R p.1) p.2 q.2 := by
  let T : Arc (W × V) := fun x y => R x.swap y.swap
  have subSwap : ∀ x y, T x y → cartesian E D x y := by
    intro x y h
    simpa [cartesian, or_comm] using sub _ _ h
  have mapped : Relation.TransGen T p.swap q.swap :=
    Relation.TransGen.lift Prod.swap (fun x y h => by
      change T x.swap y.swap
      simpa [T] using h) _ _ walk
  exact horizontal_path subSwap noCycles mapped equal

private theorem lifted_orientation {V W : Type*} {G D : Arc V} {H E : Arc W}
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (left : orientation G D) (right : orientation H E) :
    orientation (cartesian G H) (cartesian D E) := by
  constructor
  · intro p q
    constructor
    · rintro (⟨h, hp⟩ | ⟨g, hg⟩)
      · rcases (left.1 _ _).mp hp with edge | edge
        · exact .inl (.inl ⟨h, edge⟩)
        · exact .inr (.inl ⟨h.symm, edge⟩)
      · rcases (right.1 _ _).mp hg with edge | edge
        · exact .inl (.inr ⟨g, edge⟩)
        · exact .inr (.inr ⟨g.symm, edge⟩)
    · rintro ((⟨h, edge⟩ | ⟨g, edge⟩) | (⟨h, edge⟩ | ⟨g, edge⟩))
      · exact .inl ⟨h, (left.1 _ _).mpr (.inl edge)⟩
      · exact .inr ⟨g, (right.1 _ _).mpr (.inl edge)⟩
      · exact .inl ⟨h.symm, (left.1 _ _).mpr (.inr edge)⟩
      · exact .inr ⟨g.symm, (right.1 _ _).mpr (.inr edge)⟩
  · intro p q forward back
    rcases forward with ⟨h, hD⟩ | ⟨g, hE⟩ <;> rcases back with ⟨hr, hDr⟩ | ⟨gr, hEr⟩
    · exact left.2 _ _ hD hDr
    · have edge := (left.1 _ _).mpr (.inl hD)
      rw [← gr] at edge
      exact simpleG.2 q.1 edge
    · have edge := (right.1 _ _).mpr (.inl hE)
      rw [← hr] at edge
      exact simpleH.2 q.2 edge
    · exact right.2 _ _ hE hEr

private theorem horizontal_of_product {V W : Type*} {D : Arc V} {E : Arc W}
    (noCycles : acyclic E) (h : W) (u v : V) :
    horizontal (cartesian D E) h u v ↔ D u v := by
  simp [horizontal, cartesian, acyclic_step_irrefl noCycles]

private theorem vertical_of_product {V W : Type*} {D : Arc V} {E : Arc W}
    (noCycles : acyclic D) (g : V) (u v : W) :
    vertical (cartesian D E) g u v ↔ E u v := by
  simp [vertical, cartesian, acyclic_step_irrefl noCycles]

private theorem source_product {V W : Type*} (D : Arc V) (E : Arc W) (p : V × W) :
    source (cartesian D E) p ↔ source D p.1 ∧ source E p.2 := by
  constructor
  · intro h
    exact ⟨fun v hv => h (v, p.2) (.inl ⟨rfl, hv⟩),
      fun w hw => h (p.1,w) (.inr ⟨rfl, hw⟩)⟩
  · rintro ⟨h₁, h₂⟩ q (⟨_, edge⟩ | ⟨_, edge⟩)
    · exact h₁ q.1 edge
    · exact h₂ q.2 edge

private theorem sink_product {V W : Type*} (D : Arc V) (E : Arc W) (p : V × W) :
    sink (cartesian D E) p ↔ sink D p.1 ∧ sink E p.2 := by
  constructor
  · intro h
    exact ⟨fun v hv => h (v, p.2) (.inl ⟨rfl, hv⟩),
      fun w hw => h (p.1,w) (.inr ⟨rfl, hw⟩)⟩
  · rintro ⟨h₁, h₂⟩ q (⟨_, edge⟩ | ⟨_, edge⟩)
    · exact h₁ q.1 edge
    · exact h₂ q.2 edge

theorem product_lifts_nt_st {V W : Type*} (G D : Arc V) (H E : Arc W)
    (sG tG : V) (sH tH : W)
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (left : ntSt G D sG tG) (right : ntSt H E sH tH) :
    ntSt (cartesian G H) (cartesian D E) (sG, sH) (tG, tH) := by
  obtain ⟨hG, acG, ntG, srcG, sinkG⟩ := left
  obtain ⟨hH, acH, ntH, srcH, sinkH⟩ := right
  refine ⟨lifted_orientation simpleG simpleH hG hH, ?_, ?_, ?_, ?_⟩
  · intro p walk
    have h := horizontal_path (fun _ _ h => h) acH walk rfl
    exact acG p.1 (Relation.TransGen.mono
      (fun a b h => (horizontal_of_product acH p.2 a b).mp h) _ _ h)
  · intro p q edge walk
    rcases edge with ⟨same, edge⟩ | ⟨same, edge⟩
    · have projected := horizontal_path (fun _ _ h => h.1) acH walk same
      refine ntG _ _ edge (Relation.TransGen.mono ?_ _ _ projected)
      intro a b h
      refine ⟨?_, ?_⟩
      · exact (horizontal_of_product acH p.2 a b).mp h.1
      · intro hab
        obtain ⟨ha, hb⟩ := Prod.mk.inj hab
        exact h.2 (Prod.ext (Prod.ext ha rfl) (Prod.ext hb same))
    · have projected := vertical_path (fun _ _ h => h.1) acG walk same
      refine ntH _ _ edge (Relation.TransGen.mono ?_ _ _ projected)
      intro a b h
      refine ⟨?_, ?_⟩
      · exact (vertical_of_product acG p.1 a b).mp h.1
      · intro hab
        obtain ⟨ha, hb⟩ := Prod.mk.inj hab
        exact h.2 (Prod.ext (Prod.ext rfl ha) (Prod.ext same hb))
  · refine ⟨(source_product D E _).mpr ⟨srcG.1, srcH.1⟩, ?_⟩
    intro p hp
    obtain ⟨h₁, h₂⟩ := (source_product D E p).mp hp
    exact Prod.ext (srcG.2 _ h₁) (srcH.2 _ h₂)
  · refine ⟨(sink_product D E _).mpr ⟨sinkG.1, sinkH.1⟩, ?_⟩
    intro p hp
    obtain ⟨h₁, h₂⟩ := (sink_product D E p).mp hp
    exact Prod.ext (sinkG.2 _ h₁) (sinkH.2 _ h₂)


private theorem restrict_orientation {V U : Type*} {G D : Arc V} (embed : U → V)
    (h : orientation G D) :
    orientation (fun x y => G (embed x) (embed y)) (fun x y => D (embed x) (embed y)) :=
  ⟨fun x y => h.1 (embed x) (embed y), fun x y => h.2 (embed x) (embed y)⟩

private theorem restrict_acyclic {V U : Type*} {D : Arc V} (embed : U → V)
    (h : acyclic D) : acyclic (fun x y => D (embed x) (embed y)) := by
  intro x walk
  exact h (embed x) (Relation.TransGen.lift embed (fun _ _ edge => edge) _ _ walk)

private theorem restrict_nontransitive {V U : Type*} {D : Arc V} (embed : U → V)
    (inj : Function.Injective embed) (h : nontransitive D) :
    nontransitive (fun x y => D (embed x) (embed y)) := by
  intro x y edge walk
  apply h (embed x) (embed y) edge
  refine Relation.TransGen.lift embed ?_ _ _ walk
  intro a b he
  refine ⟨he.1, ?_⟩
  intro eq
  exact he.2 (Prod.ext (inj (congrArg Prod.fst eq)) (inj (congrArg Prod.snd eq)))

theorem product_restricts_nt_st {V W : Type*} [Finite V] [Finite W]
    (G : Arc V) (H : Arc W) (D : Arc (V × W))
    (sG tG : V) (sH tH : W)
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (product : ntSt (cartesian G H) D (sG, sH) (tG, tH)) :
    ntSt G (horizontal D sH) sG tG ∧ ntSt H (vertical D sG) sH tH ∧
      D = cartesian (horizontal D sH) (vertical D sG) := by
  obtain ⟨hOri, hAcyc, hNt, src, snk⟩ := product
  let L := horizontal D sH
  let R := vertical D sG
  have hf : D = cartesian L R :=
    unique_source_orientation_factors G H D sG sH simpleG simpleH hOri hAcyc hNt src
  have hSource : uniqueSource (cartesian L R) (sG,sH) := by rwa [← hf]
  have hSink : uniqueSink (cartesian L R) (tG,tH) := by rwa [← hf]
  obtain ⟨sl, sr⟩ := (source_product L R (sG,sH)).mp hSource.1
  obtain ⟨tl, tr⟩ := (sink_product L R (tG,tH)).mp hSink.1
  let leftEmbed : V → V × W := fun x => (x,sH)
  let rightEmbed : W → V × W := fun h => (sG,h)
  have left_inj : Function.Injective leftEmbed := fun _ _ h => congrArg Prod.fst h
  have right_inj : Function.Injective rightEmbed := fun _ _ h => congrArg Prod.snd h
  have leftOrientation : orientation G L := by
    have ⟨hh, hAnti⟩ := restrict_orientation leftEmbed hOri
    exact ⟨fun u v => (horizontal_adjacency simpleH u v sH).symm.trans (hh u v), hAnti⟩
  have rightOrientation : orientation H R := by
    have ⟨hh, hAnti⟩ := restrict_orientation rightEmbed hOri
    exact ⟨fun u v => (vertical_adjacency simpleG sG u v).symm.trans (hh u v), hAnti⟩
  refine ⟨⟨leftOrientation, restrict_acyclic leftEmbed hAcyc,
    restrict_nontransitive leftEmbed left_inj hNt, ⟨sl, ?_⟩, ⟨tl, ?_⟩⟩,
    ⟨rightOrientation, restrict_acyclic rightEmbed hAcyc,
    restrict_nontransitive rightEmbed right_inj hNt, ⟨sr, ?_⟩, ⟨tr, ?_⟩⟩, hf⟩
  · intro v hv
    exact congrArg Prod.fst (hSource.2 (v,sH) ((source_product L R _).mpr ⟨hv, sr⟩))
  · intro v hv
    exact congrArg Prod.fst (hSink.2 (v,tH) ((sink_product L R _).mpr ⟨hv, tr⟩))
  · intro v hv
    exact congrArg Prod.snd (hSource.2 (sG,v) ((source_product L R _).mpr ⟨sl, hv⟩))
  · intro v hv
    exact congrArg Prod.snd (hSink.2 (tG,v) ((sink_product L R _).mpr ⟨tl, hv⟩))


theorem product_degree {V W : Type*} [Finite V] [Finite W]
    (G : Arc V) (H : Arc W) (v : V) (w : W)
    (_simpleG : simpleUndirected G) (simpleH : simpleUndirected H) :
    degree (cartesian G H) (v, w) = degree G v + degree H w := by
  classical
  let X := {x // G v x}
  let Y := {y // H w y}
  let Z := {p // cartesian G H (v,w) p}
  let toProduct : X ⊕ Y → Z := fun p =>
    p.elim (fun x => ⟨(x.val,w), .inl ⟨rfl, x.prop⟩⟩)
      (fun y => ⟨(v,y.val), .inr ⟨rfl, y.prop⟩⟩)
  let fromProduct : Z → X ⊕ Y := fun p =>
    if hold : p.val.2 = w then
      .inl ⟨p.val.1, by
        have hp := p.prop
        simpa [cartesian, hold, simpleH.2 w] using hp⟩
    else
      .inr ⟨p.val.2, by
        rcases p.prop with ⟨he, _⟩ | ⟨_, hh⟩
        · exact False.elim (hold he.symm)
        · exact hh⟩
  let equiv : X ⊕ Y ≃ Z :=
    { toFun := toProduct
      invFun := fromProduct
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨y, hy⟩)
        · simp [toProduct, fromProduct]
        · have ne : y ≠ w := fun he => simpleH.2 w (he ▸ hy)
          simp [toProduct, fromProduct, ne]
      right_inv := by
        intro p
        by_cases hold : p.val.2 = w
        · apply Subtype.ext
          simp [toProduct, fromProduct, hold]
          exact Prod.ext rfl hold.symm
        · have eq : v = p.val.1 := by
            rcases p.prop with ⟨he, _⟩ | ⟨hh, _⟩
            · exact False.elim (hold he.symm)
            · exact hh
          apply Subtype.ext
          simp [toProduct, fromProduct, hold, eq] }
  exact (Nat.card_congr equiv.symm).trans Nat.card_sum

theorem crown_is_regular (r : ℕ) (_atLeastTwo : 2 ≤ r)
    (v : CrownVertex r) : degree crown v = r := by
  classical
  let equiv : {p // crown v p} ≃ {i : Fin (r+1) // i ≠ v.1} :=
    { toFun := fun p => ⟨p.val.1, p.prop.2.symm⟩
      invFun := fun i => ⟨(i.val, !v.2), ⟨by cases v.2 <;> simp, i.prop.symm⟩⟩
      left_inv := by
        intro p
        apply Subtype.ext
        change (p.val.1, !v.2) = p.val
        apply Prod.ext
        · rfl
        have ne := p.prop.1
        cases h : v.2 <;> cases hp : p.val.2 <;> simp_all
      right_inv := fun _ => rfl }
  rw [degree, Nat.card_congr equiv, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun i => i = v.1), Fintype.card_subtype_eq, Fintype.card_fin]
  omega

private theorem crown_layers {r : ℕ} {p q : CrownVertex r} (h : crown p q) :
    crownRank p + 1 = crownRank q ∨ crownRank q + 1 = crownRank p := by
  obtain ⟨i,b⟩ := p
  obtain ⟨j,c⟩ := q
  cases b <;> cases c <;> simp [crown] at h
  all_goals
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [crownRank, hi, hj] at *

private theorem crown_rank_step {r : ℕ} {p q : CrownVertex r} (edge : orientedCrown p q) :
    crownRank p + 1 = crownRank q := by
  have h := edge.2
  rcases crown_layers edge.1 with forward | back
  · exact forward
  · omega

private theorem rank_increases_along_paths {V : Type*} {D : Arc V} {rank : V → ℕ}
    (inc : ∀ x y, D x y → rank x < rank y) {p q : V} (path : Relation.TransGen D p q) :
    rank p < rank q := by
  induction path with
  | single edge => exact inc _ _ edge
  | tail _ edge ih => exact ih.trans (inc _ _ edge)

private theorem other_nonzero_index {r : ℕ} (atLeastTwo : 2 ≤ r) (i : Fin (r+1)) :
    ∃ j : Fin (r+1), j ≠ 0 ∧ j ≠ i := by
  let one : Fin (r+1) := ⟨1, by omega⟩
  let two : Fin (r+1) := ⟨2, by omega⟩
  by_cases e : i = one
  · subst i
    exact ⟨two, by intro h; have hval := congrArg Fin.val h; simp [two] at hval,
      by intro h; have hval := congrArg Fin.val h; simp [one, two] at hval⟩
  · exact ⟨one, by intro h; have hval := congrArg Fin.val h; simp [one] at hval, Ne.symm e⟩

theorem crown_has_certified_orientation (r : ℕ) (atLeastTwo : 2 ≤ r) :
    ntSt (V := CrownVertex r) crown orientedCrown (0, false) (0, true) := by
  have inc (p q : CrownVertex r) (edge : orientedCrown p q) : crownRank p < crownRank q :=
    edge.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro p q
    constructor
    · intro h
      obtain l | r := crown_layers h
      · exact .inl ⟨h, by omega⟩
      · exact .inr ⟨⟨h.1.symm, h.2.symm⟩, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · exact ⟨h.1.symm, h.2.symm⟩
  · intro p q edge back
    exact (inc p q edge).asymm (inc q p back)
  · intro p path
    exact (Nat.lt_irrefl _) (rank_increases_along_paths inc path)
  · intro p q edge path
    have jumps := crown_rank_step edge
    cases path with
    | single alternate => exact alternate.2 rfl
    | tail init last =>
      have hPrefix := rank_increases_along_paths (fun a b step => inc a b step.1) init
      have hLast := crown_rank_step last.1
      omega
  · intro v edge
    simpa [orientedCrown, crownRank] using edge.2
  · rintro ⟨i, side⟩ src
    cases side
    · by_cases hi : i = 0
      · simp [hi]
      · obtain ⟨j, hj0, hji⟩ := other_nonzero_index atLeastTwo i
        exact False.elim (src (j,true) (by simp [orientedCrown, crown, crownRank, hi, hj0, hji]))
    · by_cases hi : i = 0
      · obtain ⟨j, hj0, _⟩ := other_nonzero_index atLeastTwo i
        exact False.elim (src (j,false) (by simp [orientedCrown, crown, crownRank, hi, hj0]))
      · exact False.elim (src (0,false) (by simp [orientedCrown, crown, crownRank, hi, Ne.symm hi]))
  · rintro ⟨i, side⟩ edge
    cases side <;> by_cases hi : i = 0 <;> simp [orientedCrown, crownRank, hi] at edge
  · rintro ⟨i, side⟩ snk
    cases side
    · by_cases hi : i = 0
      · obtain ⟨j, hj0, _⟩ := other_nonzero_index atLeastTwo i
        exact False.elim (snk (j,true) (by simp [orientedCrown, crown, crownRank, hi, hj0, Ne.symm hj0]))
      · exact False.elim (snk (0,true) (by simp [orientedCrown, crown, crownRank, hi]))
    · by_cases hi : i = 0
      · simp [hi]
      · obtain ⟨j, hj0, hji⟩ := other_nonzero_index atLeastTwo i
        exact False.elim (snk (j,false)
          (by simp [orientedCrown, crown, crownRank, hi, hj0, Ne.symm hji]))


private theorem reaches_unique_sink {V : Type*} [Finite V] {D : Arc V} {t : V}
    (ac : acyclic D) (unique : uniqueSink D t) (v : V) : Relation.ReflTransGen D v t := by
  have reversed : acyclic (Function.swap D) := by
    intro x walk
    exact ac x (Relation.TransGen.swap (r := Function.swap D) x x walk)
  exact Relation.ReflTransGen.swap (r := Function.swap D) v t
    (source_reaches_vertices (Function.swap D) t reversed unique v)

private theorem arc_to_unique_sink_forces_only_successor {V : Type*} [Finite V]
    {D : Arc V} (ac : acyclic D) (nt : nontransitive D) {u t : V}
    (unique : uniqueSink D t) (direct : D u t) (v : V) (step : D u v) : v = t := by
  classical
  by_contra hvt
  have cannotReturn : ¬ Relation.ReflTransGen D v u :=
    fun walk => ac u (.head' step walk)
  have avoid {endpt : V} (walk : Relation.ReflTransGen D v endpt) :
      Relation.ReflTransGen (fun a b => D a b ∧ (a,b) ≠ (u,t)) v endpt := by
    induction walk with
    | refl => exact .refl
    | tail short last ih =>
      refine ih.tail ⟨last, ?_⟩
      intro h
      have hStart := (Prod.mk.inj h).1
      apply cannotReturn
      rw [← hStart]
      exact short
  have tail := avoid (reaches_unique_sink ac unique v)
  exact nt u t direct (.head' ⟨step, by simp [hvt]⟩ tail)

private theorem crown_edge_cases {r : ℕ} {p q : CrownVertex r} (edge : orientedCrown p q) :
    p = (0,false) ∨ q = (0,true) ∨ (q.2 = false ∧ q.1 ≠ 0) := by
  obtain ⟨i,b⟩ := p
  obtain ⟨j,c⟩ := q
  cases b <;> cases c <;>
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [orientedCrown, crown, crownRank, hi, hj] at *

theorem crown_orientation_unique (r : ℕ) (atLeastTwo : 2 ≤ r)
    (D : Arc (CrownVertex r)) (valid : ntSt crown D (0,false) (0,true)) :
    D = orientedCrown := by
  have witness := crown_has_certified_orientation r atLeastTwo
  obtain ⟨hOri, hAcyclic, hNt, hSource, hSink⟩ := valid
  have forward (p q : CrownVertex r) (edge : orientedCrown p q) : D p q := by
    rcases (hOri.1 p q).mp edge.1 with h | back
    · exact h
    · rcases crown_edge_cases edge with rfl | rfl | ⟨hSide, hPos⟩
      · exact False.elim (hSource.1 q back)
      · exact False.elim (hSink.1 p back)
      · have adjacent : crown q (0,true) := by
          simp [crown, hSide, hPos]
        have intoSink : D q (0,true) := ((hOri.1 _ _).mp adjacent).resolve_right (hSink.1 q)
        have pSink := arc_to_unique_sink_forces_only_successor hAcyclic hNt hSink intoSink p back
        exact False.elim (witness.2.2.2.2.1 q (pSink ▸ edge))
  funext p q
  apply propext
  refine ⟨?_, forward p q⟩
  intro edge
  have adjacent := (hOri.1 p q).mpr (.inl edge)
  rcases (witness.1.1 p q).mp adjacent with correct | opposite
  · exact correct
  · exact False.elim (hOri.2 p q edge (forward q p opposite))

theorem edge_factor_degree (v : Bool) : degree edgeFactor v = 1 := by
  change Nat.card {w : Bool // ¬ v = w} = 1
  have same : {w : Bool // ¬ v = w} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨!v, by cases v <;> decide⟩
      left_inv := by
        rintro ⟨w, h⟩
        apply Subtype.ext
        change (!v : Bool) = w
        cases v <;> cases w <;> simp_all
      right_inv := fun _ => rfl }
  rw [Nat.card_congr same, Nat.card_eq_fintype_card]
  simp

theorem edge_factor_orientation : ntSt edgeFactor edgeOrientation false true := by
  have inc (a b : Bool) (edge : edgeOrientation a b) : a.toNat < b.toNat := by
    obtain ⟨rfl, rfl⟩ := edge
    decide
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a b
    cases a <;> cases b <;> simp [edgeFactor, edgeOrientation]
  · intro a b edge back
    exact (inc _ _ edge).asymm (inc _ _ back)
  · intro a walk
    exact (Nat.lt_irrefl _) (rank_increases_along_paths inc walk)
  · intro a b edge walk
    obtain ⟨rfl, rfl⟩ := edge
    cases walk with
    | single alt => exact alt.2 rfl
    | tail _ alt =>
      obtain ⟨⟨rfl, _⟩, he⟩ := alt
      exact he rfl
  · intro a edge
    exact Bool.false_ne_true edge.2
  · intro a hs
    cases a
    · rfl
    · exact False.elim (hs false ⟨rfl,rfl⟩)
  · intro a edge
    exact Bool.false_ne_true edge.1.symm
  · intro a hs
    cases a
    · exact False.elim (hs true ⟨rfl,rfl⟩)
    · rfl


theorem edge_orientation_unique (D : Arc Bool) (valid : ntSt edgeFactor D false true) :
    D = edgeOrientation := by
  obtain ⟨hOri, hc, _, hSource, hSink⟩ := valid
  funext x y
  apply propext
  constructor
  · intro edge
    cases x <;> cases y
    · exact False.elim (acyclic_step_irrefl hc false edge)
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hSource.1 true edge)
    · exact False.elim (acyclic_step_irrefl hc true edge)
  · intro edge
    obtain ⟨rfl, rfl⟩ := edge
    exact ((hOri.1 false true).mp (by simp [edgeFactor] : edgeFactor false true)).resolve_right (hSink.1 false)

theorem product_transfer_exists {V W : Type*} [Finite V] [Finite W]
    (G : Arc V) (H E : Arc W) (sG tG : V) (sH tH : W)
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (knownFactor : ntSt H E sH tH) :
    (∃ D, ntSt G D sG tG) ↔
      (∃ F, ntSt (cartesian G H) F (sG,sH) (tG,tH)) := by
  constructor
  · rintro ⟨D, valid⟩
    exact ⟨cartesian D E, product_lifts_nt_st G D H E sG tG sH tH simpleG simpleH
      valid knownFactor⟩
  · rintro ⟨F, valid⟩
    exact ⟨horizontal F sH, (product_restricts_nt_st G H F sG tG sH tH simpleG simpleH valid).1⟩

theorem product_transfer_free_exists {V W : Type*} [Finite V] [Finite W]
    (G : Arc V) (H E : Arc W) (sH tH : W)
    (simpleG : simpleUndirected G) (simpleH : simpleUndirected H)
    (knownFactor : ntSt H E sH tH) :
    (∃ s t D, ntSt G D s t) ↔ (∃ s t F, ntSt (cartesian G H) F s t) := by
  constructor
  · rintro ⟨s, t, D, valid⟩
    exact ⟨(s,sH), (t,tH), cartesian D E,
      product_lifts_nt_st G D H E s t sH tH simpleG simpleH valid knownFactor⟩
  · rintro ⟨⟨s,g⟩, ⟨t,h⟩, F, valid⟩
    exact ⟨s, t, horizontal F g,
      (product_restricts_nt_st G H F s t g h simpleG simpleH valid).1⟩

end RegularOrientation
