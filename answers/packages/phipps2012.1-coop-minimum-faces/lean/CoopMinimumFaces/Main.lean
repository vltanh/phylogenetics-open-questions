module

public import CoopMinimumFaces.Routes
public import CoopMinimumFaces.Capacity
public import CoopMinimumFaces.Profiles
public import CoopMinimumFaces.AreaRatio

set_option autoImplicit false

@[expose] public section

namespace CoopMinimumFaces.Proof

/-- `lem:degree` -/
theorem normalized_size_bounds (g : PlaneMap) (h : normalized g) :
    hiddenCount g + 2 ≤ g.terminals.length + 2 * rank g ∧
    g.edges.length + 3 ≤ 2 * g.terminals.length + 3 * rank g := by
  exact degree_bounds h

/-- `thm:size` -/
theorem compressed_network (g : PlaneMap) (d : MetricTable) (h : isCOOP g) (dist : realizes g d) :
    ∃ small, normalized small ∧ realizes small d ∧
      small.terminals.length = g.terminals.length ∧ rank small ≤ rank g ∧
      rank small + g.terminals.length.choose 2 ≤ (g.terminals.length.choose 2).choose 2 + 1 ∧
      small.vertices.card + 2 * g.terminals.length.choose 2 ≤
        2 * g.terminals.length + 2 * (g.terminals.length.choose 2).choose 2 := by
  exact thin_realization g d h dist

/-- `thm:cert` -/
theorem distance_certificate (g : PlaneMap) (d : MetricTable) (w : nonnegative g) :
    realizes g d ↔ ∃ p, satisfiesPotential g d p := by
  exact potentials_characterize w

/-- `thm:dual` -/
theorem cut_from_network (g : PlaneMap) (d : MetricTable) (h : isCOOP g) (hr : realizes g d) :
    ∃ dual, diskEmbedded dual ∧ dual.terminals.length = g.terminals.length ∧
      cutRealizes dual d ∧ hiddenCount dual = rank g := by
  exact to_cut_model h hr

/-- `thm:dual` -/
theorem network_from_cut (g : PlaneMap) (d : MetricTable) (h : diskEmbedded g)
    (hd : 3 ≤ g.terminals.length) (hr : cutRealizes g d)
    (ok : wellFormedTable g.terminals.length d) :
    ∃ coop, normalized coop ∧ coop.terminals.length = g.terminals.length ∧
      realizes coop d ∧ rank coop ≤ hiddenCount g := by
  exact of_cut_model h hd hr ok

/-- `thm:size` -/
theorem small_realization (g : PlaneMap) (d : MetricTable)
    (h : isCOOP g) (dist : realizes g d) :
    ∃ small, normalized small ∧ realizes small d ∧
      small.terminals.length = g.terminals.length ∧ rank small ≤ rank g ∧
      small.vertices.card ≤ g.terminals.length + 2 * Nat.choose (Nat.choose g.terminals.length 2) 2 := by
  obtain ⟨s, hs, hd, ht, hk, _, hv⟩ := compressed_network g d h dist
  have hg := pairs_growth h.2.1
  exact ⟨s, hs, hd, ht, hk, by omega⟩

/-- `thm:cert` -/
theorem certificate_exact (g : PlaneMap) (d : MetricTable) (c : connected g) (w : nonnegative g)
    (terms : ∀ t ∈ g.terminals, t ∈ g.vertices) :
    realizes g d ↔ ∃ p, satisfiesPotential g d p := by
  exact (fun (_ : connected g) (_ : ∀ t ∈ g.terminals, t ∈ g.vertices) =>
    distance_certificate g d w) c terms

/-- `lem:nesting` -/
theorem cheapest_sides_are_nested (g : PlaneMap) (w : nonnegative g)
    (allGaps : g.terminals.toFinset ⊆ g.vertices)
    {a b : Finset ℕ} (ab : a ⊆ b) (bgaps : b ⊆ g.terminals.toFinset) :
    (∃ u, minimalCheapest g a u) ∧ (∃ v, minimalCheapest g b v) ∧
    ∀ u v, minimalCheapest g a u → minimalCheapest g b v → u ⊆ v := by
  exact ⟨minimal_exists w allGaps (ab.trans bgaps), minimal_exists w allGaps bgaps,
    fun _ _ => minimal_nested w ab⟩

/-- `thm:dual` -/
theorem bounded_faces_iff_bounded_hidden (n cap : ℕ) (d : MetricTable)
    (nt : 3 ≤ n) (dist : wellFormedTable n d) :
    (∃ g, isCOOP g ∧ g.terminals.length = n ∧ realizes g d ∧ rank g ≤ cap) ↔
    ∃ dual, diskEmbedded dual ∧ dual.terminals.length = n ∧
      cutRealizes dual d ∧ hiddenCount dual ≤ cap := by
  constructor
  · rintro ⟨g, hg, rfl, hr, hc⟩
    obtain ⟨dual, h, e, hcut, k⟩ := cut_from_network _ _ hg hr
    exact ⟨dual,h,e,hcut,k.le.trans hc⟩
  · rintro ⟨dual, h, rfl, hcut, hc⟩
    obtain ⟨g, hg, e, hr, k⟩ := network_from_cut _ _ h nt hcut dist
    exact ⟨g,hg.1,e,hr,k.trans hc⟩

/-- `cor:edge` -/
theorem faces_lower_from_edges (n lower : ℕ) (d : MetricTable)
    (bound : ∀ g, diskEmbedded g → g.terminals.length = n → realizes g d →
      lower ≤ g.edges.length)
    (g : PlaneMap) (coop : isCOOP g) (nTaxa : g.terminals.length = n) (values : realizes g d) :
    lower + 3 ≤ 2 * n + 3 * rank g := by
  obtain ⟨s, hs, hd, ht, hk, _⟩ := small_realization g d coop values
  have he := bound s hs.1.1 (ht.trans nTaxa) hd
  have hb := (normalized_size_bounds s hs).2
  omega


/-- `lem:expose` -/
theorem peeling_preserves_distances (m : ℤ) (S : Filling.Support) (D : Filling.Table)
    (h : ℤ → ℕ) (H : Filling.Cap m S D h) :
    Filling.Safe (m+1) (Filling.Expose m S h) (Filling.Appended m D h) := by
  exact H.safe_exposed

/-- `lem:bands` -/
theorem peeling_preserves_bands (m : ℤ) (S : Filling.Support) (D : Filling.Table)
    (h : ℤ → ℕ) (H : Filling.Cap m S D h) (f : ℤ → Bool)
    (color : Filling.BandColor m f) : Filling.TwoBands m S h f := by
  exact H.two_bands color

/-- `thm:shell` -/
theorem shelling_routes (m : ℤ) (E : Filling.Links) (L : Filling.Marks) (A : Filling.Region)
    (D : Filling.Table) (S : Filling.Support) (plan : Filling.Plan E m L A D)
    (bd : Filling.Bounded m S) (s : Filling.Safe m S D) :
    Filling.Tight E A m L S := by
  exact plan.routes bd s

/-- `lem:load` -/
theorem paths_give_capacity (g : PlaneMap) (W : Filling.Demands) (w : Filling.Prices)
    (h : diskEmbedded g) (plain : simple g)
    (b : Filling.Bounded (Filling.last g) (Filling.demanded W)) (hw : Filling.allowed W w)
    (routes : Filling.Tight (Filling.links g) g.vertices (Filling.last g)
      (Filling.marks g) (Filling.demanded W)) :
    ∃ P, diskEmbedded (Filling.loaded g W w P) ∧
      cutRealizes (Filling.loaded g W w P) (Filling.metric W w) := by
  exact routes.install h plain b hw

/-- `thm:filling` -/
theorem network_from_shelling (g : PlaneMap) (D : Filling.Table)
    (W : Filling.Demands) (w : Filling.Prices)
    (disk : diskEmbedded g) (plain : simple g) (nt : 3 ≤ g.terminals.length)
    (plan : Filling.Plan (Filling.links g) (Filling.last g) (Filling.marks g) g.vertices D)
    (bd : Filling.Bounded (Filling.last g) (Filling.demanded W))
    (s : Filling.Safe (Filling.last g) (Filling.demanded W) D) (hw : Filling.allowed W w) :
    ∃ coop, normalized coop ∧ coop.terminals.length = g.terminals.length ∧
      realizes coop (Filling.metric W w) ∧ rank coop ≤ hiddenCount g := by
  have R := shelling_routes _ _ _ _ _ _ plan bd s
  obtain ⟨P,h,c⟩ := paths_give_capacity g W w disk plain bd hw R
  exact network_from_cut (Filling.loaded g W w P) _ h nt c (hw.well _)

/-- `lem:area` -/
theorem flat_edge_bound (a b c d : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1)
    (hab : -1 ≤ b-a ∧ b-a ≤ 1) (hcd : -1 ≤ d-c ∧ d-c ≤ 1) :
    2 * (a*d - b*c) ≤ Area.bit ((a = 0) ≠ (c = 0)) +
      Area.bit ((a = b) ≠ (c = d)) + Area.bit ((b = 0) ≠ (d = 0)) := by
  exact Area.lattice a b c d ha hb hc hd hab hcd

/-- `lem:area` -/
theorem geodesic_sides {I V : Type} [Fintype I] {s : Equiv.Perm I} {p : I → V → ℤ}
    {d : V → V → ℤ} {path : I → V → Set V} (h : Area.Fans s p d path) (x y : V) :
    Area.changes s (fun i => p i x < p i y) ≤ 2 := by
  exact Area.side_changes h x y

/-- `lem:area` -/
theorem disk_area_with_boundary {I V T : Type} [Fintype I] [Fintype T] {s : Equiv.Perm I}
    {r : I → V} {p : I → V → ℤ} {f : T → V × V × V}
    (h : Area.DiskData s r f p) (q : V → V → ℤ)
    (alt : ∀ x y, q x y = -q y x) (cap : ∀ x y, Area.variation s p x y + q x y ≤ 4) :
    2 * Area.area s (fun i j => p i (r j)) + ∑ i, q (r i) (r (s i)) ≤ 12 * (Fintype.card T : ℤ) := by
  exact Area.integral h q alt cap

/-- `lem:area` -/
theorem disk_area {I V T : Type} [Fintype I] [Fintype T] {s : Equiv.Perm I}
    {r : I → V} {p : I → V → ℤ} {f : T → V × V × V}
    (h : Area.DiskData s r f p) :
    Area.area s (fun i j => p i (r j)) ≤ 6 * (Fintype.card T : ℤ) := by
  exact Area.estimate h

/-- `lem:increase` -/
theorem area_difference {I : Type} [Fintype I] (A B : I → I → ℤ) (e : Equiv.Perm I) :
    2 * (Area.area e A - Area.area e B) =
    ∑ i, ∑ j, (A i j - B i j) * (Area.mixed e A i j + Area.mixed e B i j) := by
  exact Area.polarization A B e

/-- `lem:increase` -/
theorem area_monotone {I : Type} [Fintype I] {s : Equiv.Perm I}
    {A B : I → I → ℤ} (ha : Area.regular s A) (hb : Area.regular s B)
    (hl : ∀ i j, B i j ≤ A i j) (hd : ∀ i, B i i = A i i)
    (hr : ∀ i, B i (s i) = A i (s i)) (hl' : ∀ i, B (s i) i = A (s i) i) :
    Area.area s B ≤ Area.area s A := by
  exact Area.monotone ha hb hl hd hr hl'

/-- `lem:increase` -/
theorem area_comparison {I : Type} [Fintype I] {s : Equiv.Perm I}
    {A B : I → I → ℤ} (ha : Area.UnitTable s A) (hb : Area.UnitTable s B)
    (u v : ℤ) (hu : 0 ≤ u) (hv : u ≤ v) (hl : ∀ i j, u * B i j ≤ v * A i j) :
    u^2 * (Area.area s B + 2 * (Fintype.card I : ℤ)) ≤
      v^2 * (Area.area s A + 2 * (Fintype.card I : ℤ)) := by
  exact Area.ratio ha hb u v hu hv hl

/-- `thm:support` -/
theorem support_lower_bound {I V T : Type} [Fintype I] [Fintype T] {s : Equiv.Perm I}
    {r : I → V} {p : I → V → ℤ} {f : T → V × V × V}
    (h : Area.DiskData s r f p) (B : I → I → ℤ)
    (ha : Area.regular s (fun i j => p i (r j))) (hb : Area.regular s B)
    (hl : ∀ i j, B i j ≤ p i (r j)) (hd : ∀ i, B i i = p i (r i))
    (hr : ∀ i, B i (s i) = p i (r (s i))) (hl' : ∀ i, B (s i) i = p (s i) (r i)) :
    Area.area s B ≤ 6 * (Fintype.card T : ℤ) := by
  exact Area.support_bound h B ha hb hl hd hr hl'

/-- `thm:circle` -/
theorem cycle_formula {I : Type} [Fintype I] {s : Equiv.Perm I}
    {n : ℕ} {D : I → I → ℤ} (h : Area.IsCycle s D n) :
    Area.area s D = (n : ℤ) * (2 * n - 4 - Area.parity n) := by
  exact Area.cycle_area h

/-- `thm:circle` -/
theorem isometric_disk_bound {I V T : Type} [Fintype I] [Fintype T] {s : Equiv.Perm I}
    {r : I → V} {p : I → V → ℤ} {f : T → V × V × V}
    {n : ℕ} (h : Area.DiskData s r f p)
    (g : Area.IsCycle s (fun i j => p i (r j)) n) (hr : Function.Injective r)
    (hs : ∀ i, s (s i) ≠ i) (k : ℕ) (euler : Fintype.card T + 2 = 2 * k + n) :
    (n : ℤ)^2 - (4 + Area.parity n) * n + 6 ≤ 6 * (k : ℤ) := by
  exact Area.interior_bound h g hr hs k euler

/-- `thm:loss` -/
theorem contracting_disk_bound {I V T : Type} [Fintype I] [Fintype T] {s : Equiv.Perm I}
    {r : I → V} {p : I → V → ℤ} {f : T → V × V × V}
    {n : ℕ} (h : Area.DiskData s r f p) {C : I → I → ℤ}
    (hd : Area.UnitTable s (fun i j => p i (r j))) (hc : Area.UnitTable s C)
    (g : Area.IsCycle s C n) (u v : ℤ) (hu : 0 ≤ u) (hv : u ≤ v)
    (hl : ∀ i j, u * C i j ≤ v * p i (r j)) :
    u^2 * n * (2 * (n : ℤ) - 2 - Area.parity n) ≤
      v^2 * (6 * (Fintype.card T : ℤ) + 2 * n) := by
  exact Area.density h hd hc g u v hu hv hl

/-- `thm:loss` -/
theorem annular_transfer (n m i j x y l : ℤ) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hx : |n*x-m*i| ≤ n) (hy : |n*y-m*j| ≤ n) (hl : Area.circ m x y + 2 ≤ l) :
    m * Area.circ n i j ≤ n * l := by
  exact Area.collar n m i j x y l hn hm hx hy hl

/-- `lem:profiles` -/
theorem outside_profile_bound {α β : Type} [LinearOrder α] [LinearOrder β]
    (δ : α → β → ℤ) (h : Filling.Monge δ) (a z : α)
    (first : ∀ i, a ≤ i) (last : ∀ i, i ≤ z)
    (r : ℕ) (bound : ∀ i b, 0 ≤ δ i b ∧ δ i b ≤ (r : ℤ)) :
    ∃ tag : β → Fin (2*r + 1), ∀ b c, tag b = tag c →
      ∀ i, δ i b - δ a b = δ i c - δ a c := by
  exact h.classes a z first last r bound

/-- `lem:profiles` -/
theorem outside_transfer {α β γ : Type} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    (δ : α → β → ℤ) (h : Filling.Monge δ)
    (p : γ → α → ℤ) (dist : Filling.Monge fun x a => -p x a)
    (H : γ → β → ℤ) (env : ∀ x, Filling.Envelope δ (p x) (H x)) :
    Filling.Monge H := by
  exact h.transport dist env

/-- `lem:profiles` -/
theorem internal_transfer {α β : Type} [LinearOrder α] [LinearOrder β]
    (δ : α → α → ℤ) (symm : ∀ a b, δ a b = δ b a)
    (nest : Filling.Nested δ) (p : β → α → ℤ) (dist : Filling.Monge fun x a => -p x a)
    (Q : β → β → ℤ) (env : Filling.DoubleEnvelope δ p Q) :
    Filling.Nested Q := by
  exact env.nested symm nest dist

/-- `lem:across` -/
theorem cross_test {α β : Type} (δ : α → β → ℤ) (p : α → ℤ) (q : β → ℤ)
    (H : β → ℤ) (G : α → ℤ)
    (left : Filling.Envelope δ p H) (right : Filling.Envelope (fun b a => δ a b) q G)
    (k : ℤ) : (∀ a b, δ a b ≤ p a + q b + k) ↔
      ∀ a, ∃ b, H b + G a ≤ δ a b + k := by
  exact Filling.across left right k

end CoopMinimumFaces.Proof
