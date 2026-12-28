module

public import GalledMinors.Patches

@[expose] public section
namespace GalledMinors

noncomputable section

theorem tripod_mem {V : Type} (p q r v : V) :
    v ∈ tripod p q r ↔ v = p ∨ v = q ∨ v = r := by
  simp [tripod]

theorem tripod_ready {V : Type} (p q r : V) (k : ℕ) (hk : 2 ≤ k) :
    Ready (.tip (tripod p q r)) k := by
  classical
  refine ⟨trivial,fun _ => trivial,?_⟩
  intro b hb
  change tripod p q r = b at hb
  subst b
  unfold tripod
  have h := Finset.card_insert_le p ({q,r} : Finset V)
  have h' := Finset.card_insert_le q ({r} : Finset V)
  rw [Finset.card_singleton] at h'
  omega

theorem attachment_ready {V : Type} (t : Bags V) (D : V → Prop)
    (p q r : V) (hr : D r) (hp : ¬D p) (hq : ¬D q) (k : ℕ) (hk : 2 ≤ k)
    (h : Ready t k) (he : pairBag t p r) (u : Finset V)
    (hu : occurs t u) (hru : r ∈ u) (hqu : q ∈ u) :
    Ready (.splice (patch (squeeze D r p) t) (.tip (tripod p q r))
      (squeeze D r p u) (tripod p q r)) k := by
  refine splice_ready _ _ _ _ _ (squeeze_ready t D r p hr hp k h he)
    (tripod_ready p q r k hk) ((occurs_patch _ _ _).mpr ⟨u,hu,rfl⟩) rfl ?_
  rintro x hx ⟨b,hb,ha⟩
  change tripod p q r = b at hb
  subst b
  refine ⟨(squeeze_mem D r p hr u x).mpr ?_,ha⟩
  rcases (tripod_mem p q r x).mp ha with rfl|rfl|rfl
  · exact Or.inr ⟨hru,rfl⟩
  · exact Or.inl ⟨hqu,hq⟩
  · obtain ⟨z,_,hz⟩ := patch_hit _ _ _ hx
    rcases (squeeze_mem D _ p hr z x).mp hz with hu'|hu'
    · exact False.elim (hu'.2 hr)
    · exact Or.inr ⟨hru,hu'.2⟩

theorem retrofit_ready {V : Type} (t : Bags V) (D : V → Prop)
    (p q r : V) (hr : D r) (hp : ¬D p) (hq : ¬D q) (k : ℕ) (hk : 2 ≤ k)
    (h : Ready t k) (he : pairBag t p r) (u : Finset V)
    (hu : occurs t u) (hru : r ∈ u) (hqu : q ∈ u) :
    Ready (retrofit t D p q r u u) k := by
  have ht := attachment_ready t D p q r hr hp hq k hk h he u hu hru hqu
  refine splice_ready _ _ _ _ _ ht (restrict_ready _ _ _ h) (Or.inr rfl)
    ((occurs_patch _ _ _).mpr ⟨u,hu,rfl⟩) ?_
  intro x hx hx'
  obtain ⟨b,_,hb⟩ := patch_hit _ _ _ hx'
  have hd := ((restricted_mem D b x).mp hb).2
  have hxtr : x ∈ tripod p q r := by
    rcases (hit_splice _ _ _ _ _).mp hx with h₁|h₁
    · obtain ⟨z,_,hz⟩ := patch_hit _ _ _ h₁
      rcases (squeeze_mem D r p hr z x).mp hz with hu'|hu'
      · exact False.elim (hu'.2 hd)
      · exact (tripod_mem _ _ _ _).mpr (Or.inl hu'.2)
    · obtain ⟨z,hz,hz'⟩ := h₁
      change tripod p q r = z at hz
      exact hz.symm ▸ hz'
  refine ⟨hxtr,(restricted_mem D u x).mpr ⟨?_,hd⟩⟩
  rcases (tripod_mem _ _ _ _).mp hxtr with rfl|rfl|rfl
  · exact False.elim (hp hd)
  · exact False.elim (hq hd)
  · exact hru

theorem retained_pair {V : Type} (t : Bags V) (D : V → Prop) (p q r : V)
    (hr : D r) (u : Finset V) (x y : V) (hxy : pairBag t x y)
    (ha : (D x ∧ D y) ∨ (¬ D x ∧ ¬ D y) ∨ (x ∈ tripod p q r ∧ y ∈ tripod p q r)) :
    pairBag (retrofit t D p q r u u) x y := by
  obtain ⟨b,hb,hx,hy⟩ := hxy
  rcases ha with h|h|h
  · exact ⟨restricted D b,Or.inr ((occurs_patch _ _ _).mpr ⟨b,hb,rfl⟩),
      (restricted_mem _ _ _).mpr ⟨hx,h.1⟩,(restricted_mem _ _ _).mpr ⟨hy,h.2⟩⟩
  · exact ⟨squeeze D r p b,Or.inl (Or.inl ((occurs_patch _ _ _).mpr ⟨b,hb,rfl⟩)),
      (squeeze_mem _ _ _ hr _ _).mpr (Or.inl ⟨hx,h.1⟩),
      (squeeze_mem _ _ _ hr _ _).mpr (Or.inl ⟨hy,h.2⟩)⟩
  · exact ⟨tripod p q r,Or.inl (Or.inr rfl),h⟩

theorem add_marriage {V : Type} (R S : V → V → Prop) (D : V → Prop) (p q r : V)
    (hr : D r) (hp : ¬D p) (hq : ¬D q) (k : ℕ) (hk : 2 ≤ k)
    (h : Width R k) (hpr : R p r) (hqr : R q r)
    (hs : ∀ x y, S x y → (x ∈ tripod p q r ∧ y ∈ tripod p q r) ∨
      (R x y ∧ (D x ↔ D y))) : Width S k := by
  obtain ⟨t,ht,hv,he⟩ := h
  obtain ⟨u,hu,hqu,hru⟩ := he _ _ hqr
  refine ⟨retrofit t D p q r u u,retrofit_ready t D p q r hr hp hq k hk ht
    (he _ _ hpr) u hu hru hqu,?_,?_⟩
  · intro x
    obtain ⟨b,hb,hx⟩ := hv x
    have hall : (D x ∧ D x) ∨ (¬ D x ∧ ¬ D x) ∨ (x ∈ tripod p q r ∧ x ∈ tripod p q r) := by
      by_cases hd : D x
      · exact Or.inl ⟨hd,hd⟩
      · exact Or.inr (Or.inl ⟨hd,hd⟩)
    obtain ⟨a,ha,hy,_⟩ := retained_pair t D p q r hr u x x ⟨b,hb,hx,hx⟩ hall
    exact ⟨a,ha,hy⟩
  · intro x y hxy
    rcases hs x y hxy with h'|⟨h',hd⟩
    · exact ⟨tripod p q r,Or.inl (Or.inr rfl),h'⟩
    apply retained_pair t D p q r hr u x y (he x y h')
    by_cases hx : D x
    · exact Or.inl ⟨hx,hd.mp hx⟩
    · exact Or.inr (Or.inl ⟨hx,mt hd.mpr hx⟩)

end

end GalledMinors
