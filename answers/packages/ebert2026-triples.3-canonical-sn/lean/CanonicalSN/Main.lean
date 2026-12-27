module

public import CanonicalSN.Defs

@[expose] public section

namespace CanonicalSN

variable {n : ℕ}

private theorem inside_pair (a b : Fin n) (S : Set (Fin n)) :
    inside s(a,b) S ↔ a ∈ S ∧ b ∈ S := by
  simp only [inside, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

private theorem leaf_initial (B : Rel n) (p : Pair n) : inside p (leafClosure B p) :=
  fun x hx _ h _ => h x hx

private theorem leaf_closed (B : Rel n) (p : Pair n) :
    ∀ a b, B a b → inside b (leafClosure B p) → inside a (leafClosure B p) := by
  intro a b hab hb x hx W hp hW
  exact hW a b hab (fun y hy => hb y hy W hp hW) x hx

private theorem leaf_mono {B : Rel n} {p q : Pair n} (h : inside p (leafClosure B q)) :
    leafClosure B p ⊆ leafClosure B q :=
  fun _ hx => hx _ h (leaf_closed B q)

private theorem cl_incl (B : Rel n) : Incl B (cl B) :=
  fun p q h _ covers => covers.1 p q h

private theorem cl_trans (B : Rel n) : Trans (cl B) :=
  fun p q r h₁ h₂ _ covers => covers.2.1 p q r (h₁ _ covers) (h₂ _ covers)

private theorem cl_refl (B : Rel n) (p : Pair n) (h : Carrier B p) : cl B p p := by
  intro C hC
  rcases h with h | ⟨x, rfl⟩
  · exact hC.2.2.2.1 p h
  · exact hC.2.2.2.2 x

private theorem cl_cross (B : Rel n) : Cross (cl B) := by
  intro a b c d q h ha hb C hC
  obtain ⟨p, hp | hp⟩ := h
  · exact hC.2.2.1 a b c d q ⟨p, Or.inl (hp _ hC)⟩ (ha _ hC) (hb _ hC)
  · exact hC.2.2.1 a b c d q ⟨p, Or.inr (hp _ hC)⟩ (ha _ hC) (hb _ hC)

private theorem to_singletons {B : Rel n} {p q : Pair n} (h : cl B p q) :
    inside p {x | cl B s(x,x) q} := by
  intro x hx
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  exact cl_cross B x x y y q
    ⟨s(x,x), Or.inl (cl_refl B s(x,x) (Or.inr ⟨x, rfl⟩))⟩ h h

private theorem from_singletons {B : Rel n} {p q : Pair n} (hp : Carrier B p)
    (h : inside p {x | cl B s(x,x) q}) : cl B p q := by
  revert hp h
  refine Sym2.inductionOn p fun a b hp h => ?_
  rcases (inside_pair a b _).mp h with ⟨ha, hb⟩
  exact cl_cross B a b a b q ⟨s(a,b), Or.inl (cl_refl B s(a,b) hp)⟩ ha hb

private theorem leaf_model (B : Rel n) :
    Covers B (fun p q => Carrier B p ∧ Carrier B q ∧ inside p (leafClosure B q)) := by
  constructor
  · intro p q h
    exact ⟨Or.inl ⟨q, Or.inl h⟩, Or.inl ⟨p, Or.inr h⟩, leaf_closed B q p q h (leaf_initial B q)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q r hp hq
    exact ⟨hp.1, hq.2.1, fun x hx => leaf_mono hq.2.2 (hp.2.2 x hx)⟩
  · intro a b c d q h hac hbd
    have hs : Carrier B s(a,b) := by
      obtain ⟨p, hp | hp⟩ := h
      · exact hp.1
      · exact hp.2.1
    exact ⟨hs, hac.2.1, (inside_pair a b _).mpr
      ⟨((inside_pair a c _).mp hac.2.2).1, ((inside_pair b d _).mp hbd.2.2).1⟩⟩
  · intro p hp
    exact ⟨Or.inl hp, Or.inl hp, leaf_initial B p⟩
  · intro a
    exact ⟨Or.inr ⟨a, rfl⟩, Or.inr ⟨a, rfl⟩, leaf_initial B s(a,a)⟩

theorem comparison_iff_inside {n : ℕ} (B : Rel n) (p q : Pair n)
    (hp : Carrier B p) (hq : Carrier B q) : cl B p q ↔ inside p (leafClosure B q) := by
  constructor
  · intro h
    exact (h _ (leaf_model B)).2.2
  · intro h
    have hs : ∀ a b, B a b → inside b {x | cl B s(x,x) q} → inside a {x | cl B s(x,x) q} := by
      intro a b hab hb
      have hs : Carrier B b := Or.inl ⟨a, Or.inr hab⟩
      exact to_singletons (cl_trans B a b q (cl_incl B a b hab) (from_singletons hs hb))
    exact from_singletons hp (fun x hx =>
      h x hx _ (to_singletons (cl_refl B q hq)) hs)

private theorem pair_lca (B : Rel n) (a b : Fin n) (h : Carrier B s(a,b)) :
    IsPairLCA B (cl B) a b s(a,b) := by
  have hi := (inside_pair a b _).mp (to_singletons (cl_refl B s(a,b) h))
  exact ⟨h, hi.1, hi.2, fun _ _ ha hb => from_singletons h ((inside_pair a b _).mpr ⟨ha, hb⟩)⟩

private theorem lca_equiv {B : Rel n} {a b : Fin n} {p q : Pair n}
    (hp : IsPairLCA B (cl B) a b p) (hq : IsPairLCA B (cl B) a b q) :
    cl B p q ∧ cl B q p :=
  ⟨hp.2.2.2 q hq.1 hq.2.1 hq.2.2.1, hq.2.2.2 p hp.1 hp.2.1 hp.2.2.1⟩

private theorem displays_pair {B : Rel n} {t : Triple n}
    (h₀ : Carrier B (low t)) (h₁ : Carrier B (outer₁ t)) (h₂ : Carrier B (outer₂ t)) :
    Displays B (cl B) t ↔ premise (cl B) t ∧ ¬ cl B (outer₁ t) (low t) := by
  have hp := pair_lca B t.x t.y h₀
  have hq := pair_lca B t.x t.z h₁
  have hr := pair_lca B t.y t.z h₂
  have transfer {a b c d : Pair n} (hab : cl B a b) (hbc : cl B b c) (hcd : cl B c d) :
      cl B a d :=
    cl_trans B a c d (cl_trans B a b c hab hbc) hcd
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hbc, hcb, hab, hba⟩
    have ea := lca_equiv hp ha
    have eb := lca_equiv hq hb
    have ec := lca_equiv hr hc
    have pq := transfer ea.1 hab eb.2
    have qr := transfer eb.1 hbc ec.2
    have rq := transfer ec.1 hcb eb.2
    exact ⟨⟨pq, cl_trans B _ _ _ pq qr, qr, rq⟩,
      fun hrev => hba (transfer eb.2 hrev ea.1)⟩
  · rintro ⟨⟨h₀₁, _, h₁₂, h₂₁⟩, h₁₀⟩
    exact ⟨_, _, _, hp, hq, hr, h₁₂, h₂₁, h₀₁, h₁₀⟩

private theorem seed_implies_iff (R : Set (Triple n)) (W : Set (Fin n)) :
    (∀ a b, seed R a b → inside b W → inside a W) ↔ closedLeaves R ∅ W := by
  constructor
  · intro h
    refine ⟨?_, by simp⟩
    intro t ht
    constructor
    · intro hxz
      have hi := h (low t) (outer₁ t) ⟨t, ht, rfl, Or.inl rfl⟩
        ((inside_pair t.x t.z W).mpr hxz)
      exact ((inside_pair t.x t.y W).mp hi).2
    · intro hyz
      have hi := h (low t) (outer₂ t) ⟨t, ht, rfl, Or.inr rfl⟩
        ((inside_pair t.y t.z W).mpr hyz)
      exact ((inside_pair t.x t.y W).mp hi).1
  · intro h a b hab hb
    obtain ⟨t, ht, rfl, rfl | rfl⟩ := hab
    · have hh := (inside_pair t.x t.z W).mp hb
      exact (inside_pair t.x t.y W).mpr ⟨hh.1, (h.1 t ht).1 hh⟩
    · have hh := (inside_pair t.y t.z W).mp hb
      exact (inside_pair t.x t.y W).mpr ⟨(h.1 t ht).2 hh, hh.1⟩

private theorem survivor_from_edges (B : Rel n) (t : Triple n)
    (h₀₁ : B (low t) (outer₁ t)) (h₀₂ : B (low t) (outer₂ t)) :
    Displays B (cl B) t ↔ t.z ∉ leafClosure B (low t) := by
  have h₀ : Carrier B (low t) := Or.inl ⟨outer₁ t, Or.inl h₀₁⟩
  have h₁ : Carrier B (outer₁ t) := Or.inl ⟨low t, Or.inr h₀₁⟩
  have h₂ : Carrier B (outer₂ t) := Or.inl ⟨low t, Or.inr h₀₂⟩
  have c₀₁ := cl_incl B _ _ h₀₁
  have c₀₂ := cl_incl B _ _ h₀₂
  have c₁₂ : cl B (outer₁ t) (outer₂ t) := from_singletons h₁
    ((inside_pair t.x t.z _).mpr
      ⟨((inside_pair t.x t.y _).mp (to_singletons c₀₂)).1,
        ((inside_pair t.y t.z _).mp (to_singletons (cl_refl B _ h₂))).2⟩)
  have c₂₁ : cl B (outer₂ t) (outer₁ t) := from_singletons h₂
    ((inside_pair t.y t.z _).mpr
      ⟨((inside_pair t.x t.y _).mp (to_singletons c₀₁)).2,
        ((inside_pair t.x t.z _).mp (to_singletons (cl_refl B _ h₁))).2⟩)
  have hreverse : cl B (outer₁ t) (low t) ↔ t.z ∈ leafClosure B (low t) := by
    rw [comparison_iff_inside B _ _ h₁ h₀, outer₁, inside_pair]
    exact and_iff_right ((inside_pair t.x t.y _).mp (leaf_initial B (low t))).1
  rw [displays_pair h₀ h₁ h₂, hreverse]
  exact and_iff_right ⟨c₀₁, c₀₂, c₁₂, c₂₁⟩

private theorem augmented_implies_iff (R A : Set (Triple n)) (W : Set (Fin n)) :
    (∀ a b, augmentedSeed R A a b → inside b W → inside a W) ↔ closedLeaves R A W := by
  constructor
  · intro h
    have hseed : ∀ a b, seed R a b → inside b W → inside a W :=
      fun a b hab => h a b (Or.inl hab)
    refine ⟨((seed_implies_iff R W).mp hseed).1, ?_⟩
    intro t ht hx hy
    have hi := h (outer₁ t) (low t) (Or.inr ⟨t, ht, Or.inl rfl, rfl⟩)
      ((inside_pair t.x t.y W).mpr ⟨hx, hy⟩)
    exact ((inside_pair t.x t.z W).mp hi).2
  · intro h a b hab hb
    rcases hab with hab | ⟨t, ht, ha, rfl⟩
    · exact (seed_implies_iff R W).mpr ⟨h.1, by simp⟩ a b hab hb
    · have hxy := (inside_pair t.x t.y W).mp hb
      have hz := h.2 t ht hxy.1 hxy.2
      rcases ha with rfl | rfl
      · exact (inside_pair t.x t.z W).mpr ⟨hxy.1, hz⟩
      · exact (inside_pair t.y t.z W).mpr ⟨hxy.2, hz⟩

private theorem augmented_closure (R A : Set (Triple n)) (q : Pair n) :
    leafClosure (augmentedSeed R A) q = SN R A q := by
  ext x
  constructor
  · intro h W hq hW
    exact h W hq ((augmented_implies_iff R A W).mpr hW)
  · intro h W hq hW
    exact h W hq ((augmented_implies_iff R A W).mp hW)

theorem survivor_iff {n : ℕ} (R : Set (Triple n)) (t : Triple n) (h : t ∈ R) :
    Displays (seed R) (cl (seed R)) t ↔ t.z ∉ SN R ∅ (low t) := by
  have hs : leafClosure (seed R) (low t) = SN R ∅ (low t) := by
    ext x
    constructor
    · intro hx W hw hc
      exact hx W hw ((seed_implies_iff R W).mpr hc)
    · intro hx W hw hc
      exact hx W hw ((seed_implies_iff R W).mp hc)
  rw [← hs]
  exact survivor_from_edges (seed R) t ⟨t, h, rfl, Or.inl rfl⟩ ⟨t, h, rfl, Or.inr rfl⟩

theorem augmented_survivor_iff {n : ℕ} (R A : Set (Triple n)) (t : Triple n) (h : t ∈ R) :
    Displays (augmentedSeed R A) (cl (augmentedSeed R A)) t ↔ t.z ∉ SN R A (low t) := by
  rw [← augmented_closure]
  exact survivor_from_edges (augmentedSeed R A) t
    (Or.inl ⟨t, h, rfl, Or.inl rfl⟩) (Or.inl ⟨t, h, rfl, Or.inr rfl⟩)

theorem augmented_comparison_iff {n : ℕ} (R A : Set (Triple n)) (p q : Pair n)
    (hp : Carrier (augmentedSeed R A) p) (hq : Carrier (augmentedSeed R A) q) :
    cl (augmentedSeed R A) p q ↔ inside p (SN R A q) := by
  rw [comparison_iff_inside _ _ _ hp hq, augmented_closure]

private theorem carrier_augmented {R A : Set (Triple n)} {p : Pair n}
    (h : Carrier (seed R) p) : Carrier (augmentedSeed R A) p := by
  rcases h with ⟨q, h | h⟩ | h
  · exact Or.inl ⟨q, Or.inl (Or.inl h)⟩
  · exact Or.inl ⟨q, Or.inr (Or.inl h)⟩
  · exact Or.inr h

theorem forbidden_activation_iff {n : ℕ} (R A : Set (Triple n)) (t : Triple n)
    (hs : allSupported R t) : enabled (cl (augmentedSeed R A)) t ↔ activeLeaf R A t := by
  let B := augmentedSeed R A
  have h₀ : Carrier B (low t) := carrier_augmented hs.1
  have h₁ : Carrier B (outer₁ t) := carrier_augmented hs.2.1
  have h₂ : Carrier B (outer₂ t) := carrier_augmented hs.2.2
  have hinit (p : Pair n) : inside p (SN R A p) := by
    rw [← augmented_closure]
    exact leaf_initial _ p
  have hxy := (inside_pair t.x t.y _).mp (hinit (low t))
  have hxz := (inside_pair t.x t.z _).mp (hinit (outer₁ t))
  have hyz := (inside_pair t.y t.z _).mp (hinit (outer₂ t))
  change enabled (cl B) t ↔ activeLeaf R A t
  unfold enabled premise activeLeaf
  rw [augmented_comparison_iff R A _ _ h₀ h₁, augmented_comparison_iff R A _ _ h₀ h₂,
    augmented_comparison_iff R A _ _ h₁ h₂, augmented_comparison_iff R A _ _ h₂ h₁,
    augmented_comparison_iff R A _ _ h₁ h₀, augmented_comparison_iff R A _ _ h₂ h₀]
  simp only [low, outer₁, outer₂, inside_pair] at *
  tauto

theorem supported_forbidden_absent {n : ℕ} (R A : Set (Triple n)) (t : Triple n)
    (hs : allSupported R t) (terminal : ¬ activeLeaf R A t) :
    ¬ Displays (augmentedSeed R A) (cl (augmentedSeed R A)) t := by
  intro hd
  have h₀ : Carrier (augmentedSeed R A) (low t) := carrier_augmented hs.1
  have h₁ : Carrier (augmentedSeed R A) (outer₁ t) := carrier_augmented hs.2.1
  have h₂ : Carrier (augmentedSeed R A) (outer₂ t) := carrier_augmented hs.2.2
  have hp := (displays_pair h₀ h₁ h₂).mp hd
  apply terminal ((forbidden_activation_iff R A t hs).mp ⟨hp.1, hp.2, ?_⟩)
  intro hrev
  exact hp.2 (cl_trans _ _ _ _ hp.1.2.2.1 hrev)

end CanonicalSN
