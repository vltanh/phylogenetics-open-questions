module

public import GalledMinors.Subtrees

@[expose] public section
namespace GalledMinors

noncomputable section

theorem occurs_patch {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (a : Finset V) : occurs (patch f t) a ↔ ∃ b, occurs t b ∧ f b = a := by
  induction t with
  | tip b => simp [patch,occurs]
  | splice l r b c il ir =>
    simp only [patch,occurs,il,ir]
    constructor
    · rintro (⟨z,hz,h'⟩|⟨z,hz,h'⟩)
      · exact ⟨z,Or.inl hz,h'⟩
      · exact ⟨z,Or.inr hz,h'⟩
    · rintro ⟨z,hz,h'⟩
      rcases hz with hz|hz
      · exact Or.inl ⟨z,hz,h'⟩
      · exact Or.inr ⟨z,hz,h'⟩

theorem patch_hit {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (P : Finset V → Prop) (h : hit (patch f t) P) : hit t (fun b => P (f b)) := by
  obtain ⟨a,ha,hp⟩ := h
  obtain ⟨b,hb,rfl⟩ := (occurs_patch f t a).mp ha
  exact ⟨b,hb,hp⟩

theorem patch_runs {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (P : Finset V → Prop) (h : runs t (fun b => P (f b))) : runs (patch f t) P := by
  induction t with
  | tip b => trivial
  | splice l r b c il ir =>
    exact ⟨il h.1,ir h.2.1,fun x y => h.2.2 (patch_hit f l P x) (patch_hit f r P y)⟩

theorem patch_linked {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (h : linked t) : linked (patch f t) := by
  induction t with
  | tip b => trivial
  | splice l r b c il ir =>
    exact ⟨il h.1,ir h.2.1,(occurs_patch f l _).mpr ⟨b,h.2.2.1,rfl⟩,
      (occurs_patch f r _).mpr ⟨c,h.2.2.2,rfl⟩⟩

theorem patch_ready {V : Type} (f : Finset V → Finset V) (t : Bags V)
    (k : ℕ) (h : Ready t k) (hs : ∀ b, (f b).card ≤ b.card)
    (hr : ∀ v, runs t (fun b => v ∈ f b)) : Ready (patch f t) k := by
  refine ⟨patch_linked _ _ h.join,fun v => patch_runs _ _ _ (hr v),?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := (occurs_patch f t a).mp ha
  exact (hs b).trans (h.size b hb)

theorem splice_ready {V : Type} (l r : Bags V) (b c : Finset V)
    (k : ℕ) (hl : Ready l k) (hr : Ready r k) (hb : occurs l b) (hc : occurs r c)
    (h : ∀ v, hit l (fun z => v ∈ z) → hit r (fun z => v ∈ z) → v ∈ b ∧ v ∈ c) :
    Ready (.splice l r b c) k := by
  refine ⟨⟨hl.join,hr.join,hb,hc⟩,fun v => ⟨hl.run v,hr.run v,h v⟩,?_⟩
  intro z hz
  exact Or.elim hz (hl.size z) (hr.size z)

theorem runs_false {V : Type} (t : Bags V) : runs t (fun _ => False) := by
  induction t with
  | tip b => trivial
  | splice l r b c il ir =>
    refine ⟨il,ir,?_⟩
    rintro ⟨_,_,hf⟩
    exact False.elim hf

theorem restricted_mem {V : Type} (D : V → Prop) (b : Finset V) (v : V) :
    v ∈ restricted D b ↔ v ∈ b ∧ D v := by
  simp [restricted]

theorem restrict_ready {V : Type} (t : Bags V) (D : V → Prop) (k : ℕ)
    (h : Ready t k) : Ready (patch (restricted D) t) k := by
  classical
  apply patch_ready _ _ _ h
  · intro b
    unfold restricted
    exact Finset.card_filter_le _ _
  · intro v
    by_cases hv : D v
    · simpa only [restricted_mem,hv,and_true] using h.run v
    · simpa only [restricted_mem,hv,and_false] using runs_false t

theorem squeeze_mem {V : Type} (D : V → Prop) (r p : V)
    (hr : D r) (b : Finset V) (v : V) :
    v ∈ squeeze D r p b ↔ (v ∈ b ∧ ¬D v) ∨ (r ∈ b ∧ v = p) := by
  classical
  simp only [squeeze,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    by_cases he : x = r
    · subst x
      simp [hx]
    · rw [ite_eq_right he]
      exact Or.inl ⟨hx,hx'.resolve_right he⟩
  · rintro (⟨hx,hx'⟩|⟨hx,rfl⟩)
    · have h : v ≠ r := by intro he; subst v; exact hx' hr
      exact ⟨v,⟨hx,Or.inl hx'⟩,ite_eq_right h⟩
    · exact ⟨r,⟨hx,Or.inr rfl⟩,ite_eq_left rfl⟩

theorem squeeze_ready {V : Type} (t : Bags V) (D : V → Prop) (r p : V)
    (hr : D r) (hp : ¬ D p) (k : ℕ) (h : Ready t k) (he : pairBag t p r) :
    Ready (patch (squeeze D r p) t) k := by
  classical
  apply patch_ready _ _ _ h
  · intro b
    unfold squeeze
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  · intro v
    by_cases hv : v = p
    · subst v
      have hu := runs_union t h.join _ _ (h.run p) (h.run r) (fun _ _ => he)
      simpa only [squeeze_mem D r p hr,hp,not_false_eq_true,and_true] using hu
    by_cases hd : D v
    · simpa only [squeeze_mem D r p hr,hv,hd,not_true_eq_false,and_false,or_self]
        using runs_false t
    · simpa only [squeeze_mem D r p hr,hv,hd,not_false_eq_true,and_true,and_false,or_false]
        using h.run v

end

end GalledMinors
