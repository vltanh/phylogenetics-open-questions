import TimeConsistentEnumeration.Defs

namespace TimeConsistentEnumeration

variable {A V : Type*} {R H : V → V → Prop} {J : V → Prop}



theorem graphCopy_path {W : Type*} {f : V → W} (hinj : Function.Injective f)
    {x y : W} (h : Relation.TransGen (GraphCopy f R) x y) :
    ∃ a b, x = f a ∧ y = f b ∧ Relation.TransGen R a b := by
  induction h with
  | single h =>
    rcases h with ⟨a,b,rfl,rfl,hab⟩
    exact ⟨a,b,rfl,rfl,.single hab⟩
  | tail hp he ih =>
    rcases ih with ⟨a,b,hx,hy,hab⟩
    rcases he with ⟨c,d,hy',hz,hcd⟩
    have hbc : b = c := hinj (hy.symm.trans hy')
    subst c
    exact ⟨a,d,hx,hz,hab.tail hcd⟩

theorem graphCopy_acyclic_iff {W : Type*} {f : V → W}
    (hinj : Function.Injective f) : Acyclic (GraphCopy f R) ↔ Acyclic R := by
  constructor
  · intro h a ha
    apply h (f a)
    exact Relation.TransGen.lift f (fun u v huv => ⟨u,v,rfl,rfl,huv⟩) _ _ ha
  · intro h x hx
    rcases graphCopy_path hinj hx with ⟨a,b,hxa,hxb,hab⟩
    have heq : a = b := hinj (hxa.symm.trans hxb)
    subst b
    exact h a hab

theorem attach_no_incoming (p : Option V) : ¬ AttachGraph R H J p none := by
  intro h
  cases h

theorem attach_path_no_none {p : Option V}
    (h : Relation.TransGen (AttachGraph R H J) p none) : False := by
  cases h with
  | single he => exact attach_no_incoming _ he
  | tail hp he => exact attach_no_incoming _ he

/-- Every path between old vertices expands to a path in the original graph. -/
theorem attach_path_projects
    (hshort : ∀ u v, H u v → Relation.TransGen R u v) {a : V} {q : Option V}
    (h : Relation.TransGen (AttachGraph R H J) (some a) q) :
    ∃ b, q = some b ∧ Relation.TransGen R a b := by
  induction h with
  | single he =>
    cases he with
    | old hr => exact ⟨_, rfl, Relation.TransGen.single hr⟩
    | shortcut hh => exact ⟨_, rfl, hshort _ _ hh⟩
  | tail hp he ih =>
    rcases ih with ⟨b, hb, hab⟩
    cases hb
    cases he with
    | old hr => exact ⟨_, rfl, hab.tail hr⟩
    | shortcut hh => exact ⟨_, rfl, hab.trans (hshort _ _ hh)⟩

theorem attach_acyclic_iff
    (hshort : ∀ u v, H u v → Relation.TransGen R u v) :
    Acyclic (AttachGraph R H J) ↔ Acyclic R := by
  constructor
  · intro h v hv
    have hLift : Relation.TransGen (AttachGraph R H J) (some v) (some v) :=
      Relation.TransGen.lift some (fun _ _ he => AttachGraph.old he) _ _ hv
    exact h (some v) hLift
  · intro h p hp
    cases p with
    | none => exact attach_path_no_none hp
    | some a =>
      rcases attach_path_projects hshort hp with ⟨b, hb, hab⟩
      have hab' : a = b := Option.some.inj hb
      subst b
      exact h a hab

/-- These are exactly the four LCA timing comparisons contributed by a
    displayed three-taxon all-speciation gene tree. -/
theorem triple_arcs_are_shortcuts {r p a b c : V}
    (hrp : Relation.TransGen R r p) (hrc : Relation.TransGen R r c)
    (hpa : Relation.TransGen R p a) (hpb : Relation.TransGen R p b) :
    ∀ u v, TripleArcs r p a b c u v → Relation.TransGen R u v := by
  intro u v h
  rcases h with h | h | h | h <;> rcases h with ⟨rfl,rfl⟩
  · exact hrp
  · exact hrc
  · exact hpa
  · exact hpb

/-- Exact positive-triple conditioning. `hpaths` is the ordinary species
    ancestry of the four gadget arcs when q is displayed. -/
theorem triple_conditioning (requirements : Set A) (display : A → Prop) (q : A)
    (hpaths : display q → ∀ u v, H u v → Relation.TransGen R u v) :
    Consistent (insert q requirements) display (AttachGraph R H J) ↔
      Consistent requirements display R ∧ display q := by
  constructor
  · rintro ⟨hdisp,hacyc⟩
    have hq : display q := hdisp q (Set.mem_insert q requirements)
    exact ⟨⟨fun r hr => hdisp r (Set.mem_insert_of_mem q hr),
      (attach_acyclic_iff (hpaths hq)).mp hacyc⟩, hq⟩
  · rintro ⟨⟨hdisp,hacyc⟩,hq⟩
    refine ⟨?_, (attach_acyclic_iff (hpaths hq)).mpr hacyc⟩
    intro r hr
    rcases Set.mem_insert_iff.mp hr with hr | hr
    · simpa [hr] using hq
    · exact hdisp r hr

section SpeciesPaths
variable {S : Type*} [SemilatticeInf S]

/-- Distinct leaves force the pair LCA strictly above either leaf. -/
theorem pair_lca_strict {a b : S} (ha : IsMax a) (hb : IsMax b) (hne : a ≠ b) :
    a ⊓ b < a ∧ a ⊓ b < b := by
  constructor
  · apply lt_of_le_of_ne inf_le_left
    intro heq
    have hab : a ≤ b := by simpa [heq] using (inf_le_right : a ⊓ b ≤ b)
    exact hne (le_antisymm hab (ha hab))
  · apply lt_of_le_of_ne inf_le_right
    intro heq
    have hba : b ≤ a := by simpa [heq] using (inf_le_left : a ⊓ b ≤ a)
    exact hne (le_antisymm (hb hba) hba)

theorem triple_lca_outgroup_strict {a b c : S} (hc : IsMax c) (hne : c ≠ a) :
    (a ⊓ b) ⊓ c < c := by
  apply lt_of_le_of_ne inf_le_right
  intro heq
  have hca : c ≤ a := by
    have h : (a ⊓ b) ⊓ c ≤ a := le_trans inf_le_left inf_le_left
    simpa [heq] using h
  exact hne (le_antisymm hca (hc hca))

/-- No biological condition is hidden in `hpaths`: its four strict species
    ancestry comparisons follow from displaying ab|c and leaf maximality. -/
theorem displayed_triple_paths {a b c : S}
    (ha : IsMax a) (hb : IsMax b) (hc : IsMax c)
    (hab : a ≠ b) (hca : c ≠ a)
    (hdisplay : (a ⊓ b) ⊓ c < a ⊓ b) :
    ∀ u v, TripleArcs ((a ⊓ b) ⊓ c) (a ⊓ b) a b c u v → u < v := by
  intro u v h
  rcases h with h | h | h | h <;> rcases h with ⟨rfl,rfl⟩
  · exact hdisplay
  · exact triple_lca_outgroup_strict hc hca
  · exact (pair_lca_strict ha hb hab).1
  · exact (pair_lca_strict ha hb hab).2

end SpeciesPaths
end TimeConsistentEnumeration
