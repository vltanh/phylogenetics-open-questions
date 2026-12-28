module

public import HybridBudget.NetworkGraph

set_option autoImplicit false

@[expose] public section

namespace HybridBudget

open Finset Relation

variable {V : Type} {E F R S : V → V → Prop} {a b c x y z u v w ρ : V}
    {L : ℕ → V} {X Y : Finset ℕ} {T : Table} {k r : ℕ} {t : Triplet}
variable {W : Type} {f : W → V} {D : W → W → Prop} {s t' : W}

lemma cap_transfer [Fintype V] [Fintype W] (c : Cap E k)
    (inj : Function.Injective f)
    (ret : ∀ ⦃w⦄, Join D w → Join E (f w))
    (ring : ∀ ⦃u v⦄, Ring D u v → Path (Ring E) (f u) (f v)) :
    Cap D k := by
  intro u
  refine le_trans (card_le_card_of_injOn f ?_ inj.injOn) (c (f u))
  intro v hv
  obtain ⟨j,p⟩ := mem_region.mp hv
  exact mem_region.mpr ⟨ret j,path_map ring p⟩

lemma mass_transfer [Fintype V] [Fintype W] (inj : Function.Injective f)
    (ret : ∀ ⦃w⦄, Join D w → Join E (f w)) :
    mass D ≤ mass E :=
  card_le_card_of_injOn f (fun _ t => mem_joins.mpr (ret (mem_joins.mp t))) inj.injOn

structure ModelMap (E : V → V → Prop) (ρ : V) (D : W → W → Prop) (f : W → V) : Prop where
  inj : Function.Injective f
  full : ∀ v, Path E ρ v ↔ ∃ w, f w = v
  arc : ∀ a b, D a b ↔ E (f a) (f b)

lemma ModelMap.path (m : ModelMap E ρ D f) (p : Path D s t') : Path E (f s) (f t') :=
  path_map (fun _ _ e => .single ((m.arc _ _).mp e)) p

lemma ModelMap.lift (m : ModelMap E ρ D f) (g : Frame E ρ)
    (p : Path E (f s) (f t')) : Path D s t' := by
  have fn {v} (q : Path E (f s) v) : ∀ u, f u = v → Path D s u := by
    induction q with
    | refl => exact fun u e => (m.inj e).symm ▸ (.refl : Path D s s)
    | @tail y z p e ih =>
      rintro u rfl
      obtain ⟨a,rfl⟩ := (m.full y).mp (g.start e)
      exact .tail (ih a rfl) ((m.arc _ _).mpr e)
  exact fn p _ rfl

lemma ModelMap.ring (m : ModelMap E ρ D f) (p : Ring D s t') : Ring E (f s) (f t') := by
  have side {a b} (e : Side D a b) : Side E (f a) (f b) := e.imp (m.arc _ _).mp (m.arc _ _).mp
  refine ⟨side p.1,path_map ?_ p.2⟩
  intro a b e
  refine .single ⟨side e.1,?_⟩
  rintro (⟨h,g⟩|⟨h,g⟩)
  · exact e.2 (.inl ⟨m.inj h,m.inj g⟩)
  exact e.2 (.inr ⟨m.inj h,m.inj g⟩)

lemma ModelMap.join (m : ModelMap E ρ D f) (j : Join D s) : Join E (f s) := by
  intro eq
  apply j
  intro a b p q
  exact m.inj (eq ((m.arc _ _).mp p) ((m.arc _ _).mp q))

lemma ModelMap.in_card [Fintype V] [Fintype W] (m : ModelMap E ρ D f) (g : Frame E ρ)
    (s : W) : (region (Inp D s)).card = (region (Inp E (f s))).card := by
  refine card_bij (fun u _ => f u) ?_ (fun _ _ _ _ h => m.inj h) ?_
  · intro u e
    simpa [Inp,m.arc] using e
  intro v e
  have t : E v (f s) := by simpa [Inp] using e
  obtain ⟨u,rfl⟩ := (m.full v).mp (g.start t)
  exact ⟨u,mem_region.mpr ((m.arc _ _).mpr t),rfl⟩

lemma ModelMap.out_card [Fintype V] [Fintype W] (m : ModelMap E ρ D f) (g : Frame E ρ)
    (s : W) : (region (D s)).card = (region (E (f s))).card := by
  refine card_bij (fun u _ => f u) ?_ (fun _ _ _ _ h => m.inj h) ?_
  · intro u e
    simpa [m.arc] using e
  intro v e
  have t := mem_region.mp e
  obtain ⟨u,rfl⟩ := (m.full v).mp ((g.start t).tail t)
  exact ⟨u,mem_region.mpr ((m.arc _ _).mpr t),rfl⟩

lemma ModelMap.sel (m : ModelMap E ρ D f) (g : Frame E ρ) (s : Sel E S) :
    Sel D (fun x y => S (f x) (f y)) := by
  refine ⟨fun _ _ e => (m.arc _ _).mpr (s.sub e),?_,fun _ _ _ a b => m.inj (s.one a b)⟩
  intro u v e
  obtain ⟨a,t⟩ := s.enter ((m.arc _ _).mp e)
  obtain ⟨w,rfl⟩ := (m.full a).mp (g.start (s.sub t))
  exact ⟨w,t⟩

lemma ModelMap.back (m : ModelMap E ρ D f) (g : Frame E ρ)
    (sub : Part S E) (q : Path S u (f s)) : ∃ w, f w = u ∧
      Path (fun x y => S (f x) (f y)) w s := by
  suffices ∀ v, Path S v (f s) → ∃ w, f w = v ∧ Path (fun x y => S (f x) (f y)) w s from
    this _ q
  intro v p
  induction p using ReflTransGen.head_induction_on with
  | refl => exact ⟨s,rfl,.refl⟩
  | @head a b e _ ih =>
    obtain ⟨w,rfl,r⟩ := ih
    obtain ⟨z,rfl⟩ := (m.full a).mp (g.start (sub e))
    exact ⟨z,rfl,.head e r⟩

end HybridBudget
