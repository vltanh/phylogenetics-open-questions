module

public import ReflectiveLevel.Closure
public import ReflectiveLevel.GapLower
public import ReflectiveLevel.Witnesses

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

variable {X : Type} {T : Profile X} {i j l x y z a b c u v : X} {k : ℕ}
variable {f : X → Fin 5} {U : Profile X}

lemma ReflectCap.raise {r : ℕ} (h : ReflectCap T k) (le : k ≤ r) : ReflectCap T r := by
  obtain ⟨n,N,b,c,p⟩ := h
  exact ⟨n,N,b,(cap_iff b).mp (((cap_iff b).mpr c).mono le),p⟩

lemma tree_profile (X : Type) [Fintype X] [Nonempty X] : ∃ T : Profile X, ReflectCap T 0 := by
  obtain ⟨n,N,b,_⟩ := universal (X:=X)
  obtain ⟨S,s⟩ := exists_sel N.Arc
  have g := (graph b).fixed s (fun _ => False)
  have zero : mass (Fixed N.Arc S (fun _ => False)) ≤ 0 := by
    rw [mass_fixed s]
    simp
  obtain ⟨m,M,d,c,_⟩ := realize g (cap_of_mass zero)
  exact ⟨Displays M,m,M,d,c,rfl⟩

lemma plant_wf (w : WellFormed U) : WellFormed (Plant f U) := by
  refine ⟨?_,fun _ _ _ t => t.1⟩
  have swap {a b c} (t : Plant f U a b c) : Plant f U b a c := by
    obtain ⟨⟨ab,ac,bc⟩,t⟩ := t
    refine ⟨⟨ab.symm,bc,ac⟩,?_⟩
    split at t
    next e =>
      rw [ite_eq_left (show f b = f a ∧ f b = f c from ⟨e.1.symm,e.1.symm.trans e.2⟩)]
      exact (w.1 _ _ _).mp t
    next e =>
      rw [ite_eq_right (show ¬(f b = f a ∧ f b = f c) from
        fun h => e ⟨h.1.symm,h.1.symm.trans h.2⟩)]
      exact t.imp Eq.symm Gap.swap
  exact fun _ _ _ => ⟨swap,swap⟩

lemma planted_cross (f : X → Fin 5) (U : Profile X) : Across (Plant f U) Gap f := by
  intro i j l dt no
  exact (and_iff_right dt).trans (iff_of_eq (ite_eq_right no))

lemma planted_view {g : Fin 5 → X} (eq : Function.RightInverse g f) (U : Profile X) :
    Pull (Plant f U) g = Gap := by
  have w := (show Reflective Gap from ⟨3,Gap.reflects⟩).data.2.1
  funext i j l
  simp only [Pull,Plant,eq i,eq j,eq l,DistinctTriple,eq.injective.ne_iff]
  apply propext
  constructor
  · rintro ⟨d,t⟩
    rw [ite_eq_right (fun p => d.1 p.1)] at t
    exact t.resolve_left d.1
  intro t
  have d := w.2 _ _ _ t
  exact ⟨d,by rw [ite_eq_right (fun p => d.1 p.1)];exact .inr t⟩

lemma plant_local [Fintype X] (surj : Function.Surjective f) (r : ReflectCap U 0) (i) :
    ReflectCap (view (Plant f U) (fiber f i)) 0 := by
  have : Nonempty ↥(fiber f i) := by
    obtain ⟨a,t⟩ := surj i
    exact ⟨a,mem_fiber.mpr t⟩
  have eq : view (Plant f U) (fiber f i) = view U (fiber f i) := by
    funext a b c
    have hx (x : ↥(fiber f i)) : f x.val = i := mem_fiber.mp x.property
    simp only [view,Pull,Plant,hx,and_self,ite_true]
    exact propext (and_iff_right_of_imp (r |> fun p =>
      (show Reflective U from ⟨_,p⟩).data.2.1.2 _ _ _))
  rw [eq]
  exact r.pull Subtype.val_injective

theorem graft_gap {X : Type} [Fintype X] (f : X → Fin 5) (surj : Function.Surjective f)
    (U : Profile X) (tree : ReflectCap U 0) : Separated (Plant f U) := by
  have := (show Reflective U from ⟨_,tree⟩).data.1
  have w := plant_wf (f:=f) (show Reflective U from ⟨_,tree⟩).data.2.1
  obtain ⟨g,eq⟩ := Classical.axiomOfChoice surj
  have sec : Function.RightInverse g f := eq
  refine ⟨Goal.consistent.mp (assemble w surj (planted_cross _ _)
      (Goal.consistent.mpr Gap.contains) (fun i => Goal.of_reflect
        ((plant_local surj tree i).raise (Nat.zero_le _)))),?_,
    Goal.reflect.mp (assemble w surj (planted_cross _ _) (Goal.reflect.mpr Gap.reflects)
      (fun i => Goal.of_reflect ((plant_local surj tree i).raise (Nat.zero_le _)))),?_⟩
  · intro h
    apply Gap.no_containment
    rw [← planted_view sec U]
    exact h.pull sec.injective
  intro h
  apply Gap.no_reflection
  rw [← planted_view sec U]
  exact h.pull sec.injective

theorem arbitrary_size_gap (n : ℕ) (large : 5 ≤ n) :
    ∃ T : Profile (Fin n), Separated T := by
  let f := fun i : Fin n => (⟨min i.val 4,by omega⟩ : Fin 5)
  have surj : Function.Surjective f := by
    intro j
    refine ⟨⟨j.val,by omega⟩,Fin.ext ?_⟩
    change min j.val 4 = j.val
    exact Nat.min_eq_left (by omega)
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨U,t⟩ := tree_profile (Fin n)
  exact ⟨_,graft_gap f surj U t⟩

end ReflectiveLevel
