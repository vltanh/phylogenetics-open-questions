module

public import TripletPareto.LiftData
public import TripletPareto.Hierarchy

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem finite_laminar : ∀ t ∈ examples, ∀ M ∈ cladeList t, ∀ N ∈ cladeList t,
    ∀ x, has M x → has N x →
      (∀ y, has M y → has N y) ∨ (∀ y, has N y → has M y) := by
  decide +kernel

theorem finite_full : ∀ t ∈ examples, ∀ x, singleton x ∈ cladeList t := by
  decide +kernel

theorem finite_display : ∀ t ∈ examples, ∀ x y z : Taxon, x ≠ y → x ≠ z → y ≠ z →
    (Displays t (x,y,z) ↔ ∃ M ∈ cladeList t, Separates M (x,y,z)) := by
  decide +kernel

theorem finite_binary : ∀ t ∈ examples, ∀ x y z : Taxon, x ≠ y → x ≠ z → y ≠ z →
    Displays t (x,y,z) ∨ Displays t (x,z,y) ∨ Displays t (y,z,x) := by
  decide +kernel

variable {r : Nat} {t : Tree}

theorem labels_complete (x : Label r) : x ∈ labels r := by
  cases x <;> simp [labels]

theorem original_ne (x : Fin 5) : original x ≠ 5 := by
  intro h
  have m : x.val = 5 := congrArg Fin.val h
  omega

theorem forget_section (i : Fin r) (x : Taxon) : forget (sectionAt i x) = x := by
  unfold sectionAt
  split
  · rfl
  apply Fin.ext
  change 5 = x.val
  omega

theorem section_old (i : Fin r) (x : Fin 5) : sectionAt i (original x) = .inl x := by
  simp [sectionAt,original]

theorem extend_cluster (ht : t ∈ examples) (r : Nat) :
    Laminar (grown r t) := by
  have pair {M : Mask} {i : Fin r} {x} (b : bundle r M x) (p : cloneBlock i x) :
      Inside (cloneBlock i) (bundle r M) := by
    cases x with
    | inl x => exact False.elim p
    | inr x =>
      rintro (y|y) h
      · exact False.elim h
      exact b
  rintro _ _ (⟨M,m,rfl⟩|⟨i,rfl⟩) (⟨N,n,rfl⟩|⟨j,rfl⟩) x u v
  · rcases finite_laminar t ht M m N n (forget x) u v with h|h
    · exact .inl fun x => h (forget x)
    exact .inr fun x => h (forget x)
  · exact .inr (pair u v)
  · exact .inl (pair v u)
  have sub (a b : Fin r) (h : a ≤ b) : Inside (cloneBlock a) (cloneBlock b) := by
    rintro (y|y) u
    · exact False.elim u
    change y ≤ a at u
    change y ≤ b
    omega
  exact (show i ≤ j ∨ j ≤ i by omega).imp (sub i j) (sub j i)

theorem root_restrict (ht : t ∈ examples) {x y z : Label r}
    (a : forget x ≠ forget y) (b : forget x ≠ forget z) (c : forget y ≠ forget z) :
    Shows (grown r t) x y z ↔ Displays t (forget x,forget y,forget z) := by
  rw [finite_display _ ht _ _ _ a b c]
  constructor
  · rintro ⟨C,⟨M,m,rfl⟩|⟨j,rfl⟩,u,v,w⟩
    · exact ⟨M,m,u,v,Bool.eq_false_iff.mpr w⟩
    cases x <;> cases y <;> first | exact False.elim u | exact False.elim v | exact False.elim (a rfl)
  rintro ⟨M,m,u,v,w⟩
  exact ⟨_,.inl ⟨M,m,rfl⟩,u,v,Bool.eq_false_iff.mp w⟩

end
end TripletPareto
