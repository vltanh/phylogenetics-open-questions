module

public import ReflectiveLevel.Stations

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel.Hard

open Finset Relation

open Sum

variable {V D X Y Z W : Type} {n b k : ℕ} {G : D → Bool → V}
    {U : Profile (Block V)} {d : V} {T : Profile (Label V D n)}

variable [Fintype V] [Fintype D]

lemma copies_lower (ne : ∀ e, G e false ≠ G e true)
    (wf : WellFormed (Input G d U n))
    (long : sides b < n) (fit : ConsistentCap (Input G d U n) b) :
    ∃ A : Finset (Copy V), A.card + 2 * Fintype.card (Mob V D) ≤ 2 * b ∧
      ∀ e : Copy D, endpoint G e false ∈ A ∨ endpoint G e true ∈ A := by
  classical
  obtain ⟨s,N,binary,c,h⟩ := (budget_iff (trivial_input wf)).mp fit
  have big : 3 ≤ Fintype.card (Label V D n) := by
    have : Nonempty V := ⟨d⟩
    have lo := Fintype.card_pos (α:=V)
    simp [Label,Mob,Copy,Block]
    omega
  obtain ⟨p,g⟩ := stems binary (by omega) ((trivial_input wf).free wf big) h
  rw [display_eq binary] at h
  have size := lt_of_le_of_lt (side_count binary c g) long
  choose a t ht lin using fun z => pair_at g h z size
  obtain ⟨A,le,hit⟩ := (tokens_at g h ht lin).count g.toFrame
  rw [mass_eq binary] at le
  refine ⟨A,by omega,?_⟩
  intro e
  have path (z) :
      Path N.Arc (p (inl (some (endpoint G e z),t (some (endpoint G e z))))) (N.label (inr (inr e))) :=
    below g (lin _) (h _ (inr (inr e)) _ (signal (.inr ⟨z,rfl⟩) (ht _)))
      (h _ _ _ (exit (ht _).ne _))
  exact hit _ _ _ (fun eq => ne e.2.2 (congrArg (fun a : Copy V => a.2.2) eq))
    (path false) (path true)

omit [Fintype D] in
lemma spread (A : Finset (Copy V)) (cost : A.card ≤ 8 * k + 6)
    (hit : ∀ e : Copy D, endpoint G e false ∈ A ∨ endpoint G e true ∈ A) :
    coverAt G k := by
  classical
  let C := fun i : Bool × Fin 4 => region (fun v : V => (i.1,i.2,v) ∈ A)
  have mem {i v} : v ∈ C i ↔ (i.1,i.2,v) ∈ A := mem_region
  have cov (i) : Cover G (C i) := by
    intro e
    rcases hit (i.1,i.2,e) with h|h
    · exact ⟨false,mem.mpr h⟩
    exact ⟨true,mem.mpr h⟩
  let f : (Σ i, ↥(C i)) → ↥A := fun a => ⟨(a.1.1,a.1.2,a.2.val),mem.mp a.2.property⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨a,b⟩,⟨i,x⟩⟩ ⟨⟨c,d⟩,⟨j,y⟩⟩ eq
    have e := congrArg Subtype.val eq
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    rfl
  have ub := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_sigma,Fintype.card_coe] at ub
  by_contra no
  have lower : ∑ _i : Bool × Fin 4, (k+1) ≤ A.card :=
    (sum_le_sum (fun i _ => Nat.lt_of_not_ge (fun le => no ⟨C i,le,cov i⟩))).trans ub
  simp at lower
  omega

lemma necessity (ne : ∀ e, G e false ≠ G e true) (wf : WellFormed (Instance G d U k))
    (fit : ConsistentCap (Instance G d U k) (threshold V D k)) : coverAt G k := by
  obtain ⟨A,le,h⟩ := copies_lower ne wf (Nat.lt_succ_self _) fit
  unfold threshold at le
  exact spread A (by omega) h

end ReflectiveLevel.Hard
