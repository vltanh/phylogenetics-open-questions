module
public import PhaseObstructions.Plain
@[expose] public noncomputable section
namespace PhaseObstructions
open Finset
open scoped Classical
variable {R : Type} {m : ℕ} {A : Matrix R m} {U V : Finset R} {P Q : Phase R m} {r : R} {i j : Fin m} {rooted : Bool}

abbrev Ticket (R : Type) := R × Bool

def bit (A : Matrix R m) (x : Ticket R) (i : Fin m) : Bool :=
  allele A (fun _ _ => false) x.1 i x.2

def projects (A : Matrix R m) (H : Finset (Fin m)) (T : Finset (Ticket R)) : Prop :=
  ∀ x ∈ T, ∀ i ∈ H, ∀ j ∈ H, i ≠ j → ∀ P,
    observed A P x.1 i j (bit A x i, bit A x j)

def diff (A : Matrix R m) (H : Finset (Fin m)) (x y : Ticket R) :=
  H.filter fun i => bit A x i ≠ bit A y i

variable {x y z : Ticket R} {H : Finset (Fin m)} {T : Finset (Ticket R)}

theorem flips (hf : fitsPhase rooted A V P) (hr : r ∈ V) (hi : A r i = none)
    (hj : A r j = none) (ne : i ≠ j) {a b c d : Bool}
    (ha : seen rooted A V P i j (a,b)) (hc : seen rooted A V P i j (c,d))
    (h1 : a ≠ c) (h2 : b ≠ d) : (P r i ^^ a) = (P r j ^^ b) := by
  obtain ⟨⟨u,w⟩,hg⟩ := absent hf ne
  have hu : (u,w) ≠ (a,b) := fun e => hg (e.symm ▸ ha)
  have hw : (u,w) ≠ (c,d) := fun e => hg (e.symm ▸ hc)
  have hn : (P r i ^^ P r j) ≠ (u ^^ w) := fun e => hg (diagonal hr hi hj e)
  have he : (a ^^ b) ≠ (u ^^ w) := by
    by_cases h : u = a
    · subst u
      have : b ≠ w := fun e => hu (by rw [e])
      simpa
    have eq := bool_unique h (Ne.symm h1)
    subst c
    have : w ≠ d := fun e => hw (by rw [e])
    rw [bool_unique this h2]
    simpa using Ne.symm h
  have eq := bool_unique hn he
  revert eq
  cases P r i <;> cases P r j <;> cases a <;> cases b <;> decide

theorem two_faces (hf : fitsPhase rooted A V P) (hr : r ∈ V)
    (hT : projects A (heterozygous A r) T)
    (hx : x ∈ T) (hy : y ∈ T) (vx : x.1 ∈ V) (vy : y.1 ∈ V)
    (hi : i ∈ diff A (heterozygous A r) x y)
    (hj : j ∈ diff A (heterozygous A r) x y) :
    (P r i ^^ bit A x i) = (P r j ^^ bit A x j) := by
  by_cases h : i = j
  · rw [h]
  obtain ⟨ai,bi⟩ := mem_filter.mp hi
  obtain ⟨aj,bj⟩ := mem_filter.mp hj
  exact flips hf hr (mem_het.mp ai) (mem_het.mp aj) h
    (.inr ⟨_,vx,hT _ hx i ai j aj h P⟩) (.inr ⟨_,vy,hT _ hy i ai j aj h P⟩) bi bj

theorem three_faces (hf : fitsPhase rooted A V P) (hr : r ∈ V)
    (hT : projects A (heterozygous A r) T)
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (vx : x.1 ∈ V) (vy : y.1 ∈ V) (vz : z.1 ∈ V)
    (hi : i ∈ diff A (heterozygous A r) x y) (ii : bit A y i = bit A z i)
    (hj : j ∈ diff A (heterozygous A r) x y) (jj : bit A x j = bit A z j)
    {k : Fin m} (hk : k ∈ diff A (heterozygous A r) x z) (kk : bit A x k = bit A y k) :
    False := by
  have ik : i ∈ diff A (heterozygous A r) x z :=
    mem_filter.mpr ⟨(mem_filter.mp hi).1,by rw [← ii]; exact (mem_filter.mp hi).2⟩
  have jk : j ∈ diff A (heterozygous A r) y z :=
    mem_filter.mpr ⟨(mem_filter.mp hj).1,by rw [← jj]; exact Ne.symm (mem_filter.mp hj).2⟩
  have jk' : k ∈ diff A (heterozygous A r) y z :=
    mem_filter.mpr ⟨(mem_filter.mp hk).1,by rw [← kk]; exact (mem_filter.mp hk).2⟩
  have e1 := two_faces hf hr hT hx hy vx vy hi hj
  have e2 := two_faces hf hr hT hx hz vx vz ik hk
  have e3 := two_faces hf hr hT hy hz vy vz jk jk'
  rw [← kk,← e2,e1] at e3
  exact (mem_filter.mp hj).2 (Bool.xor_right_inj.mp e3.symm)

end PhaseObstructions
