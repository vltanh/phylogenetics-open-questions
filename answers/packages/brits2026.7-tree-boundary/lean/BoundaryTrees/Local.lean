module

public import BoundaryTrees.Scale

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [DecidableEq X]
variable {r g p : X → Character} {U V : Signal X} {S T : Finset (Finset X)} {s t : Finset X}
variable {a b : Finset X → Spectrum} {f : Spectrum} {d e h k : Character}
variable {D : Law} {Q : Signal X}

lemma Law.admits.in (p : D.admits S s f) (m : s ∈ S) : D.accepts f := by
  simpa [Law.admits,m] using p

lemma Law.admits.out (p : D.admits S s f) (m : s ∉ S) : f = identity := by
  simpa [Law.admits,m] using p

lemma Law.channels.trimmed (p : D.channels S a) (h : ∀ s ∈ S, s.Nonempty) : trimmed S a := by
  refine ⟨h,fun s m => (p s).out m,fun s => ?_⟩
  by_cases m : s ∈ S
  · exact ((p s).in m).1.1
  rw [(p s).out m];exact normalized_id

lemma correction_pos [Fintype X] (U V : Signal X) (s : Finset X) :
    positiveNormalized (correction U V s) :=
  ⟨by rw [correction,(split_pos _ _).1,(split_pos _ _).1,one_div,inv_one],
    fun h => div_pos ((split_pos V s).2 h) ((split_pos U s).2 h)⟩

lemma inverse_eq {r b : Spectrum} (p : positiveNormalized r) :
    (∀ h, identity h = r h * b h) ↔ b = inverse r := by
  constructor
  · intro z
    funext h
    apply mul_left_cancel₀ (p.2 h).ne'
    rw [← z,inverse,mul_inv_cancel₀ (p.2 h).ne']; rfl
  rintro rfl h
  rw [inverse,mul_inv_cancel₀ (p.2 h).ne'];rfl

/-- `lem:meet` Where a split is free on just one side its channel is forced. -/
theorem Proof.meeting {X : Type} [DecidableEq X] (D : Law) (S T : Finset (Finset X))
    (s : Finset X) (z : s ∈ S ∪ T) (r : Spectrum) (p : positiveNormalized r) :
    (∃ f g : Spectrum, D.admits S s f ∧ D.admits T s g ∧ ∀ h, f h = r h * g h) ↔
    D.meet S T s r := by
  by_cases i : s ∈ S
  · by_cases j : s ∈ T
    · simpa [Law.admits,Law.meet,i,j] using Proof.scale D r p
    simp only [Law.admits,Law.meet,i,j,ite_true,ite_false]
    constructor
    · rintro ⟨f,_,u,rfl,v⟩
      have eq : f = r := funext fun h => by simpa [identity] using v h
      subst f
      simpa using u
    intro h
    exact ⟨r,identity,by simpa using h,rfl,by simp [identity]⟩
  have j := (mem_union.mp z).resolve_left i
  simp only [Law.admits,Law.meet,i,j,ite_true,ite_false]
  constructor
  · rintro ⟨_,g,rfl,u,v⟩
    rw [(inverse_eq p).mp v] at u
    simpa using u
  intro h
  exact ⟨identity,inverse r,rfl,by simpa using h,(inverse_eq p).mpr rfl⟩

end
end BoundaryTrees
