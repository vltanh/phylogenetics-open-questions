module

public import BoundaryTrees.Local

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]
variable {r g p : X → Character} {U V : Signal X} {S T : Finset (Finset X)} {s t : Finset X}
variable {a b : Finset X → Spectrum} {f : Spectrum} {d e h k : Character}
variable {D : Law} {Q : Signal X}

lemma agreements (u : healthy U) (v : healthy V) (proper : ∀ s ∈ S, s.Nonempty)
    (proper' : ∀ s ∈ T, s.Nonempty) (ha : D.channels S a) (hb : D.channels T b)
    (q : extend U S a = extend V T b) : D.fit S T U V := by
  obtain ⟨i,j⟩ := (Proof.contrast _ _ u v S T a b (ha.trimmed proper) (hb.trimmed proper')).mp q
  exact ⟨i,fun s hs => (Proof.meeting D S T s hs _ (correction_pos _ _ _)).mp
    ⟨_,_,ha s,hb s,j s hs⟩⟩

/-- `thm:fit` The intersection is nonempty for fixed cores exactly under the
contrast and local tests. -/
theorem Proof.fits {X : Type} [Fintype X] [DecidableEq X] (D : Law) (S T : Finset (Finset X))
    (proper : ∀ s ∈ S, s.Nonempty) (proper' : ∀ s ∈ T, s.Nonempty)
    (U V : Signal X) (u : healthy U) (v : healthy V) :
    (D.slice S U ∩ D.slice T V).Nonempty ↔ D.fit S T U V := by
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,b,hb,e⟩
    exact agreements u v proper proper' ha hb e
  rintro ⟨i,j⟩
  have w (s : Finset X) :
      ∃ f g, D.admits S s f ∧ D.admits T s g ∧
        (s ∈ S ∪ T → ∀ h, f h = correction U V s h * g h) := by
    by_cases z : s ∈ S ∪ T
    · obtain ⟨f,g,c,d,e⟩ :=
        (Proof.meeting D S T s z _ (correction_pos _ _ _)).mpr (j s z)
      exact ⟨f,g,c,d,fun _ => e⟩
    simp only [mem_union,not_or] at z
    exact ⟨identity,identity,by simp [Law.admits,z.1],by simp [Law.admits,z.2],
      by simp [z.1,z.2]⟩
  choose a b ha hb p using w
  have h₁ : D.channels S a := ha
  have h₂ : D.channels T b := hb
  exact ⟨_,⟨a,ha,rfl⟩,b,hb,(Proof.contrast _ _ u v S T a b (h₁.trimmed proper)
    (h₂.trimmed proper')).mpr ⟨i,p⟩⟩

/-- `thm:slices` An explicit parametrization of all common signals, by independent
choices on the free splits of the first model. -/
theorem Proof.slices {X : Type} [Fintype X] [DecidableEq X] (D : Law) (S T : Finset (Finset X))
    (proper : ∀ s ∈ S, s.Nonempty) (proper' : ∀ s ∈ T, s.Nonempty)
    (U V : Signal X) (u : healthy U) (v : healthy V) :
    D.slice S U ∩ D.slice T V = D.joint S T U V := by
  ext q
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,b,hb,e⟩
    obtain ⟨i,j⟩ := (Proof.contrast _ _ u v S T a b (ha.trimmed proper)
      (hb.trimmed proper')).mp e
    refine ⟨i,a,ha,rfl,fun s hs => ?_⟩
    have eq : offset U V a s = b s := by
      funext h
      have pos := (correction_pos U V s).2 h
      rw [offset,j s hs,mul_div_cancel_left₀ _ pos.ne']
    rw [eq];exact hb s
  rintro ⟨w,a,ha,rfl,o⟩
  let b (s) := if s ∈ S ∪ T then offset U V a s else identity
  have hb : D.channels T b := by
    intro s
    by_cases n : s ∈ S ∪ T
    · rw [show b s = offset U V a s from ite_eq_left n]
      exact o _ n
    have z : s ∉ T := fun x => n (mem_union_right _ x)
    rw [show b s = identity from ite_eq_right n]
    simp [Law.admits,z]
  refine ⟨⟨a,ha,rfl⟩,b,hb,(Proof.contrast _ _ u v S T a b (ha.trimmed proper)
    (hb.trimmed proper')).mpr ⟨w,?_⟩⟩
  intro s hs h
  rw [show b s = offset U V a s from ite_eq_left hs,offset,
    mul_div_cancel₀ _ (correction_pos U V s |>.2 h).ne']

end
end BoundaryTrees
