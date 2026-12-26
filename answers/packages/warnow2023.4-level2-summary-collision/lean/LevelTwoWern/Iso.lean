module
public import LevelTwoWern.Signature
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern

private def armHub (i : Fin 6) : Fin 8 := ⟨i.val % 2,by omega⟩

private lemma template_map (π : Equiv.Perm (Fin 6))
    (pairs : ∀ i j, mates i j ↔ mates (π i) (π j))
    (parity : ∀ i j, i.val % 2 = j.val % 2 ↔ (π i).val % 2 = (π j).val % 2) :
    ∃ φ : Fin 8 → Fin 8, Function.Bijective φ ∧
      (∀ i, φ (port i) = port (π i)) ∧ ∀ x y, y ∈ template x ↔ φ y ∈ template (φ x) := by
  let φ (x : Fin 8) := if h : x.val < 2 then armHub (π ⟨x.val,by omega⟩)
    else port (π ⟨x.val - 2,by omega⟩)
  have atPort (i : Fin 6) : φ (port i) = port (π i) := by
    have large : ¬ (port i).val < 2 := by simp [port]
    unfold φ
    rw [dite_eq_right large]
    simp [port]
  have atHub (i : Fin 6) : φ (armHub i) = armHub (π i) := by
    have small : (armHub i).val < 2 := Nat.mod_lt _ (by decide)
    unfold φ
    rw [dite_eq_left small]
    apply Fin.ext
    apply (parity _ _).mp
    simp [armHub]
  have cover : ∀ x : Fin 8, (∃ i, x = armHub i) ∨ (∃ i, x = port i) := by decide +kernel
  have onto : Function.Surjective φ := by
    intro x
    rcases cover x with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨armHub (π.symm i),by rw [atHub,π.apply_symm_apply]⟩
    · exact ⟨port (π.symm i),by rw [atPort,π.apply_symm_apply]⟩
  have jj : ∀ i j, armHub j ∉ template (armHub i) := by decide +kernel
  have jp : ∀ i j, port j ∈ template (armHub i) ↔ i.val % 2 = j.val % 2 := by decide +kernel
  have pj : ∀ i j, armHub j ∈ template (port i) ↔ i.val % 2 = j.val % 2 := by decide +kernel
  have pp : ∀ i j, port j ∈ template (port i) ↔ mates i j ∧ i ≠ j := by
    unfold mates
    decide +kernel
  refine ⟨φ,⟨Finite.injective_iff_surjective.mpr onto,onto⟩,atPort,?_⟩
  intro x y
  rcases cover x with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases cover y with ⟨j,rfl⟩|⟨j,rfl⟩
  · simp [atHub,jj]
  · rw [atPort,atHub,jp,jp,parity]
  · rw [atHub,atPort,pj,pj,parity]
  · rw [atPort,atPort,pp,pp,pairs,Ne,Ne,π.injective.eq_iff]

private lemma exchange_ends (N : Network) (x y : ℕ) : UAdj N x y ↔ UAdj N y x := by
  have sym {a b : ℕ} (e : UAdj N a b) : UAdj N b a :=
    ⟨e.2.1,e.1,e.2.2.1.symm,e.2.2.2.imp Or.symm fun h => ⟨Or.symm h.2,Or.symm h.1⟩⟩
  exact ⟨sym,sym⟩

private lemma separate_positions {N : Network} (F : Frame N) (i : Fin 8) (j : Fin 6) :
    F.pos i ≠ F.tip j := fun e => F.internal i ((F.tips _).mpr ⟨j,e.symm⟩)

lemma frames_iso {N M : Network} (F : Frame N) (G : Frame M) (π : Equiv.Perm (Fin 6))
    (tips : ∀ i, G.tip (π i) = F.tip i)
    (pairs : ∀ i j, mates i j ↔ mates (π i) (π j))
    (parity : ∀ i j, i.val % 2 = j.val % 2 ↔ (π i).val % 2 = (π j).val % 2) :
    UnrootedIso N M := by
  obtain ⟨φ,bijection,atPort,same⟩ := template_map π pairs parity
  let f := Function.extend F.pos (fun i => G.pos (φ i)) id
  have pos (i : Fin 8) : f (F.pos i) = G.pos (φ i) := F.pos_inj.extend_apply _ _ i
  have tip (i : Fin 6) : f (F.tip i) = G.tip (π i) := by
    rw [tips]
    exact Function.extend_apply' _ _ _ (fun ⟨j,e⟩ => separate_positions F j i e)
  have left (x : ℕ) (hx : x ∈ N.vertices.erase N.root) :
      f x ∈ M.vertices.erase M.root := by
    rw [G.body]
    rcases (F.body x).mp hx with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact .inl ⟨φ i,(pos i).symm⟩
    · exact .inr ⟨π i,(tip i).symm⟩
  refine ⟨?_,f,⟨fun x hx => left x hx,?_,?_⟩,?_,?_⟩
  · ext x
    rw [F.tips,G.tips]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨π i,tips i⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,rfl⟩ := π.surjective j
      exact ⟨i,(tips i).symm⟩
  · intro x hx y hy eq
    rcases (F.body x).mp hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases (F.body y).mp hy with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [pos,pos] at eq
      exact congrArg F.pos (bijection.1 (G.pos_inj eq))
    · rw [pos,tip] at eq
      exact (separate_positions G _ _ eq).elim
    · rw [tip,pos] at eq
      exact (separate_positions G _ _ eq.symm).elim
    · rw [tip,tip] at eq
      exact congrArg F.tip (π.injective (G.tip_inj eq))
  · intro y hy
    rcases (G.body y).mp hy with ⟨j,rfl⟩|⟨j,rfl⟩
    · obtain ⟨i,rfl⟩ := bijection.2 j
      exact ⟨F.pos i,(F.body _).mpr (.inl ⟨i,rfl⟩),pos i⟩
    · obtain ⟨i,rfl⟩ := π.surjective j
      exact ⟨F.tip i,(F.body _).mpr (.inr ⟨i,rfl⟩),tip i⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (F.tips x).mp hx
    exact (tip i).trans (tips i)
  · intro x hx y hy
    rcases (F.body x).mp hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases (F.body y).mp hy with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [pos,pos,F.inner,G.inner,same]
    · rw [pos,tip,exchange_ends N,exchange_ends M,F.pendant,G.pendant,
        F.pos_inj.eq_iff,G.pos_inj.eq_iff,← atPort,bijection.1.eq_iff]
    · rw [tip,pos,F.pendant,G.pendant,F.pos_inj.eq_iff,G.pos_inj.eq_iff,← atPort,
        bijection.1.eq_iff]
    · rw [tip,tip,F.pendant,G.pendant]
      exact iff_of_false (separate_positions F _ _).symm (separate_positions G _ _).symm

end LevelTwoWern
