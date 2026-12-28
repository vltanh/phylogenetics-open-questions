module
public import RMNetwork.Profile
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

def Short (A : Arbor X V) : Prop :=
  (∃ x y u, A.Cherry x y u) ∨ (∃ x y, A.Varies x y)

private lemma fixed_two (h : A.Sound) {P Q : V → V} (p : A.Pick P) (q : A.Pick Q)
    (m : A.Pair x y) (e : A.length P x y = 2) : A.length Q x y = 2 := by
  have ex := p.tip h m
  have ey := p.tip h m.symm
  rw [equation h p m] at e
  have same := (zero_iff h p (h.closed ex).1 (h.closed ey).1).mp (by omega)
  rw [equation h q m, q.stem h (h.tipStem m.1 ex), q.stem h (h.tipStem m.2.1 ey),
    same, self]

private lemma scale_le {c d : ℝ} (h : A.Sound) (g : B.Sound)
    (cp : 0 < c) (dp : 0 < d) (s : A.Same B c d) (short : A.Short) : d ≤ c := by
  rcases short with ⟨x,y,u,m,f⟩ | ⟨x,y,m,⟨P,p,e⟩,⟨R,r,ne⟩⟩
  · obtain ⟨P,p⟩ := h.pick
    obtain ⟨Q,q,eq⟩ := s.forward P p
    have e : A.length P x y = 2 := by
      rw [equation h p m, p.stem h (h.tipStem m.1 f.left),
        p.stem h (h.tipStem m.2.1 f.right), self]
    have le : (2:ℝ) ≤ B.length Q x y := by
      rw [equation g q (s.pair m)]
      norm_cast
      omega
    have matched := eq x y m
    rw [e, Nat.cast_ofNat] at matched
    linarith only [matched, mul_le_mul_of_nonneg_left le dp.le]
  · obtain ⟨Q,q,eq⟩ := s.forward P p
    obtain ⟨S,t,eq'⟩ := s.forward R r
    have matched := eq x y m
    have le : 3 ≤ B.length Q x y := by
      by_contra! lt
      have lower := equation g q (s.pair m)
      have two : B.length Q x y = 2 := by omega
      have two' := fixed_two g q t (s.pair m) two
      have matched' := eq' x y m
      rw [two] at matched
      rw [two'] at matched'
      have same := mul_left_cancel₀ cp.ne' (matched'.trans matched.symm)
      apply ne
      rw [← e]
      exact_mod_cast same
    have le' : (3:ℝ) ≤ B.length Q x y := by exact_mod_cast le
    rw [e, Nat.cast_ofNat] at matched
    linarith only [matched, mul_le_mul_of_nonneg_left le' dp.le]

private lemma unscale {c : ℝ} (cp : 0 < c) (s : A.Covers B c c) : A.Covers B 1 1 := by
  intro P p
  obtain ⟨Q,q,eq⟩ := s P p
  refine ⟨Q,q,fun x y m => ?_⟩
  rw [mul_left_cancel₀ cp.ne' (eq x y m)]

theorem recover_scale {c d : ℝ} (h : A.Sound) (g : B.Sound)
    (cp : 0 < c) (dp : 0 < d) (s : A.Same B c d)
    (short : A.Short) (short' : B.Short) :
    c = d ∧ A.Same B 1 1 := by
  have eq := le_antisymm (scale_le g h dp cp s.symm short') (scale_le h g cp dp s short)
  subst d
  exact ⟨rfl, s.labels, unscale cp s.forward, unscale cp s.back⟩

end Arbor
end RMNetwork
