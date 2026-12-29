module

public import MuFingerprint.Dominator

@[expose] public section

namespace MuFingerprint

open Relation

theorem mask_pass {V X : Type*} [Fintype V] (E : V → V → Prop) (rank : V → ℕ)
    (he : ∀ x y, E x y → rank x < rank y) (leaf : X → V) (m : V → X → Prop)
    (hm : MaskPass E leaf m) (v : V) (i : X) :
    m v i ↔ ReflTransGen E v (leaf i) := by
  classical
  let R := Finset.univ.sup rank
  induction v using (measure fun x => R - rank x).wf.induction with
  | h v ih =>
    have go (u : V) (a : E v u) : m u i ↔ ReflTransGen E u (leaf i) := by
      apply ih
      have lt := he v u a
      have le : rank u ≤ R := Finset.le_sup (f := rank) (Finset.mem_univ u)
      show R - rank u < R - rank v
      omega
    rw [hm]
    constructor
    · rintro (rfl|⟨u,e,h⟩)
      · exact .refl
      · exact ReflTransGen.head e ((go u e).mp h)
    · intro h
      rcases h.cases_head with h|⟨u,e,p⟩
      · exact .inl h
      · exact .inr ⟨u,e,(go u e).mpr p⟩

theorem pair_correct {V X : Type*} [Fintype V] (F : Flow V) (d : V → V)
    (hd : DomParent F d) (leaf : X → V) (r s : V → X → Prop)
    (hr : MaskPass F.arc leaf r) (hs : MaskPass (DomLink F d) leaf s) (v : V) :
    keyPair r s v = ((fun i => tripartition F leaf v i ≠ 2),
      (fun i => tripartition F leaf v i = 0)) := by
  have hD (x y) (e : DomLink F d x y) : F.rank x < F.rank y := by
    rw [← e.2]
    exact (hd.2 y e.1).1
  apply Prod.ext
  · funext i
    change r v i = (tripartition F leaf v i ≠ 2)
    rw [mask_pass _ F.rank (fun _ _ => F.increase) _ _ hr, tripartition]
    have h := through_reaches F v (leaf i)
    split_ifs <;> simp_all
  · funext i
    change s v i = (tripartition F leaf v i = 0)
    rw [mask_pass _ F.rank hD _ _ hs, ← dominator_tree F d hd, tripartition]
    split_ifs <;> simp_all

private lemma decode {X : Type*} (a b : X → Fin 3) :
    ((fun i => a i ≠ 2), (fun i => a i = 0)) =
    ((fun i => b i ≠ 2), (fun i => b i = 0)) ↔ a = b := by
  constructor
  · intro h
    funext i
    obtain ⟨x,y⟩ := Prod.mk.inj h
    have h₁ := congrFun x i
    have h₂ := congrFun y i
    rw [eq_iff_iff] at h₁ h₂
    omega
  · rintro rfl
    rfl

private lemma charge_equal {V W A B : Type*} [Fintype V] (c : V → ℕ)
    (ok : W → Prop) (f : V → A) (g : W → A) (h : V → B) (k : W → B)
    (e : ∀ v w, f v = g w ↔ h v = k w) :
    massMissed c ok f g = massMissed c ok h k := by
  classical
  unfold massMissed
  refine Finset.sum_congr rfl fun v _ => ?_
  have H : (∃ w, ok w ∧ f v = g w) ↔ (∃ w, ok w ∧ h v = k w) :=
    exists_congr fun w => and_congr_right fun _ => e v w
  exact if_congr H rfl rfl

theorem trip_distance {V W X : Type*} [Fintype V] [Fintype W]
    (F : Flow V) (G : Flow W) (d : V → V) (d' : W → W)
    (hd : DomParent F d) (hd' : DomParent G d') (l : X → V) (l' : X → W)
    (r s : V → X → Prop) (r' s' : W → X → Prop)
    (hr : MaskPass F.arc l r) (hs : MaskPass (DomLink F d) l s)
    (hr' : MaskPass G.arc l' r') (hs' : MaskPass (DomLink G d') l' s')
    (c : V → ℕ) (c' : W → ℕ) (ok : V → Prop) (ok' : W → Prop) :
    tripRate c c' ok ok' (keyPair r s) (keyPair r' s') =
    tripRate c c' ok ok' (tripartition F l) (tripartition G l') := by
  have e (v w) : keyPair r s v = keyPair r' s' w ↔
      tripartition F l v = tripartition G l' w := by
    rw [pair_correct F d hd l r s hr hs, pair_correct G d' hd' l' r' s' hr' hs']
    exact decode _ _
  have e' (w v) : keyPair r' s' w = keyPair r s v ↔
      tripartition G l' w = tripartition F l v := (eq_comm.trans (e v w)).trans eq_comm
  rw [tripRate, tripRate, charge_equal c ok' _ _ _ _ e, charge_equal c' ok _ _ _ _ e']

end MuFingerprint
