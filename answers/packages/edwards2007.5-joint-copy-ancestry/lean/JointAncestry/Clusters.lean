module

public import JointAncestry.CladeDefs
public import JointAncestry.Recovery

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

theorem decode_exact {X : Type*} (H : X → X → Set X) (h : Resolved H)
    (s : X → X → ℝ) (hs : ∀ x y, s x y = s y x)
    (w : ∀ x y z, x ≠ y → z ∉ H x y → s x z < s x y) : decode s = H := by
  funext x y
  by_cases e : x = y
  · subst y
    simp [decode,h.self]
  ext z
  simp only [decode,e,ite_false,Set.mem_ofPred_eq]
  constructor
  · rintro (rfl|rfl|hz)
    · exact h.left _ _
    · rw [h.symm]; exact h.left _ _
    by_contra hc
    apply hz
    exact ⟨w x y z e hc,by rw [hs x y]; apply w y x z (Ne.symm e); rwa [h.symm]⟩
  · intro hz
    by_cases hx : z = x
    · exact Or.inl hx
    by_cases hy : z = y
    · exact Or.inr (Or.inl hy)
    right; right
    rintro ⟨ha,hb⟩
    rcases h.split x y z e hx hy hz with h₁|h₂
    · exact (not_lt.mpr ha.le) (w x z y (Ne.symm hx) h₁)
    · rw [hs x y] at hb
      exact (not_lt.mpr hb.le) (w y z x (Ne.symm hy) h₂)

theorem cluster_risk {S X : Type*} [Fintype S] [Fintype X]
    (H : X → X → Set X) (hh : Resolved H) (f : X → S) (V : Set S) (hf : ∀ x, f x ∈ V)
    (c q ρ : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hp : 0 ≤ ρ) (hp' : ρ ≤ 1)
    (p : Law (Genome S)) (hm : bounded (pair p)) (hi : founder V (pair p))
    (m : Law (S → Bool)) (hs : mutation m q)
    (r a : List (Law (Routing S))) (h : faithful V c r a)
    (d : X → X → ℕ) (hd : ∀ x y, x ≠ y → d x y < r.length)
    (ht : ∀ x y, x ≠ y → schedule ρ r (f x) (f y) (d x y))
    (hw : ∀ x y z, x ≠ y → z ∉ H x y → d x y < d x z)
    (δ : ℝ) (hδ : 0 < δ) (hu : δ ≤ 2)
    (hg : ∀ x y, x ≠ y → δ ≤ gap q ρ c r.length (d x y)) (n : ℕ) :
    risk (independent (census p m a) n) (fun gs => decode (score f n gs) ≠ H) ≤
      (Fintype.card (contests H) : ℝ) * Real.exp (-((n : ℝ)*δ^2/16)) := by
  let x := fun t : contests H => t.val.1
  let y := fun t : contests H => t.val.2.1
  let z := fun t : contests H => t.val.2.2
  have ey : ∀ t, x t ≠ y t := fun t => t.property.1
  have ez : ∀ t, x t ≠ z t := fun t e =>
    t.property.2 (show z t ∈ H (x t) (y t) by rw [← e]; exact hh.left _ _)
  refine le_trans ?_ (recovery V c q ρ hc hc' hq hq' hp hp' p hm hi m hs r a h
    (f ∘ x) (f ∘ y) (f ∘ z) (fun _ => hf _) (fun _ => hf _) (fun _ => hf _)
    (fun t => d (x t) (y t)) (fun t => d (x t) (z t))
    (fun t => hd _ _ (ey t)) (fun t => hw _ _ _ (ey t) t.property.2)
    (fun t => ht _ _ (ey t)) (fun t => ht _ _ (ez t)) δ hδ hu (fun t => hg _ _ (ey t)) n)
  apply avg_mono
  intro gs _
  split
  · rename_i hbad
    split
    · exact le_rfl
    · rename_i hgood
      exfalso
      apply hbad
      apply decode_exact H hh _ (by intro i j; simp [score,mul_comm])
      intro u v w hn hz
      have := not_le.mp (show ¬ underestimate
        (contrast (f u) (f v) (f w)) n gs from
        fun ha => hgood ⟨⟨(u,v,w),hn,hz⟩,ha⟩)
      simpa only [contrast,score,Finset.sum_sub_distrib,sub_pos] using this
  · split <;> norm_num


end JointAncestry
end
