module

public import JointAncestry.Sample
public import JointAncestry.Perturb

@[expose] public section
noncomputable section
open scoped Classical
namespace JointAncestry

theorem recovery {S I : Type*} [Fintype S] [Fintype I] (V : Set S) (c q ρ : ℝ)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : 0 ≤ ρ) (hp' : ρ ≤ 1)
    (p : Law (Genome S)) (hm : bounded (pair p)) (hf : founder V (pair p))
    (m : Law (S → Bool)) (hs : mutation m q)
    (r a : List (Law (Routing S))) (h : faithful V c r a)
    (x y z : I → S) (hx : ∀ i, x i ∈ V) (hy : ∀ i, y i ∈ V) (hz : ∀ i, z i ∈ V)
    (d e : I → ℕ) (hd : ∀ i, d i < r.length) (he : ∀ i, d i < e i)
    (near : ∀ i, schedule ρ r (x i) (y i) (d i)) (far : ∀ i, schedule ρ r (x i) (z i) (e i))
    (δ : ℝ) (hδ : 0 < δ) (hu : δ ≤ 2) (hg : ∀ i, δ ≤ gap q ρ c r.length (d i)) (n : ℕ) :
    risk (independent (census p m a) n)
      (fun gs => ∃ i, underestimate (contrast (x i) (y i) (z i)) n gs) ≤
        (Fintype.card I : ℝ) * Real.exp (-((n : ℝ)*δ^2/16)) := by
  apply risk_union
  intro i
  apply tail _ _ (contrast_bound (x i) (y i) (z i)) δ hδ hu
  rw [contrast_mean]
  exact (hg i).trans (pair_advantage V c q ρ hc hc' hq hq' hp hp' p hm hf m hs r a h
    _ _ _ (hx i) (hy i) (hz i) _ _ (hd i) (he i) (near i) (far i))


end JointAncestry
end
