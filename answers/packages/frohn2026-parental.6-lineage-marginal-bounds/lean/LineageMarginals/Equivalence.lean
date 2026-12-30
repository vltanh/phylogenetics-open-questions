module

public import LineageMarginals.Decode
public import LineageMarginals.Exact

@[expose] public noncomputable section

open Finset

namespace LineageMarginals

variable {N : Network} {S : Finset ℕ} {R : Regions} {P : Finset Pin} {label : ℕ → ℕ}
  {mu : Marginals} {i j v : ℕ} {x : Configuration}


lemma avg_point {B : Finset ℕ} (hx : x ∈ support S B) (f : Configuration → ℚ) :
    avg R S (atom R x) i f = f (x.project (R.set i)) := by
  simp [avg,atom,ite_mul,project_support hx]

lemma ind_bit (s : ℕ) (A : Finset ℕ) : Bit (ind s A) := by
  unfold Bit ind
  split <;> simp

lemma lift_pinned (hN : N.Binary) (hp : validPins N S P) (hx : legal N S label P x) :
    ∃ p : PPS, p.feasible N S label true ∧
      (∀ q ∈ P, p.a q.1 q.2.1 = if q.2.2 then 1 else 0) ∧
      p.objective N S = (globalCost N x : ℚ) := by
  let mu := atom (factorRegions N) x
  let p := projectPPS N S mu
  obtain ⟨hf,hh,he⟩ := binary_projection N hN S label P hp mu (atom_feasible (factor_covers N) hx)
  refine ⟨p,⟨?_,hf.2.1,hf.2.2.1,?_,?_⟩,hh,he.trans (atom_value (factor_covers N) hx.1)⟩
  · intro v hv s hs
    refine ⟨(hf.1 _ hv _ hs).1,fun _ => ?_⟩
    simp only [p,projectPPS,mu,avg_point hx.1]
    exact ind_bit _ _
  · intro v hv s hs
    have hu := hf.2.2.2.1 _ hv _ hs
    refine ⟨hu.1,fun _ => ?_,hu.2.2⟩
    simp only [p,projectPPS,mu,avg_point hx.1]
    exact ind_bit _ _
  intro e he hv
  have hu := hf.2.2.2.2 _ he hv
  refine ⟨hu.1,fun _ => ?_,hu.2.2⟩
  have hb := hu.1.2
  simp only [p,projectPPS,mu,avg_point hx.1] at hb ⊢
  unfold Bit
  norm_cast at hb ⊢
  omega

/-- On a nontrivial tree-child network, the pinned integer and lineage optima agree. -/
theorem integer_equivalence (N : Network) (ht : N.TreeChild) (hr : N.root ∈ N.internal)
    (S : Finset ℕ) (label : ℕ → ℕ) (hc : ∀ v ∈ N.leaves, label v ∈ S)
    (P : Finset Pin) (hp : validPins N S P) (q : ℚ) :
    (∃ p : PPS, p.feasible N S label true ∧
       (∀ r ∈ P, p.a r.1 r.2.1 = if r.2.2 then 1 else 0) ∧ p.objective N S ≤ q) ↔
      ∃ x, legal N S label P x ∧ (globalCost N x : ℚ) ≤ q := by
  constructor
  · rintro ⟨p,hf,h,hq⟩
    exact ⟨_,decode_legal ht hr hc hp hf h,(decoded_cost ht hr hc hf).trans hq⟩
  rintro ⟨x,hx,hq⟩
  obtain ⟨p,hf,h,he⟩ := lift_pinned ht.1 hp hx
  exact ⟨p,hf,h,he.le.trans hq⟩

theorem native_strong_branch (J : Junction) (N : Network) (hj : J.valid N)
    (ht : N.TreeChild) (hr : N.root ∈ N.internal)
    (S : Finset ℕ) (label : ℕ → ℕ) (hc : ∀ v ∈ N.leaves, label v ∈ S)
    (P : Finset Pin) (hp : validPins N S P)
    (B : ℚ) (hb : (N.nodes.card * S.card : ℚ) < B)
    (m loss : Table) (hu : UpPass J S (priced N J.region label P B) m)
    (hd : DownPass J S (priced N J.region label P B) m loss)
    (p : Pin) (hv : p.1 ∈ N.internal) (hs : p.2.1 ∈ S) (q : ℚ) :
    (∃ z : PPS, z.feasible N S label true ∧
       (∀ r ∈ insert p P, z.a r.1 r.2.1 = if r.2.2 then 1 else 0) ∧ z.objective N S ≤ q) ↔
      ∃ x ∈ support S (J.region.set (J.region.home p.1)), pinOK x p ∧
        m J.root ∅ + loss (J.region.home p.1) x < B ∧ m J.root ∅ + loss (J.region.home p.1) x ≤ q := by
  obtain ⟨hi,hsc⟩ := hj.1.2.1 _ (mem_sdiff.mp hv).1
  rw [integer_equivalence N ht hr S label hc _ (valid_insert hp hv hs),
    ← exact_regions _ _ _ _ (valid_insert hp hv hs) _ hj,
    strong_branch J N hj S label P hp B hb m loss hu hd p hv hs _ hi (hsc (mem_insert_self _ _))]

end LineageMarginals
