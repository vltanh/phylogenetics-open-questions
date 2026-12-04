import Mathlib

/-! Finite, explicit tree and history model. No claim is assumed in a structure. -/
namespace EdgeLawsChallenge
open scoped BigOperators
noncomputable section

universe u

def minimum {I : Type*} [Fintype I] [Nonempty I] (f : I → ℕ) : ℕ :=
  (Finset.univ.image f).min' (Finset.univ_nonempty.image f)

abbrev Signature (K : Type*) := ℕ × (K → ℕ)

def normalize {K : Type*} [Fintype K] [Nonempty K]
    (B : ℕ) (v : K → ℕ) : Signature K :=
  (minimum v, fun a => min (B + 1) (v a - minimum v))

def shift {K : Type*} (k : ℕ) (s : Signature K) : Signature K :=
  (k + s.1, s.2)

def message {K : Type*} [Fintype K] [Nonempty K]
    (s : Signature K) (c : K → K → ℕ) (a : K) : ℕ :=
  minimum (fun b => s.2 b + c a b)

def mergeUnary {K : Type*} [Fintype K] [Nonempty K]
    (B : ℕ) (c : K → K → ℕ) (s : Signature K) : Signature K :=
  shift s.1 (normalize B (message s c))

def mergeBinary {K : Type*} [Fintype K] [Nonempty K]
    (B : ℕ) (c d : K → K → ℕ) (s t : Signature K) : Signature K :=
  shift (s.1 + t.1) (normalize B (fun a => message s c a + message t d a))

inductive Tree (K : Type*) where
  | tip (factor : K → ℝ)
  | unary (factor : K → ℝ) (transition : K → K → ℝ)
      (cost : K → K → ℕ) (child : Tree K)
  | fork (factor : K → ℝ) (transitionL : K → K → ℝ)
      (costL : K → K → ℕ) (left : Tree K)
      (transitionR : K → K → ℝ) (costR : K → K → ℕ) (right : Tree K)

abbrev Data {K : Type*} : Tree K → Type _
  | .tip _ => K
  | .unary _ _ _ t => Data t
  | .fork _ _ _ l _ _ r => Data l × Data r

abbrev Tail {K : Type u} : Tree K → Type u
  | .tip _ => PUnit
  | .unary _ _ _ t => K × Tail t
  | .fork _ _ _ l _ _ r => (K × Tail l) × (K × Tail r)

abbrev Assignment {K : Type*} (t : Tree K) := K × Tail t

instance tailFintype {K : Type u} [Fintype K] : (t : Tree K) → Fintype (Tail t)
  | .tip _ => inferInstanceAs (Fintype (PUnit : Type u))
  | .unary _ _ _ t => by
      letI := tailFintype t
      exact inferInstanceAs (Fintype (K × Tail t))
  | .fork _ _ _ l _ _ r => by
      letI := tailFintype l
      letI := tailFintype r
      exact inferInstanceAs (Fintype ((K × Tail l) × (K × Tail r)))

instance tailNonempty {K : Type u} [Nonempty K] : (t : Tree K) → Nonempty (Tail t)
  | .tip _ => inferInstanceAs (Nonempty (PUnit : Type u))
  | .unary _ _ _ t => by
      letI := tailNonempty t
      exact inferInstanceAs (Nonempty (K × Tail t))
  | .fork _ _ _ l _ _ r => by
      letI := tailNonempty l
      letI := tailNonempty r
      exact inferInstanceAs (Nonempty ((K × Tail l) × (K × Tail r)))

def observations {K : Type*} : (t : Tree K) → Assignment t → Data t
  | .tip _, h => h.1
  | .unary _ _ _ t, h => observations t h.2
  | .fork _ _ _ l _ _ r, h =>
      (observations l h.2.1, observations r h.2.2)

def rawCost {K : Type*} [DecidableEq K] (B : ℕ) :
    (t : Tree K) → Data t → Assignment t → ℕ
  | .tip _, d, h => if h.1 = (show K from d) then 0 else B + 1
  | .unary _ _ c t, d, h => rawCost B t d h.2 + c h.1 h.2.1
  | .fork _ _ c l _ d r, obs, h =>
      (rawCost B l obs.1 h.2.1 + c h.1 h.2.1.1) +
      (rawCost B r obs.2 h.2.2 + d h.1 h.2.2.1)

def repair {K : Type*} : (t : Tree K) → Data t → Assignment t → Assignment t
  | .tip _, d, _ => (d, PUnit.unit)
  | .unary _ _ _ t, d, h => (h.1, repair t d h.2)
  | .fork _ _ _ l _ _ r, d, h =>
      (h.1, (repair l d.1 h.2.1, repair r d.2 h.2.2))

def errors {K : Type*} [DecidableEq K] : (t : Tree K) → Data t → Assignment t → ℕ
  | .tip _, d, h => if h.1 = (show K from d) then 0 else 1
  | .unary _ _ _ t, d, h => errors t d h.2
  | .fork _ _ _ l _ _ r, d, h => errors l d.1 h.2.1 + errors r d.2 h.2.2

def rootChanged {K : Type*} [DecidableEq K] (t : Tree K)
    (d : Data t) (h : Assignment t) : ℕ := if (repair t d h).1 = h.1 then 0 else 1

def globalCost {K : Type*} [DecidableEq K] (B : ℕ) (l r : Tree K)
    (d : Data l) (e : Data r) (c : K → K → ℕ)
    (h : Assignment l × Assignment r) : ℕ :=
  rawCost B l d h.1 + rawCost B r e h.2 + c h.1.1 h.2.1

def hardMinimum {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) (l r : Tree K) (d : Data l) (e : Data r) (c : K → K → ℕ) : ℕ :=
  minimum (fun h : Assignment l × Assignment r =>
    globalCost B l r d e c (repair l d h.1, repair r e h.2))

def hardOptimalPairs {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) (l r : Tree K) (d : Data l) (e : Data r) (c : K → K → ℕ) : Finset (K × K) := by
  classical
  exact Finset.univ.filter (fun p => ∃ h : Assignment l × Assignment r,
    (h.1.1, h.2.1) = p ∧ observations l h.1 = d ∧ observations r h.2 = e ∧
      globalCost B l r d e c h = hardMinimum B l r d e c)

def costVector {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) (t : Tree K) (d : Data t) (a : K) : ℕ :=
  minimum (fun tail : Tail t => rawCost B t d (a, tail))

def Bounded {K : Type*} (B : ℕ) : Tree K → Prop
  | .tip _ => True
  | .unary _ _ c t => (∀ a b, c a b ≤ B) ∧ Bounded B t
  | .fork _ _ c l _ d r =>
      (∀ a b, c a b ≤ B) ∧ Bounded B l ∧
      (∀ a b, d a b ≤ B) ∧ Bounded B r

def compute {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) : (t : Tree K) → Data t → Signature K
  | .tip _, d => normalize B (fun a => if a = (show K from d) then 0 else B + 1)
  | .unary _ _ c t, d => mergeUnary B c (compute B t d)
  | .fork _ _ c l _ d r, obs =>
      mergeBinary B c d (compute B l obs.1) (compute B r obs.2)

abbrev Dist (I : Type*) := I →₀ ℝ

def combine {I J S : Type*} (f : I → J → S) (p : Dist I) (q : Dist J) : Dist S :=
  p.sum fun i x => q.sum fun j y => Finsupp.single (f i j) (x * y)

def histories {K : Type*} [Fintype K] :
    (t : Tree K) → K → Dist (Assignment t)
  | .tip f, a => Finsupp.single (a, PUnit.unit) (f a)
  | .unary f P _ t, a =>
      ∑ b, (f a * P a b) •
        (histories t b).mapDomain (fun h => (a, h))
  | .fork f P _ l Q _ r, a =>
      ∑ b, ∑ c, (f a * P a b * Q a c) •
        combine (fun h k => (a, (h, k))) (histories l b) (histories r c)

def table {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) : (t : Tree K) → K → Dist (Signature K)
  | .tip f, a => Finsupp.single (compute B (.tip f) a) (f a)
  | .unary f P c t, a =>
      ∑ b, (f a * P a b) •
        (table B t b).mapDomain (mergeUnary B c)
  | .fork f P c l Q d r, a =>
      ∑ b, ∑ z, (f a * P a b * Q a z) •
        combine (mergeBinary B c d) (table B l b) (table B r z)

def pairCost {K : Type*} (c : K → K → ℕ) (l r : K → ℕ) (p : K × K) : ℕ :=
  l p.1 + r p.2 + c p.1 p.2

def pairSet {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (c : K → K → ℕ) (l r : K → ℕ) : Finset (K × K) :=
  Finset.univ.filter (fun p => pairCost c l r p = minimum (pairCost c l r))

def edgeSummary {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (c : K → K → ℕ) (l r : Signature K) : ℕ × Finset (K × K) :=
  (l.1 + r.1 + minimum (pairCost c l.2 r.2), pairSet c l.2 r.2)

def edgeLaw {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) (l r : Tree K) (P : K → K → ℝ) (c : K → K → ℕ) :
    Dist (K × K × (ℕ × Finset (K × K))) :=
  ∑ a, ∑ b, P a b • combine (fun s t => (a, b, edgeSummary c s t))
    (table B l a) (table B r b)

def exhaustiveEdgeLaw {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) (l r : Tree K) (P : K → K → ℝ) (c : K → K → ℕ) :
    Dist (K × K × (ℕ × Finset (K × K))) :=
  ∑ a, ∑ b, P a b • combine (fun h k => (a, b,
    (minimum (pairCost c (costVector B l (observations l h))
       (costVector B r (observations r k))),
     pairSet c (costVector B l (observations l h))
       (costVector B r (observations r k)))))
    (histories l a) (histories r b)

def hardExhaustiveEdgeLaw {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
    (B : ℕ) (l r : Tree K) (P : K → K → ℝ) (c : K → K → ℕ) :
    Dist (K × K × (ℕ × Finset (K × K))) :=
  ∑ a, ∑ b, P a b • combine (fun h k => (a, b,
    (hardMinimum B l r (observations l h) (observations r k) c,
     hardOptimalPairs B l r (observations l h) (observations r k) c)))
    (histories l a) (histories r b)

end
end EdgeLawsChallenge


namespace EdgeLawsChallenge
open scoped BigOperators
noncomputable section

section Minimum
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem minimum_le (f : I → ℕ) (i : I) : minimum f ≤ f i := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

theorem minimum_attained (f : I → ℕ) : ∃ i, f i = minimum f := by
  classical
  have h := Finset.min'_mem (Finset.univ.image f) (Finset.univ_nonempty.image f)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact ⟨i, hi⟩

theorem minimum_eq (f : I → ℕ) (m : ℕ)
    (lower : ∀ i, m ≤ f i) (attain : ∃ i, f i = m) : minimum f = m := by
  obtain ⟨i, hi⟩ := minimum_attained f
  obtain ⟨j, hj⟩ := attain
  exact Nat.le_antisymm (hj ▸ minimum_le f j) (hi ▸ lower i)

theorem minimum_const (c : ℕ) : minimum (fun _ : I => c) = c :=
  minimum_eq _ c (fun _ => le_rfl) ⟨Classical.choice inferInstance, rfl⟩

theorem minimum_mono (f g : I → ℕ) (h : ∀ i, f i ≤ g i) : minimum f ≤ minimum g := by
  obtain ⟨i, hi⟩ := minimum_attained g
  exact hi ▸ (minimum_le f i).trans (h i)

theorem minimum_add_left (c : ℕ) (f : I → ℕ) :
    minimum (fun i => c + f i) = c + minimum f := by
  apply minimum_eq
  · intro i
    exact Nat.add_le_add_left (minimum_le f i) c
  · obtain ⟨i, hi⟩ := minimum_attained f
    exact ⟨i, congrArg (c + ·) hi⟩

theorem minimum_add_right (c : ℕ) (f : I → ℕ) :
    minimum (fun i => f i + c) = minimum f + c := by
  simpa only [Nat.add_comm] using minimum_add_left c f

theorem minimum_prod (f : I × J → ℕ) :
    minimum f = minimum (fun i => minimum (fun j => f (i, j))) := by
  apply minimum_eq
  · rintro ⟨i, j⟩
    exact (minimum_le _ i).trans (minimum_le _ j)
  · obtain ⟨i, hi⟩ := minimum_attained (fun i => minimum (fun j => f (i, j)))
    obtain ⟨j, hj⟩ := minimum_attained (fun j => f (i, j))
    exact ⟨(i, j), hj.trans hi⟩

theorem minimum_prod_add (f : I → ℕ) (g : J → ℕ) :
    minimum (fun p : I × J => f p.1 + g p.2) = minimum f + minimum g := by
  rw [minimum_prod]
  simp_rw [minimum_add_left]
  exact minimum_add_right _ _

end Minimum

theorem cap_pair_iff (B x y c m : ℕ) (hm : m ≤ B) :
    min (B + 1) x + min (B + 1) y + c = m ↔ x + y + c = m := by
  constructor
  · intro h
    have hx : x ≤ B := by
      by_contra hn
      have he : min (B + 1) x = B + 1 := min_eq_left (by omega)
      rw [he] at h
      omega
    have hy : y ≤ B := by
      by_contra hn
      have he : min (B + 1) y = B + 1 := min_eq_left (by omega)
      rw [he] at h
      omega
    simpa only [min_eq_right (by omega : x ≤ B + 1),
      min_eq_right (by omega : y ≤ B + 1)] using h
  · intro h
    have hx : x ≤ B + 1 := by omega
    have hy : y ≤ B + 1 := by omega
    simpa only [min_eq_right hx, min_eq_right hy] using h

theorem minimum_cap {I : Type*} [Fintype I] [Nonempty I]
    (B : ℕ) (f g : I → ℕ) (hz : ∃ i, f i = 0) (hg : ∀ i, g i ≤ B) :
    minimum (fun i => min (B + 1) (f i) + g i) = minimum (fun i => f i + g i) := by
  apply Nat.le_antisymm
  · apply minimum_mono
    intro i
    exact Nat.add_le_add_right (min_le_right _ _) _
  · obtain ⟨z, hz⟩ := hz
    let fc := fun i => min (B + 1) (f i) + g i
    have hm : minimum fc ≤ B := by
      have h := minimum_le fc z
      simp only [fc, hz, Nat.min_zero, Nat.zero_add] at h
      exact h.trans (hg z)
    obtain ⟨i, hi⟩ := minimum_attained fc
    have he : f i + g i = minimum fc := by
      have h := (cap_pair_iff B (f i) 0 (g i) (minimum fc) hm).mp
      exact h (by simpa [fc] using hi)
    exact he ▸ minimum_le (fun i => f i + g i) i

section Profiles
variable {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]

theorem normalize_add (B k : ℕ) (v : K → ℕ) :
    normalize B (fun a => k + v a) = shift k (normalize B v) := by
  simp only [normalize, shift, minimum_add_left, Nat.add_sub_add_left]

theorem message_normalize (B : ℕ) (v : K → ℕ) (c : K → K → ℕ)
    (hc : ∀ a b, c a b ≤ B) (a : K) :
    minimum (fun b => v b + c a b) = minimum v + message (normalize B v) c a := by
  have hf : (fun b => v b + c a b) =
      (fun b => minimum v + ((v b - minimum v) + c a b)) := by
    funext b
    have h := minimum_le v b
    omega
  rw [hf, minimum_add_left]
  congr 1
  symm
  apply minimum_cap
  · obtain ⟨b, hb⟩ := minimum_attained v
    exact ⟨b, by omega⟩
  · exact hc a

theorem costVector_tip (B : ℕ) (f : K → ℝ) (d a : K) :
    costVector B (.tip f) d a = if a = d then 0 else B + 1 := by
  exact minimum_const (I := Tail (.tip f)) _

theorem minimum_assignment (B : ℕ) (t : Tree K) (d : Data t)
    (c : K → K → ℕ) (a : K) :
    minimum (fun h : Assignment t => rawCost B t d h + c a h.1) =
      minimum (fun b => costVector B t d b + c a b) := by
  rw [minimum_prod]
  simp_rw [minimum_add_right]
  rfl

theorem costVector_unary (B : ℕ) (f : K → ℝ) (P : K → K → ℝ)
    (c : K → K → ℕ) (t : Tree K) (d : Data t) (a : K) :
    costVector B (.unary f P c t) d a =
      minimum (fun b => costVector B t d b + c a b) := by
  exact minimum_assignment B t d c a

theorem costVector_fork (B : ℕ) (f : K → ℝ) (P Q : K → K → ℝ)
    (c d : K → K → ℕ) (l r : Tree K) (obs : Data l × Data r) (a : K) :
    costVector B (.fork f P c l Q d r) obs a =
      minimum (fun b => costVector B l obs.1 b + c a b) +
      minimum (fun b => costVector B r obs.2 b + d a b) := by
  change minimum (fun p : Assignment l × Assignment r =>
    (rawCost B l obs.1 p.1 + c a p.1.1) +
    (rawCost B r obs.2 p.2 + d a p.2.1)) = _
  rw [minimum_prod_add
    (fun x : Assignment l => rawCost B l obs.1 x + c a x.1)
    (fun y : Assignment r => rawCost B r obs.2 y + d a y.1),
    minimum_assignment, minimum_assignment]

/-- The bounded signature algorithm equals exhaustive ancestral assignment
minimization, for every observed pattern on every finite unary/binary tree. -/
theorem compute_correct (B : ℕ) (t : Tree K) (h : Bounded B t) (obs : Data t) :
    compute B t obs = normalize B (costVector B t obs) := by
  induction t with
  | tip f =>
      have hv : costVector B (.tip f) obs =
          (fun a => if a = obs then 0 else B + 1) := funext (costVector_tip B f obs)
      rw [hv]
      rfl
  | unary f P c t ih =>
      rcases h with ⟨hc, ht⟩
      have hv : costVector B (.unary f P c t) obs =
          (fun a => minimum (costVector B t obs) +
            message (normalize B (costVector B t obs)) c a) := by
        funext a
        rw [costVector_unary]
        exact message_normalize B _ c hc a
      rw [compute, ih ht obs, hv, normalize_add]
      rfl
  | fork f P c l Q d r ihl ihr =>
      rcases h with ⟨hc, hl, hd, hr⟩
      have hv : costVector B (.fork f P c l Q d r) obs =
          (fun a => (minimum (costVector B l obs.1) + minimum (costVector B r obs.2)) +
            (message (normalize B (costVector B l obs.1)) c a +
             message (normalize B (costVector B r obs.2)) d a)) := by
        funext a
        rw [costVector_fork, message_normalize B _ c hc,
          message_normalize B _ d hd]
        omega
      rw [compute, ihl hl obs.1, ihr hr obs.2, hv, normalize_add]
      rfl

theorem minimum_pair_cap (B : ℕ) (l r : K → ℕ) (c : K → K → ℕ)
    (hl : ∃ a, l a = 0) (hr : ∃ b, r b = 0) (hc : ∀ a b, c a b ≤ B) :
    minimum (pairCost c (fun a => min (B + 1) (l a))
      (fun b => min (B + 1) (r b))) = minimum (pairCost c l r) := by
  apply Nat.le_antisymm
  · apply minimum_mono
    intro p
    have h1 := min_le_right (B + 1) (l p.1)
    have h2 := min_le_right (B + 1) (r p.2)
    dsimp [pairCost]
    omega
  · let clipped := pairCost c (fun a => min (B + 1) (l a))
        (fun b => min (B + 1) (r b))
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hr
    have hm : minimum clipped ≤ B := by
      have h := minimum_le clipped (a, b)
      simp only [clipped, pairCost, ha, hb, Nat.min_zero, Nat.zero_add] at h
      exact h.trans (hc a b)
    obtain ⟨p, hp⟩ := minimum_attained clipped
    have he : pairCost c l r p = minimum clipped :=
      (cap_pair_iff B _ _ _ _ hm).mp hp
    exact he ▸ minimum_le (pairCost c l r) p

/-- Capping preserves the complete optimal endpoint-pair set, not just its score. -/
theorem normalized_edge_exact (B : ℕ) (v w : K → ℕ) (c : K → K → ℕ)
    (hc : ∀ a b, c a b ≤ B) :
    edgeSummary c (normalize B v) (normalize B w) =
      (minimum (pairCost c v w), pairSet c v w) := by
  let l := fun a => v a - minimum v
  let r := fun b => w b - minimum w
  have hl : ∃ a, l a = 0 := by
    obtain ⟨a, ha⟩ := minimum_attained v
    exact ⟨a, by simp [l, ha]⟩
  have hr : ∃ b, r b = 0 := by
    obtain ⟨b, hb⟩ := minimum_attained w
    exact ⟨b, by simp [r, hb]⟩
  have hcap := minimum_pair_cap B l r c hl hr hc
  have hcost : pairCost c v w =
      (fun p => (minimum v + minimum w) + pairCost c l r p) := by
    funext p
    have hv := minimum_le v p.1
    have hw := minimum_le w p.2
    dsimp [l, r, pairCost]
    omega
  have hmin : minimum (pairCost c v w) =
      (minimum v + minimum w) + minimum (pairCost c l r) := by
    rw [hcost, minimum_add_left]
  have hm : minimum (pairCost c l r) ≤ B := by
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hr
    have h := minimum_le (pairCost c l r) (a, b)
    simp only [pairCost, ha, hb, Nat.zero_add] at h
    exact h.trans (hc a b)
  apply Prod.ext
  · change minimum v + minimum w + minimum
        (pairCost c (fun a => min (B + 1) (l a))
          (fun b => min (B + 1) (r b))) = _
    rw [hcap, hmin]
  · apply Finset.ext
    intro p
    change p ∈ pairSet c (normalize B v).2 (normalize B w).2 ↔
      p ∈ pairSet c v w
    simp only [pairSet, Finset.mem_filter, Finset.mem_univ, true_and]
    let clipped := pairCost c (fun a => min (B + 1) (l a))
      (fun b => min (B + 1) (r b))
    change clipped p = minimum clipped ↔ pairCost c v w p = minimum (pairCost c v w)
    change minimum clipped = _ at hcap
    rw [hcap, hmin, hcost]
    simp only [Nat.add_left_cancel_iff]
    exact cap_pair_iff B (l p.1) (r p.2) (c p.1 p.2) _ hm

end Profiles

section HardConstraints
variable {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]

theorem repair_observations (t : Tree K) (d : Data t) (h : Assignment t) :
    observations t (repair t d h) = d := by
  induction t with
  | tip f => rfl
  | unary f P c t ih => exact ih d h.2
  | fork f P c l Q e r ihl ihr =>
      exact Prod.ext (ihl d.1 h.2.1) (ihr d.2 h.2.2)

theorem repair_fixed (t : Tree K) (d : Data t) (h : Assignment t)
    (hh : observations t h = d) : repair t d h = h := by
  induction t with
  | tip f =>
      rcases h with ⟨a, u⟩
      cases u
      exact Prod.ext hh.symm rfl
  | unary f P c t ih => exact Prod.ext rfl (ih d h.2 hh)
  | fork f P c l Q e r ihl ihr =>
      exact Prod.ext rfl (Prod.ext
        (ihl d.1 h.2.1 (congrArg Prod.fst hh))
        (ihr d.2 h.2.2 (congrArg Prod.snd hh)))

theorem errors_zero (t : Tree K) (d : Data t) (h : Assignment t) :
    errors t d h = 0 ↔ observations t h = d := by
  induction t with
  | tip f =>
      change K at d
      simp [errors, observations]
  | unary f P c t ih => exact ih d h.2
  | fork f P c l Q e r ihl ihr =>
      change Data l × Data r at d
      obtain ⟨dl, dr⟩ := d
      simp only [errors, observations, Nat.add_eq_zero_iff,
        ihl dl h.2.1, ihr dr h.2.2, Prod.mk.injEq]

theorem repair_edge_bound (B : ℕ) (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B)
    (a : K) (t : Tree K) (d : Data t) (h : Assignment t) :
    c a (repair t d h).1 ≤ c a h.1 + B * rootChanged t d h := by
  unfold rootChanged
  split_ifs with he
  · simp only [he, Nat.mul_zero, Nat.add_zero, le_refl]
  · have hb := hc a (repair t d h).1
    simp only [Nat.mul_one]
    omega

/-- Every repaired wrong leaf saves at least one unit after paying for any
incident edge change. The last term reserves payment for an outside edge. -/
theorem repair_cost_bound (B : ℕ) (t : Tree K) (ht : Bounded B t)
    (d : Data t) (h : Assignment t) :
    rawCost B t d (repair t d h) + errors t d h + B * rootChanged t d h ≤
      rawCost B t d h := by
  induction t with
  | tip f =>
      change K at d
      by_cases he : h.1 = d
      · simp [rawCost, repair, errors, rootChanged, he]
      · have he' : d ≠ h.1 := Ne.symm he
        simp [rawCost, repair, errors, rootChanged, he, he', Nat.add_comm]
  | unary f P c t ih =>
      rcases ht with ⟨hc, ht⟩
      have h1 := ih ht d h.2
      have h2 := repair_edge_bound B c hc h.1 t d h.2
      simp only [rawCost, repair, errors, rootChanged, if_pos rfl, ite_true,
        Nat.mul_zero, Nat.add_zero]
      omega
  | fork f P c l Q e r ihl ihr =>
      rcases ht with ⟨hc, hl, he, hr⟩
      have h1 := ihl hl d.1 h.2.1
      have h2 := ihr hr d.2 h.2.2
      have h3 := repair_edge_bound B c hc h.1 l d.1 h.2.1
      have h4 := repair_edge_bound B e he h.1 r d.2 h.2.2
      simp only [rawCost, repair, errors, rootChanged, if_pos rfl, ite_true,
        Nat.mul_zero, Nat.add_zero]
      omega

theorem repair_cross_edge_bound (B : ℕ) (c : K → K → ℕ)
    (hc : ∀ a b, c a b ≤ B) (l r : Tree K) (d : Data l) (e : Data r)
    (h : Assignment l × Assignment r) :
    c (repair l d h.1).1 (repair r e h.2).1 ≤ c h.1.1 h.2.1 +
      B * rootChanged l d h.1 + B * rootChanged r e h.2 := by
  have hb := hc (repair l d h.1).1 (repair r e h.2).1
  unfold rootChanged
  split_ifs with h1 h2 h2
  · simp [h1, h2]
  · simp only [Nat.mul_zero, Nat.mul_one]
    omega
  · simp only [Nat.mul_zero, Nat.mul_one]
    omega
  · simp only [Nat.mul_one]
    omega

theorem global_repair_bound (B : ℕ) (l r : Tree K)
    (hl : Bounded B l) (hr : Bounded B r) (d : Data l) (e : Data r)
    (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B)
    (h : Assignment l × Assignment r) :
    globalCost B l r d e c (repair l d h.1, repair r e h.2) +
      errors l d h.1 + errors r e h.2 ≤ globalCost B l r d e c h := by
  have h1 := repair_cost_bound B l hl d h.1
  have h2 := repair_cost_bound B r hr e h.2
  have h3 := repair_cross_edge_bound B c hc l r d e h
  dsimp [globalCost]
  omega

theorem global_minimizer_feasible (B : ℕ) (l r : Tree K)
    (hl : Bounded B l) (hr : Bounded B r) (d : Data l) (e : Data r)
    (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B)
    (h : Assignment l × Assignment r)
    (hm : globalCost B l r d e c h = minimum (globalCost B l r d e c)) :
    observations l h.1 = d ∧ observations r h.2 = e := by
  have h1 := global_repair_bound B l r hl hr d e c hc h
  have h2 := minimum_le (globalCost B l r d e c) (repair l d h.1, repair r e h.2)
  have hz1 : errors l d h.1 = 0 := by omega
  have hz2 : errors r e h.2 = 0 := by omega
  exact ⟨(errors_zero l d h.1).mp hz1, (errors_zero r e h.2).mp hz2⟩

theorem global_profile_minimum (B : ℕ) (l r : Tree K) (d : Data l) (e : Data r)
    (c : K → K → ℕ) :
    minimum (globalCost B l r d e c) =
      minimum (pairCost c (costVector B l d) (costVector B r e)) := by
  apply minimum_eq
  · intro h
    have hp := minimum_le (pairCost c (costVector B l d) (costVector B r e)) (h.1.1, h.2.1)
    have h1 := minimum_le (fun t : Tail l => rawCost B l d (h.1.1, t)) h.1.2
    have h2 := minimum_le (fun t : Tail r => rawCost B r e (h.2.1, t)) h.2.2
    change costVector B l d h.1.1 ≤ rawCost B l d h.1 at h1
    change costVector B r e h.2.1 ≤ rawCost B r e h.2 at h2
    dsimp [pairCost] at hp
    dsimp [globalCost]
    omega
  · obtain ⟨p, hp⟩ := minimum_attained
        (pairCost c (costVector B l d) (costVector B r e))
    obtain ⟨x, hx⟩ := minimum_attained (fun t : Tail l => rawCost B l d (p.1, t))
    obtain ⟨y, hy⟩ := minimum_attained (fun t : Tail r => rawCost B r e (p.2, t))
    refine ⟨((p.1, x), (p.2, y)), ?_⟩
    change rawCost B l d (p.1, x) + rawCost B r e (p.2, y) + c p.1 p.2 = _
    rw [hx, hy]
    exact hp

theorem hard_minimum_eq (B : ℕ) (l r : Tree K)
    (hl : Bounded B l) (hr : Bounded B r) (d : Data l) (e : Data r)
    (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B) :
    hardMinimum B l r d e c = minimum (globalCost B l r d e c) := by
  apply minimum_eq
  · intro h
    exact minimum_le _ (repair l d h.1, repair r e h.2)
  · obtain ⟨h, hh⟩ := minimum_attained (globalCost B l r d e c)
    obtain ⟨h1, h2⟩ := global_minimizer_feasible B l r hl hr d e c hc h hh
    exact ⟨h, by rw [repair_fixed l d h.1 h1, repair_fixed r e h.2 h2]; exact hh⟩

theorem hard_pairs_eq (B : ℕ) (l r : Tree K)
    (hl : Bounded B l) (hr : Bounded B r) (d : Data l) (e : Data r)
    (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B) :
    hardOptimalPairs B l r d e c =
      pairSet c (costVector B l d) (costVector B r e) := by
  classical
  have hmin := hard_minimum_eq B l r hl hr d e c hc
  have hprof := global_profile_minimum B l r d e c
  apply Finset.ext
  intro p
  simp only [hardOptimalPairs, pairSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, rfl, h1, h2, hh⟩
    have hp := minimum_le (pairCost c (costVector B l d) (costVector B r e))
        (h.1.1, h.2.1)
    have hx := minimum_le (fun t : Tail l => rawCost B l d (h.1.1, t)) h.1.2
    have hy := minimum_le (fun t : Tail r => rawCost B r e (h.2.1, t)) h.2.2
    change costVector B l d h.1.1 ≤ rawCost B l d h.1 at hx
    change costVector B r e h.2.1 ≤ rawCost B r e h.2 at hy
    dsimp [globalCost, pairCost] at *
    omega
  · intro hp
    obtain ⟨x, hx⟩ := minimum_attained (fun t : Tail l => rawCost B l d (p.1, t))
    obtain ⟨y, hy⟩ := minimum_attained (fun t : Tail r => rawCost B r e (p.2, t))
    let h : Assignment l × Assignment r := ((p.1, x), (p.2, y))
    have hh : globalCost B l r d e c h = minimum (globalCost B l r d e c) := by
      rw [hprof]
      change rawCost B l d (p.1, x) + rawCost B r e (p.2, y) + c p.1 p.2 = _
      rw [hx, hy]
      exact hp
    obtain ⟨h1, h2⟩ := global_minimizer_feasible B l r hl hr d e c hc h hh
    exact ⟨h, rfl, h1, h2, hh.trans hmin.symm⟩

theorem normalized_hard_edge (B : ℕ) (l r : Tree K)
    (hl : Bounded B l) (hr : Bounded B r) (d : Data l) (e : Data r)
    (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B) :
    edgeSummary c (compute B l d) (compute B r e) =
      (hardMinimum B l r d e c, hardOptimalPairs B l r d e c) := by
  rw [compute_correct B l hl, compute_correct B r hr, normalized_edge_exact B _ _ c hc,
    hard_minimum_eq B l r hl hr d e c hc, global_profile_minimum,
    hard_pairs_eq B l r hl hr d e c hc]

end HardConstraints

section Distribution
variable {I J S T U : Type*}

theorem map_finite_sum {M : Type*} [Zero M] (p : I →₀ M)
    (v : I → M → Dist S) (g : S → T) :
    (p.sum v).mapDomain g = p.sum (fun i x => (v i x).mapDomain g) := by
  exact map_finsuppSum (Finsupp.mapDomain.addMonoidHom g : Dist S →+ Dist T) p v

theorem map_combine (f : I → J → S) (g : S → T) (p : Dist I) (q : Dist J) :
    (combine f p q).mapDomain g = combine (fun i j => g (f i j)) p q := by
  classical
  simp only [combine, map_finite_sum, Finsupp.mapDomain_single]

theorem combine_map_left (f : I → S) (g : S → J → T) (p : Dist I) (q : Dist J) :
    combine g (p.mapDomain f) q = combine (fun i j => g (f i) j) p q := by
  classical
  unfold combine
  apply Finsupp.sum_mapDomain_index
  · intro s
    simp
  · intro s x y
    simp [add_mul, Finsupp.single_add, Finsupp.sum_add]

theorem combine_map_right (f : J → S) (g : I → S → T) (p : Dist I) (q : Dist J) :
    combine g p (q.mapDomain f) = combine (fun i j => g i (f j)) p q := by
  classical
  unfold combine
  apply Finsupp.sum_congr
  intro i hi
  apply Finsupp.sum_mapDomain_index
  · intro s
    simp
  · intro s x y
    simp [mul_add, Finsupp.single_add]

theorem combine_congr (f g : I → J → S) (h : ∀ i j, f i j = g i j)
    (p : Dist I) (q : Dist J) : combine f p q = combine g p q := by
  have : f = g := funext (fun i => funext (h i))
  rw [this]

/-- The finite-table recurrence is exactly the distribution of the computed
signature under the explicit finite generative tree, including its true states. -/
theorem table_correct {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (B : ℕ) (t : Tree K) (a : K) :
    table B t a = (histories t a).mapDomain (fun h => compute B t (observations t h)) := by
  classical
  induction t generalizing a with
  | tip f => simp [table, histories, observations]
  | unary f P c t ih =>
      simp only [table, histories, Finsupp.mapDomain_finsetSum,
        Finsupp.mapDomain_smul]
      apply Finset.sum_congr rfl
      intro b hb
      rw [ih b, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl
  | fork f P c l Q d r ihl ihr =>
      simp only [table, histories, Finsupp.mapDomain_finsetSum,
        Finsupp.mapDomain_smul]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro z hz
      rw [ihl b, ihr z, combine_map_left, combine_map_right, map_combine]
      rfl

/-- Main exact law. The right hand side enumerates true histories and minimizes
over all actual ancestral assignments via `costVector`. The left hand side
uses only finite capped signatures. -/
theorem edge_law_exact {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (B : ℕ) (l r : Tree K) (hl : Bounded B l) (hr : Bounded B r)
    (P : K → K → ℝ) (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B) :
    edgeLaw B l r P c = exhaustiveEdgeLaw B l r P c := by
  classical
  unfold edgeLaw exhaustiveEdgeLaw
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [table_correct, table_correct, combine_map_left, combine_map_right]
  congr 1
  apply combine_congr
  intro h k
  rw [compute_correct B l hl, compute_correct B r hr,
    normalized_edge_exact B _ _ c hc]

/-- Main theorem with hard observed-tip constraints and actual full optimal
ancestral assignments. Tip endpoints of the cut edge are included. -/
theorem edge_law_hard_exact {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (B : ℕ) (l r : Tree K) (hl : Bounded B l) (hr : Bounded B r)
    (P : K → K → ℝ) (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B) :
    edgeLaw B l r P c = hardExhaustiveEdgeLaw B l r P c := by
  classical
  unfold edgeLaw hardExhaustiveEdgeLaw
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [table_correct, table_correct, combine_map_left, combine_map_right]
  congr 1
  apply combine_congr
  intro h k
  rw [normalized_hard_edge B l r hl hr _ _ c hc]

theorem marked_edge_law_exact {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    (B : ℕ) (l r : Tree K) (hl : Bounded B l) (hr : Bounded B r)
    (marks : ℕ → K → K → ℝ) (c : K → K → ℕ) (hc : ∀ a b, c a b ≤ B) :
    ∀ m, edgeLaw B l r (marks m) c = hardExhaustiveEdgeLaw B l r (marks m) c := by
  intro m
  exact edge_law_hard_exact B l r hl hr (marks m) c hc

end Distribution
end
end EdgeLawsChallenge
