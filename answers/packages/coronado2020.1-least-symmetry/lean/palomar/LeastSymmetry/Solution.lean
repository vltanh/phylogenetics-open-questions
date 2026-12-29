import LeastSymmetry.Main

namespace LeastSymmetryChallenge
open LeastSymmetry Finset
variable {α β R : Type*} [DecidableEq α] [DecidableEq β] [CommRing R]

theorem pair_lower (f : α → ℕ) (m : ℕ) (hlow : ∀ a, m ≤ f a)
    (q : Sym2 α) :
    2*m + (if TwoMinima f m then 0 else 1) ≤ pairScore f q := by
  exact LeastSymmetry.pair_lower f m hlow q

theorem pair_attained (f : α → ℕ) (m : ℕ) (hm : ∃ a, f a = m) :
    ∃ q : Sym2 α,
      pairScore f q = 2*m + (if TwoMinima f m then 0 else 1) := by
  exact LeastSymmetry.pair_attained f m hm

theorem pair_at_double_iff (f : α → ℕ) (m : ℕ)
    (hlow : ∀ a, m ≤ f a) (a b : α) :
    pairScore f s(a,b) = 2*m ↔ f a = m ∧ f b = m ∧ a ≠ b := by
  exact LeastSymmetry.pair_at_double_iff f m hlow a b

theorem pair_at_successor_iff (f : α → ℕ) (m : ℕ)
    (hlow : ∀ a, m ≤ f a) (a b : α) :
    pairScore f s(a,b) = 2*m+1 ↔
      (a=b ∧ f a=m) ∨
      (a≠b ∧ ((f a=m ∧ f b=m+1) ∨ (f b=m ∧ f a=m+1))) := by
  exact LeastSymmetry.pair_at_successor_iff f m hlow a b

theorem three_pairs_exhaust (f : α → ℕ) (m : ℕ)
    (a b c : α) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hlow : ∀ x, m≤f x)
    (hexact : ∀ x, f x=m ↔ x=a ∨ x=b ∨ x=c) (q : Sym2 α) :
    pairScore f q = 2*m ↔ q=s(a,b) ∨ q=s(a,c) ∨ q=s(b,c) := by
  exact LeastSymmetry.three_pairs_exhaust f m a b c hab hac hbc hlow hexact q

theorem one_child_exchange (f : α → ℕ) (A : Finset α) (x y : α)
    (hx : ThreeBelow f A x) (hy : y∈A) :
    ThreeBelow (pairScore f) A.sym2 s(x,y) := by
  exact LeastSymmetry.one_child_exchange f A x y hx hy

theorem covers_square (f : α → ℕ) (S A : Finset α) (h : Covers f S A) :
    Covers (pairScore f) S.sym2 A.sym2 := by
  exact LeastSymmetry.covers_square f S A h

theorem covers_product (f : α → ℕ) (g : β → ℕ)
    (S A : Finset α) (T B : Finset β)
    (hs : Covers f S A) (ht : Covers g T B) :
    Covers (fun p : α×β => f p.1+g p.2) (S×ˢT) (A×ˢB) := by
  exact LeastSymmetry.covers_product f g S A T B hs ht

theorem covers_trans (f : α → ℕ) (S A B : Finset α)
    (ha : Covers f S A) (hb : Covers f A B) : Covers f S B := by
  exact LeastSymmetry.covers_trans f S A B ha hb

theorem takeThree_covers (f : α → ℕ) (S : Finset α) : Covers f S (takeLeast f 3 S) := by
  exact LeastSymmetry.takeThree_covers f S

theorem compressed_square_step (f : α → ℕ) (S A : Finset α) (h : Covers f S A) :
    Covers (pairScore f) S.sym2 (takeLeast (pairScore f) 3 A.sym2) := by
  exact LeastSymmetry.compressed_square_step f S A h

theorem candidate_coverage (h n : ℕ) (A : (k : ℕ) → Finset (OptimalShape h k))
    (ih : ∀ k, Covers (symmetry h k) Finset.univ (A k)) :
    Covers (symmetry (h+1) n) Finset.univ (candidates h n A) := by
  exact LeastSymmetry.candidate_coverage h n A ih

theorem compressed_covers (h n : ℕ) :
    Covers (symmetry h n) Finset.univ (compressed h n) := by
  exact LeastSymmetry.compressed_covers h n

theorem compressed_optimum (h n m : ℕ) :
    (∀ t : OptimalShape h n, m ≤ symmetry h n t) ↔
      ∀ t∈compressed h n, m ≤ symmetry h n t := by
  exact LeastSymmetry.compressed_optimum h n m

theorem compressed_attainment (h n m : ℕ)
    (hlo : ∀ t : OptimalShape h n, m ≤ symmetry h n t) :
    (∃ t : OptimalShape h n, symmetry h n t=m) ↔
      ∃ t∈compressed h n, symmetry h n t=m := by
  exact LeastSymmetry.compressed_attainment h n m hlo

theorem compressed_card (h n : ℕ) : (compressed h n).card≤3 := by
  exact LeastSymmetry.compressed_card h n

theorem raw_height_budget (t : RawTree) : rawHeight t≤rawLeaves t-1 := by
  exact LeastSymmetry.raw_height_budget t

theorem weighted_square (f : α → ℕ) (S : Finset α) (z : R) :
    2*pairInventory f S z =
      (inventory f S z)^2 + (2*z-1)*doubledInventory f S z := by
  exact LeastSymmetry.weighted_square f S z

theorem weighted_product {β : Type*} [DecidableEq β]
    (f : α → ℕ) (g : β → ℕ) (S : Finset α) (T : Finset β) (z : R) :
    (∑ p∈S×ˢT, z^(f p.1+g p.2)) = inventory f S z * inventory g T z := by
  exact LeastSymmetry.weighted_product f g S T z

theorem base_minimum : ∀ t : RayShape 4,
    29 ≤ raySymmetry 4 t ∧
    (raySymmetry 4 t=29 ↔ t=baseA ∨ t=baseB ∨ t=baseC) := by
  exact LeastSymmetry.base_minimum

theorem ray_minimum (r : ℕ) : ∀ t : RayShape (r+4),
    29*2^r ≤ raySymmetry (r+4) t ∧
    (raySymmetry (r+4) t = 29*2^r ↔
      t=rayTriple r 0 ∨ t=rayTriple r 1 ∨ t=rayTriple r 2) := by
  exact LeastSymmetry.ray_minimum r

theorem ray_minimum_count (r : ℕ) :
    Nat.card {t : RayShape (r+4) // raySymmetry (r+4) t=29*2^r}=3 := by
  exact LeastSymmetry.ray_minimum_count r

theorem balancedRay_symmetry (k : ℕ) :
    raySymmetry k (balancedRay k) = 2^(k+1)-1 := by
  exact LeastSymmetry.balancedRay_symmetry k

theorem balancedRay_at_48 (r : ℕ) :
    raySymmetry (r+4) (balancedRay (r+4))=32*2^r-1 := by
  exact LeastSymmetry.balancedRay_at_48 r

theorem ray_gap (r : ℕ) :
    (32*2^r-1) - 29*2^r = 3*2^r-1 := by
  exact LeastSymmetry.ray_gap r

end LeastSymmetryChallenge
