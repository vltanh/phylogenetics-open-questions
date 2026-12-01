import Mathlib

-- Independent literal definition snapshot. No proof-library import.
namespace LeastSymmetry
open Finset
section
variable {α : Type*} [DecidableEq α]
def pairScore (f : α → ℕ) : Sym2 α → ℕ :=
  Sym2.lift ⟨fun a b => f a + f b + if a = b then 1 else 0,
    by intro a b; by_cases h : a = b <;> simp [h, eq_comm, Nat.add_comm]⟩
def TwoMinima (f : α → ℕ) (m : ℕ) : Prop :=
  ∃ a b, a ≠ b ∧ f a = m ∧ f b = m
noncomputable instance twoMinimaDecidable (f : α → ℕ) (m : ℕ) :
    Decidable (TwoMinima f m) := Classical.propDecidable _
end

section
variable {α : Type*} [DecidableEq α]
def ThreeBelow (f : α → ℕ) (A : Finset α) (x : α) : Prop :=
  ∃ a b c, a∈A ∧ b∈A ∧ c∈A ∧ a≠b ∧ a≠c ∧ b≠c ∧
    f a≤f x ∧ f b≤f x ∧ f c≤f x
def Covers (f : α → ℕ) (S A : Finset α) : Prop :=
  A⊆S ∧ ∀ x∈S, x∉A → ThreeBelow f A x
theorem exists_least (f : α → ℕ) (S : Finset α) (hne : S.Nonempty) :
    ∃ a∈S, ∀ x∈S, f a≤f x := by
  have hne' : (S.image f).Nonempty := hne.image f
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image f) hne')
  refine ⟨a,ha,?_⟩
  intro x hx
  rw [he]
  exact Finset.min'_le (S.image f) (f x) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
noncomputable def least (f : α → ℕ) (S : Finset α) (h : S.Nonempty) : α :=
  Classical.choose (exists_least f S h)
noncomputable def takeLeast (f : α → ℕ) : ℕ → Finset α → Finset α
  | 0, _ => ∅
  | k+1, S => if h : S.Nonempty then
      insert (least f S h) (takeLeast f k (S.erase (least f S h))) else ∅
end

section
def collessMin : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n+2 => collessMin ((n+2)/2) + collessMin ((n+3)/2) + (n+2)%2
termination_by n => n
decreasing_by all_goals omega
def StrictSplit (n : ℕ) :=
  {a : Fin n // 0<a.val ∧ a.val<n-a.val ∧
    collessMin a.val + collessMin (n-a.val) + ((n-a.val)-a.val) = collessMin n}
def EqualWitness (n : ℕ) := PLift (2≤n ∧ n%2=0)
instance finiteStrictSplit (n : ℕ) : Finite (StrictSplit n) := by
  unfold StrictSplit
  infer_instance
instance finiteEqualWitness (n : ℕ) : Finite (EqualWitness n) := by
  unfold EqualWitness
  infer_instance
noncomputable instance strictSplitFintype (n : ℕ) : Fintype (StrictSplit n) :=
  Fintype.ofFinite _
noncomputable instance equalWitnessFintype (n : ℕ) : Fintype (EqualWitness n) :=
  Fintype.ofFinite _
def OptimalShape (h n : ℕ) : Type :=
  Nat.rec (motive := fun _ => ℕ → Type)
    (fun k => PLift (k = 1))
    (fun _ shapes k => PLift (k = 1) ⊕
      ((Σ a : StrictSplit k, shapes a.val.val × shapes (k - a.val.val)) ⊕
        (EqualWitness k × Sym2 (shapes (k / 2))))) h n
instance finiteOptimalShape (h n : ℕ) : Finite (OptimalShape h n) := by
  induction h generalizing n with
  | zero => exact inferInstanceAs (Finite (PLift (n = 1)))
  | succ h ih =>
    letI (k : ℕ) : Finite (OptimalShape h k) := ih k
    letI : Finite (Sym2 (OptimalShape h (n/2))) := by
      classical
      letI := Fintype.ofFinite (OptimalShape h (n/2))
      infer_instance
    change Finite (PLift (n = 1) ⊕
      ((Σ a : StrictSplit n, OptimalShape h a.val.val × OptimalShape h (n - a.val.val)) ⊕
        (EqualWitness n × Sym2 (OptimalShape h (n / 2)))))
    infer_instance
noncomputable instance optimalShapeFintype (h n : ℕ) : Fintype (OptimalShape h n) :=
  Fintype.ofFinite _
noncomputable instance optimalShapeDecidableEq (h n : ℕ) : DecidableEq (OptimalShape h n) :=
  Classical.decEq _
noncomputable def symmetry : (h n : ℕ) → OptimalShape h n → ℕ
  | 0, _, _ => 0
  | h+1, _, .inl _ => 0
  | h+1, n, .inr (.inl ⟨a,x,y⟩) => symmetry h a.val.val x + symmetry h (n-a.val.val) y
  | h+1, n, .inr (.inr (_,q)) => pairScore (symmetry h (n/2)) q
def leafRoot (h n : ℕ) (p : PLift (n=1)) : OptimalShape (h+1) n := .inl p
def strictRoot (h n : ℕ) (a : StrictSplit n)
    (p : OptimalShape h a.val.val × OptimalShape h (n-a.val.val)) : OptimalShape (h+1) n :=
  .inr (.inl ⟨a,p⟩)
def equalRoot (h n : ℕ) (ev : EqualWitness n)
    (q : Sym2 (OptimalShape h (n/2))) : OptimalShape (h+1) n := .inr (.inr (ev,q))
noncomputable def candidates (h n : ℕ) (A : (k : ℕ) → Finset (OptimalShape h k)) :
    Finset (OptimalShape (h+1) n) := by
  classical
  exact ((Finset.univ : Finset (PLift (n=1))).image (leafRoot h n)) ∪
    ((Finset.univ.biUnion fun a : StrictSplit n =>
      ((A a.val.val) ×ˢ (A (n-a.val.val))).image (strictRoot h n a)) ∪
     (Finset.univ.biUnion fun ev : EqualWitness n =>
      ((A (n/2)).sym2).image (equalRoot h n ev)))
noncomputable def compressed : (h n : ℕ) → Finset (OptimalShape h n)
  | 0, _ => Finset.univ
  | h+1, n => takeLeast (symmetry (h+1) n) 3 (candidates h n (compressed h))
inductive RawTree where
  | leaf : RawTree
  | fork : RawTree → RawTree → RawTree
def rawLeaves : RawTree → ℕ
  | .leaf => 1
  | .fork a b => rawLeaves a+rawLeaves b
def rawHeight : RawTree → ℕ
  | .leaf => 0
  | .fork a b => max (rawHeight a) (rawHeight b)+1
end

section
variable {α R : Type*} [DecidableEq α] [CommRing R]
def inventory (f : α → ℕ) (S : Finset α) (z : R) : R := ∑ a∈S, z^(f a)
def doubledInventory (f : α → ℕ) (S : Finset α) (z : R) : R := ∑ a∈S, z^(2*f a)
def pairInventory (f : α → ℕ) (S : Finset α) (z : R) : R :=
  ∑ q∈S.sym2, z^(pairScore f q)
end

section
def RayShape : ℕ → Type
  | 0 => Unit
  | k+1 => Unit ⊕ Sym2 (RayShape k)
instance rayDecidableEq (k : ℕ) : DecidableEq (RayShape k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Unit ⊕ Sym2 (RayShape k)))
instance rayFintype (k : ℕ) : Fintype (RayShape k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Unit ⊕ Sym2 (RayShape k)))
def raySymmetry : (k : ℕ) → RayShape k → ℕ
  | 0, _ => 1
  | k+1, .inl _ => 3*2^(k+1)-2
  | k+1, .inr q => pairScore (raySymmetry k) q
def baseA : RayShape 4 := by
  let e : RayShape 0 := ()
  let a : RayShape 1 := .inr s(e,e)
  let b : RayShape 1 := .inl ()
  let p : RayShape 2 := .inr s(a,a)
  let q : RayShape 2 := .inr s(a,b)
  let u : RayShape 3 := .inr s(p,q)
  exact .inr s(u,u)
def baseB : RayShape 4 := by
  let e : RayShape 0 := ()
  let a : RayShape 1 := .inr s(e,e)
  let b : RayShape 1 := .inl ()
  let p : RayShape 2 := .inr s(a,a)
  let q : RayShape 2 := .inr s(a,b)
  let u : RayShape 3 := .inr s(p,q)
  let v : RayShape 3 := .inr s(p,p)
  exact .inr s(u,v)
def baseC : RayShape 4 := by
  let e : RayShape 0 := ()
  let a : RayShape 1 := .inr s(e,e)
  let b : RayShape 1 := .inl ()
  let p : RayShape 2 := .inr s(a,a)
  let q : RayShape 2 := .inr s(a,b)
  let u : RayShape 3 := .inr s(p,q)
  let w : RayShape 3 := .inr s(q,q)
  exact .inr s(u,w)

-- Evaluate the finite base certificate on ordered presentations of the
-- unordered shape type. In particular, the computation never reduces a quotient.
def rayTriple : (r : ℕ) → Fin 3 → RayShape (r+4)
  | 0, i => if i=0 then baseA else if i=1 then baseB else baseC
  | r+1, i =>
    if i=0 then .inr s(rayTriple r 0,rayTriple r 1)
    else if i=1 then .inr s(rayTriple r 0,rayTriple r 2)
    else .inr s(rayTriple r 1,rayTriple r 2)
def balancedRay : (k : ℕ) → RayShape k
  | 0 => ()
  | k+1 => .inr s(balancedRay k, balancedRay k)
end

end LeastSymmetry

namespace LeastSymmetryChallenge
open LeastSymmetry Finset
variable {α β R : Type*} [DecidableEq α] [DecidableEq β] [CommRing R]

theorem pair_lower (f : α → ℕ) (m : ℕ) (hlow : ∀ a, m ≤ f a)
    (q : Sym2 α) :
    2*m + (if TwoMinima f m then 0 else 1) ≤ pairScore f q := by
  sorry

theorem pair_attained (f : α → ℕ) (m : ℕ) (hm : ∃ a, f a = m) :
    ∃ q : Sym2 α,
      pairScore f q = 2*m + (if TwoMinima f m then 0 else 1) := by
  sorry

theorem pair_at_double_iff (f : α → ℕ) (m : ℕ)
    (hlow : ∀ a, m ≤ f a) (a b : α) :
    pairScore f s(a,b) = 2*m ↔ f a = m ∧ f b = m ∧ a ≠ b := by
  sorry

theorem pair_at_successor_iff (f : α → ℕ) (m : ℕ)
    (hlow : ∀ a, m ≤ f a) (a b : α) :
    pairScore f s(a,b) = 2*m+1 ↔
      (a=b ∧ f a=m) ∨
      (a≠b ∧ ((f a=m ∧ f b=m+1) ∨ (f b=m ∧ f a=m+1))) := by
  sorry

theorem three_pairs_exhaust (f : α → ℕ) (m : ℕ)
    (a b c : α) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hlow : ∀ x, m≤f x)
    (hexact : ∀ x, f x=m ↔ x=a ∨ x=b ∨ x=c) (q : Sym2 α) :
    pairScore f q = 2*m ↔ q=s(a,b) ∨ q=s(a,c) ∨ q=s(b,c) := by
  sorry

theorem one_child_exchange (f : α → ℕ) (A : Finset α) (x y : α)
    (hx : ThreeBelow f A x) (hy : y∈A) :
    ThreeBelow (pairScore f) A.sym2 s(x,y) := by
  sorry

theorem covers_square (f : α → ℕ) (S A : Finset α) (h : Covers f S A) :
    Covers (pairScore f) S.sym2 A.sym2 := by
  sorry

theorem covers_product (f : α → ℕ) (g : β → ℕ)
    (S A : Finset α) (T B : Finset β)
    (hs : Covers f S A) (ht : Covers g T B) :
    Covers (fun p : α×β => f p.1+g p.2) (S×ˢT) (A×ˢB) := by
  sorry

theorem covers_trans (f : α → ℕ) (S A B : Finset α)
    (ha : Covers f S A) (hb : Covers f A B) : Covers f S B := by
  sorry

theorem takeThree_covers (f : α → ℕ) (S : Finset α) : Covers f S (takeLeast f 3 S) := by
  sorry

theorem compressed_square_step (f : α → ℕ) (S A : Finset α) (h : Covers f S A) :
    Covers (pairScore f) S.sym2 (takeLeast (pairScore f) 3 A.sym2) := by
  sorry

theorem candidate_coverage (h n : ℕ) (A : (k : ℕ) → Finset (OptimalShape h k))
    (ih : ∀ k, Covers (symmetry h k) Finset.univ (A k)) :
    Covers (symmetry (h+1) n) Finset.univ (candidates h n A) := by
  sorry

theorem compressed_covers (h n : ℕ) :
    Covers (symmetry h n) Finset.univ (compressed h n) := by
  sorry

theorem compressed_optimum (h n m : ℕ) :
    (∀ t : OptimalShape h n, m ≤ symmetry h n t) ↔
      ∀ t∈compressed h n, m ≤ symmetry h n t := by
  sorry

theorem compressed_attainment (h n m : ℕ)
    (hlo : ∀ t : OptimalShape h n, m ≤ symmetry h n t) :
    (∃ t : OptimalShape h n, symmetry h n t=m) ↔
      ∃ t∈compressed h n, symmetry h n t=m := by
  sorry

theorem compressed_card (h n : ℕ) : (compressed h n).card≤3 := by
  sorry

theorem raw_height_budget (t : RawTree) : rawHeight t≤rawLeaves t-1 := by
  sorry

theorem weighted_square (f : α → ℕ) (S : Finset α) (z : R) :
    2*pairInventory f S z =
      (inventory f S z)^2 + (2*z-1)*doubledInventory f S z := by
  sorry

theorem weighted_product {β : Type*} [DecidableEq β]
    (f : α → ℕ) (g : β → ℕ) (S : Finset α) (T : Finset β) (z : R) :
    (∑ p∈S×ˢT, z^(f p.1+g p.2)) = inventory f S z * inventory g T z := by
  sorry

theorem base_minimum : ∀ t : RayShape 4,
    29 ≤ raySymmetry 4 t ∧
    (raySymmetry 4 t=29 ↔ t=baseA ∨ t=baseB ∨ t=baseC) := by
  sorry

theorem ray_minimum (r : ℕ) : ∀ t : RayShape (r+4),
    29*2^r ≤ raySymmetry (r+4) t ∧
    (raySymmetry (r+4) t = 29*2^r ↔
      t=rayTriple r 0 ∨ t=rayTriple r 1 ∨ t=rayTriple r 2) := by
  sorry

theorem ray_minimum_count (r : ℕ) :
    Nat.card {t : RayShape (r+4) // raySymmetry (r+4) t=29*2^r}=3 := by
  sorry

theorem balancedRay_symmetry (k : ℕ) :
    raySymmetry k (balancedRay k) = 2^(k+1)-1 := by
  sorry

theorem balancedRay_at_48 (r : ℕ) :
    raySymmetry (r+4) (balancedRay (r+4))=32*2^r-1 := by
  sorry

theorem ray_gap (r : ℕ) :
    (32*2^r-1) - 29*2^r = 3*2^r-1 := by
  sorry

end LeastSymmetryChallenge
