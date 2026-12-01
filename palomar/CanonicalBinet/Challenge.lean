module
public import Mathlib
@[expose] public section

namespace CanonicalBinet

/-- Taxa are numbered solely to encode finite sets. Neither thinness nor
display uses the numerical order of their names. -/
structure Data (n : ℕ) where
  tree : Fin n → Fin n → Prop
  ret : Fin n → Fin n → Prop

def Data.Thin {n : ℕ} (B : Data n) : Prop :=
  (∀ x, ¬ B.tree x x ∧ ¬ B.ret x x) ∧
  (∀ x y, B.tree x y ↔ B.tree y x) ∧
  (∀ x y, B.ret x y → ¬ B.ret y x ∧ ¬ B.tree x y)

def Data.map {n : ℕ} (B : Data n) (p : Equiv.Perm (Fin n)) : Data n :=
  ⟨fun x y => B.tree (p.symm x) (p.symm y),
   fun x y => B.ret (p.symm x) (p.symm y)⟩

structure Net (n : ℕ) where
  size : ℕ
  root : Fin size
  leaf : Fin n → Fin size
  edge : Fin size → Fin size → Prop

abbrev Reach {V : Type} (e : V → V → Prop) := Relation.ReflTransGen e

noncomputable def deg {s : ℕ} (p : Fin s → Prop) : ℕ :=
  by classical exact (Finset.univ.filter p).card

def dominates {n : ℕ} (M : Net n) (v w : Fin M.size) : Prop :=
  v = M.root ∨ v = w ∨ ¬ Reach (fun a b => M.edge a b ∧ a ≠ v ∧ b ≠ v) M.root w

/-- All networks in the challenge are recoverable and have ordinary branching
vertices and two-parent, single-child reticulations. This contains every binary
source and each of the constructed multifurcating targets. -/
def Net.Valid {n : ℕ} (M : Net n) : Prop :=
  Function.Injective M.leaf ∧
  (∀ v, Reach M.edge M.root v ∧ ¬ Relation.TransGen M.edge v v) ∧
  deg (M.edge · M.root) = 0 ∧ 2 ≤ deg (M.edge M.root) ∧
  (∀ x, deg (M.edge · (M.leaf x)) = 1 ∧ deg (M.edge (M.leaf x)) = 0) ∧
  (∀ v, v ≠ M.root → (∀ x, M.leaf x ≠ v) →
    (deg (M.edge · v) = 1 ∧ 2 ≤ deg (M.edge v)) ∨
    (deg (M.edge · v) = 2 ∧ deg (M.edge v) = 1)) ∧
  (∀ v, (∀ x, dominates M v (M.leaf x)) → v = M.root)

def Net.Binary {n : ℕ} (M : Net n) : Prop := M.Valid ∧ ∀ v, deg (M.edge v) ≤ 2

/-- The induced undirected graph on S is connected even after deletion of
any one vertex. Only sets of at least three vertices matter for nontrivial blocks. -/
def Net.LevelOne {n : ℕ} (M : Net n) : Prop :=
  (∀ v w, M.edge v w → 1 < deg (M.edge · v) → deg (M.edge · w) ≤ 1) ∧
  ∀ S : Finset (Fin M.size), 3 ≤ S.card →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, v ≠ u → w ≠ u →
      Reach (fun a b => a ∈ S ∧ b ∈ S ∧ a ≠ u ∧ b ≠ u ∧ (M.edge a b ∨ M.edge b a)) v w) →
    ∀ v ∈ S, ∀ w ∈ S, 1 < deg (M.edge · v) → 1 < deg (M.edge · w) → v = w

/-- Witnesses of isomorphism lift the given taxon permutation to vertices. -/
def Lift {n : ℕ} (M N : Net n) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin M.size ≃ Fin N.size, f M.root = N.root ∧
    (∀ x, f (M.leaf x) = N.leaf (p x)) ∧ (∀ u v, M.edge u v ↔ N.edge (f u) (f v))

abbrev Edges (k : ℕ) := Fin k → Fin k → Prop

/-- Suppress a unary internal vertex. Boolean incidence automatically
coalesces the shortcut with an already present parallel arc. -/
def suppress {k : ℕ} (E F : Edges k) : Prop :=
  ∃ p v q, p ≠ v ∧ v ≠ q ∧ p ≠ q ∧
    (∀ u, E u v ↔ u = p) ∧ (∀ w, E v w ↔ w = q) ∧
    (∀ a b, F a b ↔ a ≠ v ∧ b ≠ v ∧ (E a b ∨ (a = p ∧ b = q)))

def rootOfPair {n : ℕ} (M : Net n) (x y : Fin n) (s : Fin M.size) : Prop :=
  dominates M s (M.leaf x) ∧ dominates M s (M.leaf y) ∧
  ∀ a, dominates M a (M.leaf x) → dominates M a (M.leaf y) → Reach M.edge a s

def retained {n : ℕ} (M : Net n) (x y : Fin n) (s : Fin M.size) : Edges M.size :=
  fun a b => Reach M.edge s a ∧ M.edge a b ∧
    (Reach M.edge b (M.leaf x) ∨ Reach M.edge b (M.leaf y))

def isFork {k : ℕ} (E : Edges k) (s x y : Fin k) : Prop :=
  s ≠ x ∧ s ≠ y ∧ x ≠ y ∧ ∀ a b, E a b ↔ a = s ∧ (b = x ∨ b = y)

def isGall {k : ℕ} (E : Edges k) (s x y : Fin k) : Prop :=
  ∃ t h, [s,t,h,x,y].Nodup ∧ ∀ a b, E a b ↔
    (a = s ∧ (b = t ∨ b = h)) ∨ (a = t ∧ (b = x ∨ b = h)) ∨ (a = h ∧ b = y)

def Net.Displays {n : ℕ} (M : Net n) (B : Data n) : Prop :=
  ∀ x y, (B.tree x y ∨ B.ret x y) → ∃ s F, rootOfPair M x y s ∧
    Reach suppress (retained M x y s) F ∧
    (B.tree x y → isFork F s (M.leaf x) (M.leaf y)) ∧
    (B.ret x y → isGall F s (M.leaf x) (M.leaf y))

def Compatible {n : ℕ} (B : Data n) : Prop := ∃ M : Net n, M.Binary ∧ M.Displays B
def BinaryDisplay {n : ℕ} (B : Data n) (M : Net n) : Prop :=
  M.Binary ∧ M.LevelOne ∧ M.Displays B

def preserves {n : ℕ} (B : Data n) (p : Equiv.Perm (Fin n)) : Prop :=
  (∀ x y, B.tree x y ↔ B.tree (p x) (p y)) ∧
  (∀ x y, B.ret x y ↔ B.ret (p x) (p y))

noncomputable def groupSize {n : ℕ} (B : Data n) : ℕ :=
  by classical exact (Finset.univ.filter (preserves B)).card

noncomputable def orbitSize {n : ℕ} (B : Data n) (M : Net n) : ℕ :=
  by classical exact groupSize B / (Finset.univ.filter
    (fun p : Equiv.Perm (Fin n) => preserves B p ∧ Lift M M p)).card

end CanonicalBinet

namespace CanonicalBinetChallenge
open CanonicalBinet

/-- Theorem 1, its natural display conclusion for every compatible input. -/
theorem canonical_display (n : ℕ) (hn : 2 ≤ n) :
    ∃ F : Data n → Net n, ∀ B, B.Thin → Compatible B →
      (F B).Valid ∧ (F B).LevelOne ∧ (F B).Displays B ∧
      ∀ p : Equiv.Perm (Fin n), Lift (F B) (F (B.map p)) p := by
  sorry

/-- Theorem 3. All elements of the prescribed subgroup lift precisely when
the subgroup has power-of-two order. -/
theorem binary_symmetries {n : ℕ} (hn : 2 ≤ n) (B : Data n)
    (thin : B.Thin) (compatible : Compatible B) (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : ∀ p ∈ H, preserves B p) :
    (∃ M : Net n, BinaryDisplay B M ∧ ∀ p ∈ H, Lift M M p) ↔
      ∃ a : ℕ, Nat.card H = 2 ^ a := by
  sorry

/-- Corollary 4. The minimum orbit size is the odd part of the group order. -/
theorem least_orbit {n : ℕ} (hn : 2 ≤ n) (B : Data n)
    (thin : B.Thin) (compatible : Compatible B) :
    ∃ d a : ℕ, Odd d ∧ groupSize B = d * 2 ^ a ∧
      (∃ M, BinaryDisplay B M ∧ orbitSize B M = d) ∧
      ∀ M, BinaryDisplay B M → d ∣ orbitSize B M := by
  sorry

end CanonicalBinetChallenge
