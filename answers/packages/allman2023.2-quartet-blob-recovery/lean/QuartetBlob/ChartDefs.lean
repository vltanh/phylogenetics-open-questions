module

public import QuartetBlob.PolygonDefs

set_option autoImplicit false

@[expose] public section

namespace QuartetBlob

variable {n : ℕ}

open Finset

abbrev Entry := Drawing × ℕ

def merge (a b : ℕ) (L R : Entry) : Entry :=
  (insert (a,b) (L.1 ∪ R.1),L.2 + R.2)

def single (a b : ℕ) : Entry := ({(a,b)},1)

variable [NeZero n]

def possible (n : ℕ) [NeZero n] (t : ℕ) (x : Gap n) :=
  ∃ w : Switch, pos n (lift w t) = x

noncomputable def wall (n : ℕ) [NeZero n] (a b : ℕ) : Support n := by
  classical
  exact univ.filter fun e => nontrivial e ∧ ∀ x, x = e.1 ∨ x = e.2 →
    possible n a x ∨ possible n b x

noncomputable def mask (n : ℕ) [NeZero n] (a b : ℕ) (P : Entry) :=
  imageSet n P.1 ∩ wall n a b

def Accept (cap a b : ℕ) (T : Support n) (P : Entry) :=
  Region cap a b P.1 P.2 ∧ imageSet n P.1 ⊆ T

def Better (n : ℕ) [NeZero n] (U V : Entry) :=
  (imageSet n V.1).card ≤ (imageSet n U.1).card ∧
  ((imageSet n U.1).card = (imageSet n V.1).card → U.2 ≤ V.2)

def Replaces (n : ℕ) [NeZero n] (a b : ℕ) (U V : Entry) :=
  mask n a b U = mask n a b V ∧ Better n U V

def Visible (n : ℕ) [NeZero n] (p : ℕ → Prop) (e : Key n) :=
  ∀ x, x = e.1 ∨ x = e.2 → ∃ t, p t ∧ possible n t x

noncomputable def shared (n : ℕ) [NeZero n] (a c b : ℕ) (L R : Entry) :=
  imageSet n {(a,b)} ∪ mask n a c L ∪ mask n c b R

noncomputable def best (n : ℕ) [NeZero n] (B : Finset Entry) :=
  Classical.epsilon (fun p => p ∈ B ∧ ∀ q ∈ B, Better n p q)

noncomputable def keep (n : ℕ) [NeZero n] (a b : ℕ) (B : Finset Entry) : Finset Entry :=
  (B.image (mask n a b)).image fun H => best n (B.filter (fun p => mask n a b p = H))

abbrev Chart := ℕ → ℕ → Finset Entry

noncomputable def pool (cap a b : ℕ) (C : Chart) : Finset Entry := by
  classical
  exact (if Border a b then {single a b} else ∅) ∪
    (if Legal cap a b then
      ((range b).filter (a < ·)).biUnion fun c =>
        (C a c ×ˢ C c b).image (fun p => merge a b p.1 p.2)
    else ∅)

noncomputable def chart (cap : ℕ) (T : Support n) : ℕ → Chart
  | 0 => fun _ _ => ∅
  | fuel+1 => fun a b =>
    keep n a b ((pool cap a b (chart cap T fuel)).filter (fun p => imageSet n p.1 ⊆ T))

noncomputable def finalists (T : Support n) : Finset Entry :=
  (({2*n-2,2*n-1} : Finset ℕ).biUnion fun cap => chart cap T cap 0 cap).filter
    (fun p => (imageSet n p.1).card = T.card)

def Realizes (q : Oracle (Gap n)) (P : Entry) :=
  Polygon n P.1 P.2 ∧ ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (fromChoices P.1 a b c d ↔ q a b c d)

def ValidRows (q : Oracle (Gap n)) (s : Support n) :=
  ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (displayed s a b c d ↔ q a b c d)

noncomputable def recover (q : Oracle (Gap n)) : Option Entry := by
  classical
  let B := finalists (fingerprintRead q)
  exact if ValidRows q (fingerprintRead q) ∧ B.Nonempty then some (best n B) else none

variable {X : Type}

def Numbered (q : Oracle X) (index : Gap n ≃ X) : Oracle (Gap n) :=
  fun a b c d => q (index a) (index b) (index c) (index d)

def Layout (q : Oracle X) (index : Gap n ≃ X) (P : Entry) :=
  Polygon n P.1 P.2 ∧ ∀ a b c d, Spaced a b c d →
    ((∃ w, copyQuartet P.1 w a b c d) ↔ q (index a) (index b) (index c) (index d))

def Compatible (q : Oracle X) (index : Gap n ≃ X) :=
  ∀ a c, neighbors q (index a) (index c) ↔ Near a c

end QuartetBlob
