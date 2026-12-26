import Std
import Std.Tactic

/-! Label n-1 is the outgroup. A nontrivial split is represented by the binary mask of
the side away from the outgroup. A tree is its family of mutually compatible splits. -/
namespace LargeMinimalQuartets

structure Quartet where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def validQuartet (n : Nat) (q : Quartet) : Bool :=
  [q.a, q.b, q.c, q.d].all (· < n) && decide [q.a, q.b, q.c, q.d].Nodup

def sides (n : Nat) : List Nat := (List.range (2^(n-1))).filter fun c =>
  let size := ((List.range n).filter c.testBit).length
  2 ≤ size && size + 2 ≤ n

def compatible (a b : Nat) : Bool :=
  (a &&& b) == 0 || (a &&& b) == a || (a &&& b) == b

def separates (s : Nat) (q : Quartet) : Bool :=
  (s.testBit q.a == s.testBit q.b) && (s.testBit q.a != s.testBit q.c) &&
  (s.testBit q.c == s.testBit q.d)

abbrev Family := Nat → Prop

def IsTree (n : Nat) (T : Family) : Prop :=
  (∀ c, T c → c ∈ sides n) ∧ (∀ c, T c → ∀ d, T d → compatible c d = true)

def Displays (T : Family) (q : Quartet) : Prop := ∃ c, T c ∧ separates c q = true

def OfList (A : List Nat) : Family := fun c => c ∈ A

/-- A unique displaying tree even when unresolved alternatives are admitted. The deletion
witnesses in the finite constructions below are binary. -/
def MinimalDefinitive (n : Nat) (Q : List Quartet) (T : Family) : Prop :=
  Q.Nodup ∧ (∀ q ∈ Q, validQuartet n q = true) ∧ IsTree n T ∧
  (∀ q ∈ Q, Displays T q) ∧
  (∀ U, IsTree n U → (∀ q ∈ Q, Displays U q) → ∀ c, U c ↔ T c) ∧
  (∀ q ∈ Q, ∃ U, IsTree n U ∧ ¬ Displays U q ∧ ∀ p ∈ Q, p ≠ q → Displays U p)

def options (n : Nat) (q : Quartet) : List Nat := (sides n).filter (fun c => separates c q)

/-- At each step select a separator compatible with all previous selections. -/
def forces (target : List Nat) : List (List Nat) → List Nat → Bool
  | [], used => target.all (fun c => used.contains c)
  | choices :: rest, used => choices.all fun c =>
    !used.all (compatible c) || forces target rest (c :: used)

theorem forces_sound {T : Family} (hc : ∀ c, T c → ∀ d, T d → compatible c d = true)
    {target : List Nat} {rows : List (List Nat)} {used : List Nat}
    (h : forces target rows used = true) (hr : ∀ r ∈ rows, ∃ c ∈ r, T c)
    (hu : ∀ c ∈ used, T c) : ∀ c ∈ target, T c := by
  induction rows generalizing used with
  | nil =>
    intro c hc
    exact hu c (List.contains_iff_mem.mp (List.all_eq_true.mp h c hc))
  | cons row rows ih =>
    obtain ⟨c, hcRow, hcT⟩ := hr row (by simp)
    have fits : used.all (compatible c) = true :=
      List.all_eq_true.mpr (fun d hd => hc c hcT d (hu d hd))
    have next := List.all_eq_true.mp h c hcRow
    simp [fits] at next
    apply ih next (fun r h => hr r (by simp [h]))
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hcT
    · exact hu d hd

def maximal (n : Nat) (target : List Nat) : Bool := (sides n).all fun c =>
  !target.all (compatible c) || target.contains c

theorem unique_of_forces {n : Nat} {Q : List Quartet} {target : List Nat}
    (hf : forces target (Q.map (options n)) [] = true) (hm : maximal n target = true)
    {T : Family} (hT : IsTree n T) (hQ : ∀ q ∈ Q, Displays T q) :
    ∀ c, T c ↔ OfList target c := by
  have sub : ∀ c ∈ target, T c := by
    apply forces_sound hT.2 hf _ (by simp)
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨c,hc,hs⟩ := hQ q hq
    exact ⟨c, List.mem_filter.mpr ⟨hT.1 c hc, hs⟩, hc⟩
  intro c
  refine ⟨fun h => ?_, sub c⟩
  have fits : target.all (compatible c) = true :=
    List.all_eq_true.mpr (fun d hd => hT.2 c h d (sub d hd))
  have z := List.all_eq_true.mp hm c (hT.1 c h)
  simpa [fits, OfList] using z

def treeCheck (n : Nat) (A : List Nat) : Bool :=
  A.all (fun c => (sides n).contains c && A.all (compatible c))

theorem treeCheck_sound {n : Nat} {A : List Nat} (h : treeCheck n A = true) :
    IsTree n (OfList A) := by
  simp only [treeCheck, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩

def displayed (A : List Nat) (q : Quartet) : Bool := A.any (fun c => separates c q)

theorem displayed_iff {A : List Nat} {q : Quartet} :
    displayed A q = true ↔ Displays (OfList A) q := List.any_eq_true

def hasPrivate (n : Nat) (Q : List Quartet) (W : List (List Nat)) (q : Quartet) : Bool :=
  W.any fun A => treeCheck n A && !displayed A q &&
    Q.all (fun p => p == q || displayed A p)

def certificate (n : Nat) (Q : List Quartet) (target : List Nat) (W : List (List Nat)) : Bool :=
  decide Q.Nodup && Q.all (validQuartet n) && treeCheck n target && Q.all (displayed target) &&
    forces target (Q.map (options n)) [] && maximal n target && Q.all (hasPrivate n Q W)

theorem certificate_sound {n : Nat} {Q : List Quartet} {target : List Nat} {W : List (List Nat)}
    (h : certificate n Q target W = true) : MinimalDefinitive n Q (OfList target) := by
  simp only [certificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hn,hvalid⟩,ht⟩,hd⟩,hf⟩,hm⟩,hw⟩ := h
  refine ⟨hn, hvalid, treeCheck_sound ht, (fun q hq => displayed_iff.mp (hd q hq)),
    (fun _ hT hQ => unique_of_forces hf hm hT hQ), ?_⟩
  intro q hq
  obtain ⟨A,_,hA⟩ := List.any_eq_true.mp (hw q hq)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hA
  refine ⟨OfList A, treeCheck_sound hA.1.1, ?_, ?_⟩
  · intro hd
    have z := displayed_iff.mpr hd
    simp [hA.1.2] at z
  · intro p hp hne
    exact displayed_iff.mp (by simpa [hne] using hA.2 p hp)

def q7 : List Quartet := [
  ⟨0, 5, 2, 3⟩, ⟨1, 4, 2, 3⟩, ⟨0, 6, 1, 2⟩, ⟨3, 5, 4, 6⟩, ⟨0, 5, 1, 2⟩, ⟨0, 6, 1, 4⟩, ⟨0, 5, 1, 4⟩]

def t7 : List Nat := [18, 22, 33, 41]

def w7 : List (List Nat) := [
  [9, 18, 22, 41],
  [20, 22, 33, 41],
  [18, 33, 41, 59],
  [18, 22, 33, 55],
  [12, 18, 44, 62],
  [12, 14, 33, 47],
  [12, 14, 46, 62]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sharp7 : MinimalDefinitive 7 q7 (OfList t7) ∧ q7.length = 7 :=
  ⟨certificate_sound (W := w7) (by decide), rfl⟩

def q8 : List Quartet := [
  ⟨0, 5, 2, 3⟩, ⟨1, 7, 4, 6⟩, ⟨1, 4, 2, 3⟩, ⟨0, 3, 4, 6⟩, ⟨2, 7, 5, 6⟩, ⟨0, 5, 4, 6⟩, ⟨1, 7, 2, 3⟩, ⟨0, 3, 1, 4⟩, ⟨0, 5, 1, 4⟩, ⟨0, 3, 1, 7⟩, ⟨0, 5, 1, 7⟩]

def t8 : List Nat := [33, 41, 105, 109, 125]

def w8 : List (List Nat) := [
  [9, 41, 105, 109, 125],
  [18, 33, 41, 105, 109],
  [20, 33, 41, 105, 125],
  [33, 72, 105, 109, 125],
  [33, 41, 68, 109, 125],
  [12, 13, 96, 109, 125],
  [33, 41, 80, 82, 123],
  [12, 33, 80, 113, 125],
  [12, 13, 80, 112, 125],
  [12, 33, 80, 82, 115],
  [12, 13, 80, 82, 114]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sharp8 : MinimalDefinitive 8 q8 (OfList t8) ∧ q8.length = 11 :=
  ⟨certificate_sound (W := w8) (by decide), rfl⟩

end LargeMinimalQuartets
