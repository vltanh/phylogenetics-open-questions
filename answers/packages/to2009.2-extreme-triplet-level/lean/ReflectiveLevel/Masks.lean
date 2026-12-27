module

public import ReflectiveLevel.Rank

set_option autoImplicit false

@[expose] public section

namespace ReflectiveLevel

open Finset Relation

namespace Gap

abbrev Taxon := Fin 5
abbrev Key := Taxon × Taxon × Taxon

def key (r : Fin 10) : Key := GapKeys[r.val]'(show r.val < 10 from r.isLt)
def mask (r : Fin 10) : ℕ := GapMasks[r.val]'(show r.val < 10 from r.isLt)

def admits (k : Key) (m : ℕ) (a b c : Taxon) : Bool :=
  let i := k.1
  let j := k.2.1
  let l := k.2.2
  decide ((((a = i ∧ b = j ∨ a = j ∧ b = i) ∧ c = l ∧ m % 2 = 1) ∨
     ((a = i ∧ b = l ∨ a = l ∧ b = i) ∧ c = j ∧ m / 2 % 2 = 1) ∨
     ((a = j ∧ b = l ∨ a = l ∧ b = j) ∧ c = i ∧ m / 4 % 2 = 1)))

def accepted (a b c : Taxon) : Bool := decide (∃ r, admits (key r) (mask r) a b c = true)

lemma mask_iff (a b c : Taxon) : Gap a b c ↔ accepted a b c = true := by
  simp only [accepted,decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,l,n,m,k,h,t⟩
    obtain ⟨hn,kn⟩ := List.getElem?_eq_some_iff.mp k
    obtain ⟨hn',mn⟩ := List.getElem?_eq_some_iff.mp h
    let r : Fin 10 := ⟨n,hn⟩
    have eq : key r = (i,j,l) := kn
    have eq' : mask r = m := mn
    refine ⟨r,?_⟩
    rw [eq,eq']
    exact decide_eq_true t
  rintro ⟨r,h⟩
  refine ⟨(key r).1,(key r).2.1,(key r).2.2,r.val,mask r,
    List.getElem?_eq_getElem r.isLt,List.getElem?_eq_getElem r.isLt,?_⟩
  exact of_decide_eq_true h

instance (a b c : Taxon) : Decidable (Gap a b c) :=
  decidable_of_iff _ (mask_iff a b c).symm

lemma swap {a b c : Taxon} (h : Gap a b c) : Gap b a c := by
  have t : ∀ a b c, Gap a b c → Gap b a c := by decide +kernel
  exact t _ _ _ h

set_option maxRecDepth 4096 in
lemma trivial : SNTrivial Gap := by
  have chain : ∀ a b c : Taxon, a ≠ b →
      c = a ∨ c = b ∨ (Gap a c b ∨ Gap b c a) ∨
      ∃ d, (Gap a d b ∨ Gap b d a) ∧ (Gap d c b ∨ Gap b c d) := by decide +kernel
  intro A sn
  by_cases small : A.card ≤ 1
  · exact .inl small
  right
  rw [card_le_one_iff] at small
  push Not at small
  obtain ⟨a,b,ha,hb,ne⟩ := small
  have closed {i j l} (pi : i ∈ A) (pj : j ∈ A) (h : Gap i l j ∨ Gap j l i) : l ∈ A := by
    by_contra no
    exact h.elim (sn _ _ _ pi pj no).1 (sn _ _ _ pi pj no).2
  apply (card_eq_iff_eq_univ A).mpr
  ext c
  refine ⟨fun _ => mem_univ _,fun _ => ?_⟩
  rcases chain a b c ne with rfl|rfl|h|⟨d,h,t⟩
  · exact ha
  · exact hb
  · exact closed ha hb h
  exact closed (closed ha hb h) hb t

lemma full : Gap 0 1 4 ∧ Gap 0 4 1 ∧ Gap 1 4 0 := by decide +kernel

end Gap

end ReflectiveLevel
