module

public import ExplicitCover.Cherries
public import ExplicitCover.Color

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {T U V W : Tree} {p q : Pick} {A X Y : Finset ℕ} {x y z : ℕ}
    {S L R : List Pick} {b d : Bool}
variable {B : Finset ℕ} {i h : ℕ} {E : List Pick}

lemma bit_nd (h : x ≠ y) : (bitCherry x y).labels.Nodup := by simp [bitCherry,labels,h]

lemma comb_form (E : List Pick) (i : ℕ) :
    (combFrom E i).labels.Nodup ∧ (combFrom E i).leaves.card = 2 * E.length + 1 ∧
    0 ∈ (combFrom E i).leaves ∧
    ∀ x, x ∈ (combFrom E i).leaves ↔ x = 0 ∨ 2*i < x ∧ x ≤ 2*(i + E.length) := by
  induction E generalizing i with
  | nil => simp [combFrom,labels]
  | cons q E ih =>
    obtain ⟨n,c,_,f⟩ := ih (i+1)
    let t := bitCherry (2*i+1) (2*i+2)
    have d : Disjoint t.leaves (combFrom E (i+1)).leaves := by
      rw [Finset.disjoint_left]
      intro x hx
      simp [t,bitCherry] at hx
      rw [f]
      omega
    rw [combFrom]
    change (fork t _).labels.Nodup ∧ _
    refine ⟨nodup.mpr ⟨bit_nd (by omega),n,d⟩,?_,?_,?_⟩
    · change (fork t (combFrom E (i+1))).leaves.card = _
      rw [fork_leaves,card_union_of_disjoint d,c]
      have cnt := List.toFinset_card_of_nodup (bit_nd (x := 2*i+1) (y := 2*i+2) (by omega))
      change t.leaves.card = t.labels.length at cnt
      rw [cnt]
      simp [t,bitCherry,labels]
      omega
    · simp [f]
    intro x
    simp [f]
    omega

lemma comb_pair (E : List Pick) (i : ℕ) (a : 0 ∈ A) (b : 0 ∈ B) (s t : Bool) :
    Opposed ((combFrom E i).profile A s) ((combFrom E i).profile B t) ↔
    ∃ j : ℕ, i ≤ j ∧ j < i+E.length ∧ opposite (2*j+1) (2*j+2) A B := by
  induction E generalizing i s t with
  | nil => simp [combFrom,Opposed,profile,profileFrom]; omega
  | cons q E ih =>
    let c := bitCherry (2*i+1) (2*i+2)
    let v := combFrom E (i+1)
    have m : 0 ∈ v.leaves := (comb_form E (i+1)).2.2.1
    change Opposed ((fork c v).profile A s) ((fork c v).profile B t) ↔ _
    rw [fork_right_profile (occupied _ a m),fork_right_profile (occupied _ b m),
      glue_rule,bit_opposite,ih]
    rw [List.length_cons]
    constructor
    · rintro (e|⟨j,l,r,w⟩)
      · exact ⟨i,le_rfl,by omega,e⟩
      exact ⟨j,by omega,by omega,w⟩
    rintro ⟨j,l,r,w⟩
    rcases eq_or_lt_of_le l with rfl|h
    · exact .inl w
    exact .inr ⟨j,h,by omega,w⟩

lemma perfect_form (h i : ℕ) :
    (perfectFrom h i).labels.Nodup ∧ (perfectFrom h i).leaves.card = 4 * 2^h ∧
    ∀ x, x ∈ (perfectFrom h i).leaves ↔ 4*i ≤ x ∧ x < 4*(i + 2^h) := by
  induction h generalizing i with
  | zero =>
    refine ⟨by simp [perfectFrom,labels],?_,?_⟩
    · rw [leaves,List.toFinset_card_of_nodup (by simp [perfectFrom,labels])]
      simp [perfectFrom,labels]
    intro x
    simp [perfectFrom]
    omega
  | succ h ih =>
    obtain ⟨a,l,p⟩ := ih i
    obtain ⟨b,r,q⟩ := ih (i+2^h)
    have d : Disjoint (perfectFrom h i).leaves (perfectFrom h (i + 2^h)).leaves := by
      rw [Finset.disjoint_left]
      intro x
      rw [p,q]
      omega
    rw [perfectFrom,Tree.nodup,fork_leaves,card_union_of_disjoint d,l,r,pow_succ]
    refine ⟨⟨a,b,d⟩,by omega,fun x => ?_⟩
    rw [mem_union,p,q]
    omega

def Anchored (i n : ℕ) (A : Finset ℕ) := ∀ j, i ≤ j → j < i + n → 4*j ∈ A

lemma anchored_hit (h i : ℕ) (a : Anchored i (2^h) A) : ¬EmptyAt (perfectFrom h i) A := by
  have t : 0 < 2^h := by positivity
  apply occupied (4*i) (a i le_rfl (by omega))
  rw [(perfect_form h i).2.2]
  omega

lemma perfect_pair (h i : ℕ) (a : Anchored i (2^h) A) (b : Anchored i (2^h) B) (s t : Bool) :
    Opposed ((perfectFrom h i).profile A s) ((perfectFrom h i).profile B t) ↔
    ∃ j : ℕ, i ≤ j ∧ j < i+2^h ∧ opposite (4*j+2) (4*j+3) A B := by
  induction h generalizing i s t with
  | zero =>
    let l := bitCherry (4*i) (4*i+1)
    let r := bitCherry (4*i+2) (4*i+3)
    have m : 4*i ∈ l.leaves := by simp [l,bitCherry]
    have u := a i le_rfl (by omega)
    have v := b i le_rfl (by omega)
    change Opposed ((fork l r).profile A s) ((fork l r).profile B t) ↔ _
    rw [fork_left_profile (occupied _ u m),fork_left_profile (occupied _ v m),glue_rule,bit_opposite]
    have clear : ¬Opposed (l.profile A (nextMode r A s)) (l.profile B (nextMode r B t)) := by
      have top (X : Finset ℕ) (k : 4*i ∈ X) (d : Bool) :
          Extends (fun _ => false) (l.profile X d) := by
        have w : ¬EmptyAt (tip (4*i)) X := occupied _ k (by simp)
        by_cases n : EmptyAt (tip (4*i+1)) X
        · exact (extends_left w n).mpr ⟨fun _ => rfl,by simp [Extends,profile,profileFrom]⟩
        exact (extends_both w n).mpr (by simp [Extends,profile,profileFrom])
      exact agree (top _ u _) (top _ v _)
    rw [or_iff_right clear]
    constructor
    · exact fun k => ⟨i,le_rfl,by omega,k⟩
    rintro ⟨j,e,f,z⟩
    obtain rfl : i = j := by omega
    exact z
  | succ h ih =>
    rw [pow_succ] at a b
    have left {X : Finset ℕ} (k : Anchored i (2^h*2) X) : Anchored i (2^h) X :=
      fun j l r => k j l (by omega)
    have right {X : Finset ℕ} (k : Anchored i (2^h*2) X) : Anchored (i+2^h) (2^h) X :=
      fun j l r => k j (by omega) (by omega)
    have la := anchored_hit _ _ (left a)
    have lb := anchored_hit _ _ (left b)
    have ra := anchored_hit _ _ (right a)
    have rb := anchored_hit _ _ (right b)
    rw [perfectFrom,fork_right_profile ra,fork_right_profile rb,glue_rule,
      localReq,localReq,ite_eq_right la,ite_eq_right lb,ih _ (left a) (left b),ih _ (right a) (right b),
      pow_succ]
    constructor
    · rintro (⟨j,l,r,k⟩|⟨j,l,r,k⟩) <;> exact ⟨j,by omega,by omega,k⟩
    rintro ⟨j,l,r,k⟩
    rcases lt_or_ge j (i+2^h) with u|u
    · exact .inl ⟨j,l,u,k⟩
    exact .inr ⟨j,u,by omega,k⟩

end ExplicitCover
