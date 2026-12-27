module

public import VoteFamily
public import AnchorTrees

@[expose] public section

namespace QuartetSharp

open Finset

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

abbrev Support (A B : Type*) := {s : Finset (A ⊕ B) // s.card=2}

/-- The two anchor taxa are implicit and common to every support. -/
def requestSupport : Request A B → Support A B
  | .inl (a,b) => ⟨{.inl a,.inr b}, Finset.card_pair (by simp)⟩
  | .inr (.inl ⟨(a,b),h⟩) => ⟨{.inl a,.inl b},Finset.card_pair (by simpa using h)⟩
  | .inr (.inr ⟨(a,b),h⟩) => ⟨{.inr a,.inr b},Finset.card_pair (by simpa using h)⟩

theorem all_supports : Function.Surjective (@requestSupport A B _ _) := by
  rintro ⟨s,hs⟩
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp hs
  rcases a with a | a <;> rcases b with b | b
  · exact ⟨.inr (.inl ⟨(a,b), by simpa using ne⟩),rfl⟩
  · exact ⟨.inl (a,b),rfl⟩
  · exact ⟨.inl (b,a), Subtype.ext (Finset.pair_comm _ _)⟩
  · exact ⟨.inr (.inr ⟨(a,b),by simpa using ne⟩),rfl⟩

def isTie : Request A B → Bool
  | .inl _ => true
  | .inr _ => false

/-- At any fixed support only the tie or only strict resolutions occur.
Consequently the minimum of the local three weights is zero. -/
theorem normalized (s : Support A B) :
    ∃ missing : Bool, ∀ q : Request A B, requestSupport q = s → isTie q ≠ missing := by
  by_cases mixed : (∃ a : A, Sum.inl a ∈ s.val) ∧ ∃ b : B, Sum.inr b ∈ s.val
  · refine ⟨false,?_⟩
    rintro (⟨a,b⟩ | (⟨⟨a,b⟩,h⟩ | ⟨⟨a,b⟩,h⟩)) eq
    · simp [isTie]
    · rw [← eq] at mixed
      simpa [requestSupport] using mixed.2
    · rw [← eq] at mixed
      simpa [requestSupport] using mixed.1
  · refine ⟨true,?_⟩
    rintro (⟨a,b⟩ | (p | p)) eq
    · exfalso
      apply mixed
      rw [← eq]
      exact ⟨⟨a,by simp [requestSupport]⟩,⟨b,by simp [requestSupport]⟩⟩
    · simp [isTie]
    · simp [isTie]

def validTree [Fintype A] [Fintype B] (t : Binary (Option (A ⊕ B))) : Prop :=
  t.leaves.Perm (none :: ((univ : Finset (A ⊕ B)).toList.map some))

def treeAccepts (t : Binary (Option (A ⊕ B))) : Request A B → Prop
  | .inl (a,b) => treeQuartet (.inl a) (.inr b) t = .tied
  | .inr (.inl p) => treeQuartet (.inl p.val.1) (.inl p.val.2) t = .before
  | .inr (.inr p) => treeQuartet (.inr p.val.1) (.inr p.val.2) t = .before

instance (t : Binary (Option (A ⊕ B))) (q : Request A B) : Decidable (treeAccepts t q) := by
  rcases q with ⟨a,b⟩ | (p | p) <;> simp only [treeAccepts] <;> infer_instance

def actualScore [Fintype A] [Fintype B] (t : Binary (Option (A ⊕ B))) : ℤ :=
  ∑ q : Request A B, mark (treeAccepts t q)

theorem decode_tree {t : Binary (Option (A ⊕ B))} {s : Spine (A ⊕ B)} (focus : Focus t s)
    (q : Request A B) :
    treeAccepts t q ↔ accepts (fun a => position s (.inl a)) (fun b => position s (.inr b)) q := by
  rcases q with ⟨a,b⟩ | (p | p)
  · simp only [treeAccepts,tree_reads_position focus,accepts,relative]
    split_ifs <;> simp_all [Fin.ext_iff]
  · simp only [treeAccepts,tree_reads_position focus,accepts,relative,Fin.lt_def]
    split_ifs <;> simp_all
  · simp only [treeAccepts,tree_reads_position focus,accepts,relative,Fin.lt_def]
    split_ifs <;> simp_all

theorem actual_score_eq [Fintype A] [Fintype B] {t : Binary (Option (A ⊕ B))}
    {s : Spine (A ⊕ B)} (focus : Focus t s) : actualScore t =
    agreementScore (fun a => position s (.inl a)) (fun b => position s (.inr b)) := by
  rw [actualScore,←score_requests]
  apply Finset.sum_congr rfl
  intro q _
  simp only [mark,decode_tree focus q]

theorem valid_focus [Fintype A] [Fintype B] {t : Binary (Option (A ⊕ B))}
    (h : validTree t) : ∃ s, Focus t s := by
  exact focus_of_permutation _ _ h

theorem no_tree_exceeds {r : ℕ} (t : Binary (Option (Fin r ⊕ Fin r))) (h : validTree t) :
    actualScore t ≤ (r:ℤ)^2 := by
  obtain ⟨s,hs⟩ := valid_focus h
  rw [actual_score_eq hs]
  exact balanced_agreement _ _

theorem optimal_tree (r : ℕ) (positive : 0 < r) :
    ∃ t : Binary (Option (Fin r ⊕ Fin r)), validTree t ∧ actualScore t = (r:ℤ)^2 := by
  let u := (univ : Finset (Fin r ⊕ Fin r)).toList
  have non : u ≠ [] := by
    have mem : Sum.inl (⟨0,positive⟩ : Fin r) ∈ u := by simp [u]
    intro empty
    simp [empty] at mem
  obtain ⟨b,hb⟩ := branch_with_leaves u non
  let t := Binary.fork (.leaf none) (b.map some)
  have valid : validTree t := by
    change (Binary.leaves t).Perm _
    simp [t,Binary.leaves,Binary.map_leaves,hb,u]
  have focus : Focus t (.node b .target) := Focus.right b Focus.target
  have allZero (v : Fin r ⊕ Fin r) : position (.node b .target) v = 0 := by
    apply Fin.ext
    simp [position,depth,hb,u]
  refine ⟨t,valid,?_⟩
  rw [actual_score_eq focus]
  simp_rw [allZero]
  have eq := agreement_identity (fun _ : Fin r => (0 : Fin (height (.node b .target)+1)))
    (fun _ : Fin r => (0 : Fin (height (.node b .target)+1)))
  simp only [Fintype.card_fin,sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,Finset.sum_const_zero,sub_zero] at eq
  linarith

/-- The sharp normalized family with actual binary trees and actual unit-vote scores. -/
theorem sharp_family (j : ℕ) (positive : 1 ≤ j) :
    let r := 3*j
    let k := 2*j+1
    let mass := Fintype.card (Request (Fin r) (Fin r))
    let supports := Fintype.card (Support (Fin r) (Fin r))
    mass = 27*j^2-6*j ∧ supports = 18*j^2-3*j ∧ k^2 ≤ mass ∧
    (∀ s : Support (Fin r) (Fin r), ∃ missing : Bool, ∀ q, requestSupport q = s →
      isTie q ≠ missing) ∧
    Function.Surjective (@requestSupport (Fin r) (Fin r) _ _) ∧
    (∀ t : Binary (Option (Fin r ⊕ Fin r)), validTree t →
      actualScore t ≤ (r:ℤ)^2 ∧ 3*actualScore t < (mass:ℤ)+3*k) ∧
    (∃ t : Binary (Option (Fin r ⊕ Fin r)), validTree t ∧ actualScore t = (r:ℤ)^2) := by
  dsimp only
  let r := 3*j
  have ar := quadratic_no j positive
  dsimp only at ar
  have hmass : Fintype.card (Request (Fin r) (Fin r)) = r*r + 4*r.choose 2 := by
    rw [request_card]
    simp only [Fintype.card_fin]
    have h := twice_choose_two r
    omega
  have hsup : Fintype.card (Support (Fin r) (Fin r)) = (2*r).choose 2 := by
    rw [show Fintype.card (Support (Fin r) (Fin r)) =
      (Fintype.card (Fin r ⊕ Fin r)).choose 2 from Fintype.card_finset_len 2]
    simp [two_mul]
  change Fintype.card (Request (Fin r) (Fin r)) = _ ∧ _
  refine ⟨hmass.trans ar.2.1,hsup.trans ar.2.2.1,?_,normalized,all_supports,?_,
    optimal_tree r (by dsimp [r]; omega)⟩
  · change (2*j+1)^2 ≤ Fintype.card (Request (Fin r) (Fin r))
    rw [hmass]
    exact ar.2.2.2
  · intro t ht
    have ub := no_tree_exceeds t ht
    refine ⟨ub,?_⟩
    have natNo : 3*r^2 < Fintype.card (Request (Fin r) (Fin r)) + 3*(2*j+1) := by
      simpa only [hmass] using ar.1
    have no : (3:ℤ)*(r:ℤ)^2 < Fintype.card (Request (Fin r) (Fin r)) + 3*(2*(j:ℤ)+1) := by
      exact_mod_cast natNo
    push_cast
    linarith

end QuartetSharp
