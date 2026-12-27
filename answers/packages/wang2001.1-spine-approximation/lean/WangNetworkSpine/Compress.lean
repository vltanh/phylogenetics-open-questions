module

public import WangNetworkSpine.Components
public import WangNetworkSpine.Common

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m : ℕ} {M : Matrix n m} {parts : Finset (Sites m)}
  {C D R : Sites m} {x y a b z : Fin m} {i j : Fin n}
  {A B Y : Labels n}

variable {j : ℕ} {R' : Matrix n j} {f : Fin j → Option (Fin m)}

def translate (N : Network n m) (f : Fin j → Option (Fin m)) : Network n j where
  size := N.size
  root := N.root
  parents := N.parents
  leaf := N.leaf
  state v := univ.filter fun y => ∃ x, f y = some x ∧ x ∈ N.state v

lemma translate_iff {N : Network n m} {v : Fin N.size} {y : Fin j} :
    y ∈ (translate N f).state v ↔ ∃ x, f y = some x ∧ x ∈ N.state v := by
  simp [translate]

lemma translate_some {N : Network n m} {v : Fin N.size} {y : Fin j} (h : f y = some x) :
    y ∈ (translate N f).state v ↔ x ∈ N.state v := by simp [translate_iff,h]

lemma transfer_gain {N : Network n m} {v : Fin N.size} {y : Fin j}
    (h : f y = some x) (u : gains (translate N f) v y) : gains N v x := by
  obtain ⟨c,t,p,a,e⟩ := u
  exact ⟨c,(translate_some h).mp t,p,a,mt (translate_some h).mpr e⟩

lemma translate_realizes (e : recodes M R' f) (N : Network n m) (h : Realizes N M) :
    Realizes (translate N f) R' := by
  obtain ⟨a,b,c,d,l,p,q,r,u,t,w⟩ := h
  refine ⟨a,b,?_,d,l,?_,?_,?_,u,?_,w⟩
  · change (translate N f).state N.root = ∅
    ext y; simp [translate_iff,c]
  · intro v sv i ki y t
    obtain ⟨x,h,j⟩ := translate_iff.mp t
    exact translate_iff.mpr ⟨x,h,p v sv i ki j⟩
  · intro v sv y
    cases k : f y with
    | some x =>
      obtain ⟨i,g,z⟩ := q v sv x
      exact ⟨i,g,(translate_some k).trans (z.trans (translate_some k).symm)⟩
    | none =>
      obtain ⟨i,g⟩ := card_pos.mp (show 0 < (N.parents v).card by rw [show (N.parents v).card = 2 from sv];omega)
      exact ⟨i,g,by simp [translate,k]⟩
  · intro y v i t s
    obtain ⟨x,h,_⟩ := translate_iff.mp t.2.1
    exact r x v i (transfer_gain h t) (transfer_gain h s)
  · intro i
    change (translate N f).state (N.leaf i) = _
    ext y
    rw [translate_iff,t i,e i]

/-- `thm:transfer` Projecting and repeating columns, with arbitrary zero columns, preserves feasible costs. -/
theorem Proof.recoding_transfer {n m j : ℕ} (M : Matrix n m) (R : Matrix n j)
    (f : Fin j → Option (Fin m)) (e : recodes M R f) (k : ℕ) (h : Achievable M k) :
    Achievable R k := by
  obtain ⟨N,t,rfl⟩ := h
  exact ⟨translate N f,translate_realizes e N t,rfl⟩

lemma support_recode (h : ∀ y, support R' y ≠ ∅ → ∃ x, support M x = support R' y) :
    ∃ f, recodes M R' f := by
  have u (y : Fin j) : ∃ q : Option (Fin m),
      ∀ i, y ∈ R'.row i ↔ ∃ x, q = some x ∧ x ∈ M.row i := by
    by_cases c : support R' y = ∅
    · refine ⟨none,fun i => ?_⟩
      simp [← support_iff,c]
    obtain ⟨x,k⟩ := h y c
    refine ⟨some x,fun i => ?_⟩
    simp [← support_iff,k]
  choose f t using u
  exact ⟨f,fun i y => t y i⟩

/-- `thm:compress` Distinct, nonempty supports index a compressed optimum-equivalent matrix. -/
theorem Proof.compress {n m : ℕ} (M : Matrix n m) :
    ∃ j, ∃ R : Matrix n j, Nonredundant R ∧ (∃ f, recodes M R f) ∧
      (∃ g, recodes R M g) ∧ optimum M = optimum R := by
  let S := (univ.image (support M)).erase ∅
  let v := fun i => (S.equivFin.symm i).val
  have d (i) : v i ≠ ∅ ∧ v i ∈ univ.image (support M) :=
    mem_erase.mp (S.equivFin.symm i).property
  have a (i) : ∃ x, support M x = v i := by
    obtain ⟨x,_,t⟩ := mem_image.mp (d i).2
    exact ⟨x,t⟩
  let R : Matrix n S.card :=
    ⟨fun b => univ.filter (fun i => b ∈ v i),M.zeroRow,by
      refine eq_empty_of_forall_notMem ?_
      intro i t
      obtain ⟨x,q⟩ := a i
      have l := (mem_filter.mp t).2
      rw [← q,support_iff,M.atZero] at l
      exact notMem_empty _ l⟩
  have e (i) : support R i = v i := by ext; simp [support_iff,R]
  have u : Nonredundant R :=
    ⟨fun i => ne_empty_iff_nonempty.mp ((e i).symm ▸ (d i).1),fun i j t =>
      S.equivFin.symm.injective (Subtype.ext (((e i).symm.trans t).trans (e j)))⟩
  obtain ⟨f,h⟩ := support_recode (M := M) (R' := R)
    (fun y _ => by rw [e];exact a _)
  obtain ⟨g,b⟩ := support_recode (M := R) (R' := M) (fun y q => by
    let z : S := ⟨support M y,mem_erase.mpr ⟨q,mem_image.mpr ⟨y,mem_univ _,rfl⟩⟩⟩
    exact ⟨_,(e (S.equivFin z)).trans (by simp [v,z])⟩)
  refine ⟨_,R,u,⟨f,h⟩,⟨g,b⟩,?_⟩
  unfold optimum
  congr 1
  ext k
  exact ⟨Proof.recoding_transfer M R f h k,Proof.recoding_transfer R M g b k⟩

end
end WangNetworkSpineChallenge
