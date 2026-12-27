module

public import GallCoverage.SymmetryDefs

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

variable {G V : Type*}

lemma bits_determine (D : BinaryAction G V) (g h : G) (depth : ℕ)
    (same : ∀ p ∈ D.folds, D.rank p < depth → D.flag g p = D.flag h p) :
    ∀ v, D.rank v ≤ depth → D.image g v = D.image h v := by
  intro v hv
  induction depth generalizing v with
  | zero =>
    rcases D.parent v with e|⟨u,edge⟩
    · rw [e,D.fixes,D.fixes]
    have := D.rises _ _ edge
    omega
  | succ d ih =>
    rcases D.parent v with e|⟨u,edge⟩
    · rw [e,D.fixes,D.fixes]
    have := D.rises _ _ edge
    exact D.step g h u v edge (ih (fun p hp r => same p hp (by omega)) u (by omega))
      (fun hu => same u hu (by omega))

lemma bit_charge [Fintype G] (D : BinaryAction G V) (S : Finset V)
    (complete : ∀ g h, (∀ p ∈ S, D.flag g p = D.flag h p) →
      ∀ p ∈ D.folds, D.flag g p = D.flag h p) :
    Fintype.card G ≤ 2^S.card := by
  classical
  let bits (g : G) (p : S) := D.flag g p.val
  have inject : Function.Injective bits := by
    intro g h eq
    have same := complete g h (fun p hp => congrFun eq ⟨p,hp⟩)
    exact D.faithful g h fun v => bits_determine D g h (D.rank v) (fun p hp _ => same p hp) v le_rfl
  have h := Fintype.card_le_of_injective bits inject
  rwa [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at h

/-- `lem:bits` -/
theorem orientation_bound {G V : Type*} [Fintype G] (D : BinaryAction G V) :
    Fintype.card G ≤ 2^D.folds.card := by
  exact bit_charge D _ (fun _ _ same => same)

/-- `lem:bits` -/
theorem forced_orientation {G V : Type*} [Fintype G]
    (D : BinaryAction G V) (merge : forced D) :
    Fintype.card G ≤ 2^(D.folds.card-1) := by
  classical
  obtain ⟨p,q,v,ne,r,ep,eq,hp⟩ := merge
  rw [←card_erase_of_mem hp]
  refine bit_charge D _ ?_
  intro g h same a ha
  by_cases e : a = p
  · subst a
    have determined := bits_determine D g h (D.rank p) (fun x hx lesser =>
      same x (mem_erase.mpr ⟨fun he => by rw [he] at lesser; exact lt_irrefl _ lesser,hx⟩))
    exact D.read g h p v ep hp (determined p le_rfl)
      (D.step g h q v eq (determined q r.ge) (fun hq => same q (mem_erase.mpr ⟨ne.symm,hq⟩)))
  exact same a (mem_erase.mpr ⟨e,ha⟩)

end GallCoverageProof
