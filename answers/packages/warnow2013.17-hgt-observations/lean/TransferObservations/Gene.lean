module
public import TransferObservations.Model

@[expose] public section
namespace TransferObservations
open Finset

deriving instance DecidableEq for Gene

private def tips : Option Gene → Finset Taxon
  | none => ∅
  | some g => labels g

private def sides : Option Gene → Finset (Finset Taxon)
  | none => ∅
  | some g => clades g

private def Safe (x z : Taxon) (g : Option Gene) : Prop :=
  ((x ∈ tips g ↔ z ∈ tips g) ∧ (x ∈ tips g → {x,z} ∈ sides g)) ∧
  (∀ A ∈ sides g, A.card = 2 → pairGroup A = pairGroup {x,z})

private lemma pair_eq (x z : Taxon) (ne : x ≠ z) (A : Finset Taxon)
    (both : x ∈ A ↔ z ∈ A) (sz : A.card = 2) : pairGroup A = pairGroup {x,z} := by
  have two := card_pair ne
  by_cases hx : x ∈ A
  · have eq : ({x,z} : Finset Taxon) = A := eq_of_subset_of_card_le
      (by intro v hv; simp at hv; rcases hv with rfl|rfl; exact hx; exact both.mp hx) (by omega)
    rw [eq]
  have hz := mt both.mpr hx
  have sub : A ⊆ univ \ {x,z} := by
    intro k hk
    exact mem_sdiff.mpr ⟨mem_univ _,by simp; grind⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_sdiff_of_subset (subset_univ _),two]; simp [Taxon,sz])
  rw [eq]
  have h : ∀ a b : Taxon, a ≠ b → pairGroup (univ \ {a,b}) = pairGroup {a,b} := by
    decide +kernel
  exact h x z ne

private lemma tips_merge (g h : Option Gene) : tips (merge g h) = tips g ∪ tips h := by
  cases g <;> cases h <;> simp [merge,tips,labels]

private lemma safe_merge {x z : Taxon} (ne : x ≠ z) {g h : Option Gene}
    (hg : Safe x z g) (hh : Safe x z h) : Safe x z (merge g h) := by
  cases g with
  | none => exact hh
  | some g =>
    cases h with
    | none => exact hg
    | some h =>
      simp only [Safe,merge,tips,labels,mem_union,sides,clades,mem_insert] at hg hh ⊢
      have both := or_congr hg.1.1 hh.1.1
      refine ⟨⟨both,?_⟩,?_⟩
      · rintro (u|u)
        · exact Or.inr (Or.inl (hg.1.2 u))
        exact Or.inr (Or.inr (hh.1.2 u))
      rintro A (rfl|m|m) sz
      · exact pair_eq x z ne _ (by simpa only [mem_union] using both) sz
      · exact hg.2 _ m sz
      exact hh.2 _ m sz

private def Ready (x z : Taxon) (L : Taxon → Option Gene) : Prop :=
  (∀ k, Safe x z (L k)) ∧ ∃ k, x ∈ tips (L k)

private lemma init (x z : Taxon) (_ne : x ≠ z) :
    Ready x z (applyTransfer (fun k => some (.leaf k)) (x,z)) := by
  constructor
  · intro k
    by_cases hx : k = x
    · subst k
      simp [Safe,applyTransfer,merge,tips,sides,clades,labels]
    by_cases hz : k = z
    · simp [Safe,applyTransfer,hx,hz.symm,tips,sides]
    simp [Safe,applyTransfer,hx,hz,tips,sides,labels,clades,Ne.symm hx,Ne.symm hz]
  exact ⟨x,by simp [applyTransfer,merge,tips,labels]⟩

private lemma preserve {x z : Taxon} (ne : x ≠ z) (events : List (Taxon × Taxon))
    (L : Taxon → Option Gene) (h : Ready x z L) : Ready x z (events.foldl applyTransfer L) := by
  induction events generalizing L with
  | nil => exact h
  | cons e rest ih =>
    apply ih
    constructor
    · intro k
      unfold applyTransfer
      split
      · exact safe_merge ne (h.1 _) (h.1 _)
      split
      · simp [Safe,tips,sides]
      exact h.1 _
    obtain ⟨k,hk⟩ := h.2
    by_cases u : k = e.1 ∨ k = e.2
    · refine ⟨e.1,?_⟩
      simp only [applyTransfer,ite_true,tips_merge,mem_union]
      rcases u with rfl|rfl <;> tauto
    exact ⟨k,by simpa [applyTransfer,(not_or.mp u).1,(not_or.mp u).2]⟩



/-- Theorem 4, the most recent transfer selects a quartet resolution
for any history in the terminal window. -/
theorem firstTransfer (i : Quartet) (events : List (Taxon × Taxon))
    (valid : ∀ e ∈ events, e.1 ≠ e.2) :
    ∃ G : Gene, terminalOutput i events = some G ∧
      ∀ j : Quartet, displayed G j ↔
        j = (match events with
             | [] => i
             | first :: _ => pairGroup {first.1, first.2}) := by
  cases events with
  | nil =>
    let g := fun k : Quartet =>
      if k = 0 then Gene.join (.join (.leaf 0) (.leaf 1)) (.join (.leaf 2) (.leaf 3))
      else if k = 1 then Gene.join (.join (.leaf 0) (.leaf 2)) (.join (.leaf 1) (.leaf 3))
      else Gene.join (.join (.leaf 0) (.leaf 3)) (.join (.leaf 1) (.leaf 2))
    have h : ∀ k : Quartet, terminalOutput k [] = some (g k) ∧ ∀ j, displayed (g k) j ↔ j = k := by
      unfold displayed g
      decide +kernel
    exact ⟨g i,h i⟩
  | cons e rest =>
    have ne := valid e List.mem_cons_self
    let L := rest.foldl applyTransfer (applyTransfer (fun k => some (.leaf k)) e)
    have h : Ready e.1 e.2 L := preserve ne rest _ (init e.1 e.2 ne)
    have safe : Safe e.1 e.2 (terminalOutput i (e :: rest)) := by
      unfold terminalOutput
      simp only [List.foldl_cons]
      split_ifs <;> exact safe_merge ne (safe_merge ne (h.1 _) (h.1 _))
        (safe_merge ne (h.1 _) (h.1 _))
    have hit : e.1 ∈ tips (terminalOutput i (e :: rest)) := by
      obtain ⟨k,hk⟩ := h.2
      unfold L at hk
      unfold terminalOutput
      simp only [List.foldl_cons]
      split_ifs <;> simp only [tips_merge,mem_union] <;> fin_cases k <;> simp_all only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> tauto
    cases he : terminalOutput i (e :: rest) with
    | none => rw [he] at hit; simp [tips] at hit
    | some g =>
      rw [he] at safe hit
      refine ⟨g,rfl,fun j => ⟨?_,?_⟩⟩
      · rintro ⟨A,m,sz,rfl⟩
        exact safe.2 A m sz
      intro eq
      exact ⟨{e.1,e.2},safe.1.2 hit,card_pair ne,eq.symm⟩

end TransferObservations
