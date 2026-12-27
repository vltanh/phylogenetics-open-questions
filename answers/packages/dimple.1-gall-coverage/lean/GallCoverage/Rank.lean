module

public import GallCoverage.Distinguish

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Chain Chain.Vertex

namespace Ladder

variable {r : ℕ}


def pred (s : Bool) : Vertex r → Vertex r
  | row j a => Fin.cases (if a = s then entry else root) (fun i => wire i a) j
  | gate i a => row i.castSucc a
  | fork a => row (Fin.last r) a
  | leaf x => attach x
  | _ => root

lemma alt (s : Bool) (u v : Vertex r) (h : edge s none u v) :
    pred s v = u ∨ ∃ x, retic x = v := by
  cases u with
  | row j a =>
    induction j using Fin.lastCases with
    | last =>
      rw [final_row] at h
      rcases h with rfl|rfl
      · exact .inr ⟨.inr _,rfl⟩
      exact .inl rfl
    | cast i =>
      rw [full_row] at h
      rcases h with rfl|rfl
      · exact .inl rfl
      exact .inr ⟨.inl (i,!a),rfl⟩
  | gate i a =>
    simp [edge] at h
    rcases h with rfl|rfl
    · exact .inr ⟨.inr _,rfl⟩
    exact .inr ⟨.inl (i,a),rfl⟩
  | fork a =>
    simp [edge] at h
    rcases h with rfl|rfl <;> exact .inr ⟨.inr _,rfl⟩
  | root =>
    simp [edge] at h
    rcases h with rfl|rfl <;> left <;> simp [pred]
  | entry =>
    simp [edge] at h
    rcases h with rfl|rfl <;> left <;> simp [pred,attach]
  | tip z => simp [edge] at h; subst v; exact .inl rfl
  | wire i a => rw [show v = _ from h]; left; simp [pred]
  | leaf x => contradiction

lemma many (s : Bool) (z : Retic r) : Multiple r s (retic z) := by
  rcases z with ⟨i,a⟩ | (i|j)
  · exact ⟨gate i a,row i.castSucc (!a),by simp,
      by change edge s none _ (wire i a); simp [edge],
      by rw [full_row]; right; simp [retic]⟩
  · exact ⟨gate i false,gate i true,by simp,by simp [retic,edge],by simp [retic,edge]⟩
  have or : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases or with rfl|rfl|rfl
  · exact ⟨row (Fin.last r) false,fork true,by simp,
      (final_row ..).mpr (.inl rfl),by simp [retic,edge,terminal]⟩
  · exact ⟨fork false,fork true,by simp,by simp [retic,edge],by simp [retic,edge]⟩
  exact ⟨row (Fin.last r) true,fork false,by simp,
    (final_row ..).mpr (.inl rfl),by simp [retic,edge,terminal]⟩

end Ladder

/-- `lem:rank` -/
theorem chain_rank (r : ℕ) :
    Fintype.card (Chain.Taxon r) = r+4 ∧ Fintype.card (Chain.Retic r) = 3*r+3 ∧
    ∀ s v, Chain.Multiple r s v ↔ ∃ x, Chain.retic x = v := by
  refine ⟨?_,?_,?_⟩
  · simp [Taxon,Tip]
  · simp [Retic,Tip]; omega
  intro s v
  constructor
  · rintro ⟨u,w,h,hu,hw⟩
    rcases Ladder.alt s _ _ hu with e|h'
    · rcases Ladder.alt s _ _ hw with f|h''
      · exact (h (e.symm.trans f)).elim
      exact h''
    exact h'
  rintro ⟨x,rfl⟩
  exact Ladder.many s x

end GallCoverageProof
