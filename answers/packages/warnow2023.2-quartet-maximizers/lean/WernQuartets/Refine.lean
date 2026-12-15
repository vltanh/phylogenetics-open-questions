module
public import WernQuartets.Splice
public import WernQuartets.Realize
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

variable {n s : ℕ} {a b c d x : Fin n} {S : Scaffold n s} {F : Family S}

lemma branch_split (S : Scaffold n s) (i : Fin S.count)
    (ac : via S i a ≠ via S i c) (bc : via S i b ≠ via S i c)
    (cd : via S i c = via S i d) : disjointPaths S.tree a b c d :=
  separate ((via_between S i _ _).mpr ac) ((via_between S i _ _).mpr bc)
    (fun e => (via_between S i _ _).mp e cd)

lemma fill_thin (co : ∀ i, Coherent (resolve (F i)))
    (ap : Apart a b c d) (p : fill S F a b c d) : ¬fill S F a c b d := by
  rcases p with t | ⟨i,h⟩
  · rintro (u|⟨j,q⟩)
    · exact display_thin _ ap t u
    have w := (center_star S j).mpr (resolve_apart q)
    exact t _ ⟨w.2.1,w.2.2.2.2.1⟩
  · have m := resolve_apart h
    intro u
    apply (co i).thin m h
    exact (read_center S F i (by unfold Apart at *; grind)).mp u

lemma fill_sat (co : ∀ i, Coherent (resolve (F i))) (p : fill S F a b c d) (x : Fin n) :
    fill S F a b c x ∨ fill S F a x c d := by
  rcases p with t|⟨i,h⟩
  · exact (display_sat t x).imp Or.inl Or.inl
  have ap := resolve_apart h
  by_cases xb : via S i x = via S i b
  · right
    exact .inr ⟨i,by rwa [xb]⟩
  by_cases xd : via S i x = via S i d
  · left
    exact .inr ⟨i,by rwa [xd]⟩
  by_cases xa : via S i x = via S i a
  · right
    exact .inl (branch_split S i ap.2.1.symm ap.2.2.1.symm xa.symm).swap
  by_cases xc : via S i x = via S i c
  · left
    exact .inl (branch_split S i ap.2.1 ap.2.2.2.1 xc.symm)
  rcases (co i).sat ap xa xb xc xd h with g|g
  · exact .inl (.inr ⟨i,g⟩)
  · exact .inr (.inr ⟨i,g⟩)

lemma coherent_fill (S : Scaffold n s) (F : Family S) (co : ∀ i, Coherent (resolve (F i))) :
    Coherent (fill S F) := by
  constructor
  · rintro a b c d _ (p|⟨i,h⟩)
    · exact .inl p.flip
    · exact .inr ⟨i,(co i).flip (resolve_apart h) h⟩
  · rintro a b c d _ (p|⟨i,h⟩)
    · exact .inl p.swap
    · exact .inr ⟨i,(co i).swap (resolve_apart h) h⟩
  · exact fun ap => fill_thin co ap
  · intro a b c d ap
    rcases display_or_star S.tree a b c d with p|p|p|⟨v,h⟩
    · exact .inl (.inl p)
    · exact .inr (.inl (.inl p))
    · exact .inr (.inr (.inl p))
    obtain ⟨i,rfl⟩ := star_center S ap h
    rcases (co i).total ((center_star S i).mp h) with y|y|y
    · exact .inl (.inr ⟨i,y⟩)
    · exact .inr (.inl (.inr ⟨i,y⟩))
    · exact .inr (.inr (.inr ⟨i,y⟩))
  · exact fun _ _ _ _ _ p => fill_sat co p _

lemma spliced_binary (hn : 4 ≤ n) (S : Scaffold n s) (F : Family S)
    (co : ∀ i, Coherent (resolve (F i))) : spliced S F ∈ binaryProfiles n := by
  rw [spliced_eq]
  exact realize hn _ (coherent_fill S F co)

end WernQuartets
