module
public import WernQuartets.Paths
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

variable {n s : ℕ} {T : TaxonTree n s} {a b c d x : Fin n} {v : Fin s}

def between (T : TaxonTree n s) (v : Fin s) (a b : Fin n) : Prop :=
  onPath T (T.leaf a) (T.leaf b) v

lemma between.symm (h : between T v a b) : between T v b a := onPath.symm h

lemma between.either (h : between T v a b) (c : Fin n) :
    between T v a c ∨ between T v c b := onPath.either h (T.leaf c)

lemma disjointPaths.flip (p : disjointPaths T a b c d) : disjointPaths T b a c d :=
  fun u h => p u ⟨h.1.symm,h.2⟩

lemma disjointPaths.swap (p : disjointPaths T a b c d) : disjointPaths T c d a b :=
  fun u h => p u h.symm

lemma separate (ac : between T v a c) (bc : between T v b c) (cd : ¬ between T v c d) :
    disjointPaths T a b c d := by
  have ad := (ac.either d).resolve_right fun h => cd h.symm
  have bd := (bc.either d).resolve_right fun h => cd h.symm
  rintro u ⟨ab,p⟩
  have e : u = v := by
    rcases ab.either v with l|l <;> rcases p.either v with r|r
    · exact onPath.meet ac l r.symm
    · exact onPath.meet ad l r
    · exact onPath.meet bc l.symm r.symm
    · exact onPath.meet bd l.symm r
  subst u
  exact cd p

lemma display_thin {n s : ℕ} (T : TaxonTree n s) {a b c d : Fin n} (_ap : Apart a b c d)
    (p : disjointPaths T a b c d) : ¬ disjointPaths T a c b d := by
  obtain ⟨v,ab,ac,bc⟩ := onPath.median T (T.leaf a) (T.leaf b) (T.leaf c)
  have bd := (bc.either (T.leaf d)).resolve_right (fun dc => p v ⟨ab,dc.symm⟩)
  exact fun q => q v ⟨ac,bd⟩

lemma display_sat (p : disjointPaths T a b c d) (x : Fin n) :
    disjointPaths T a b c x ∨ disjointPaths T a x c d := by
  obtain ⟨v,ab,ac,bc⟩ := onPath.median T (T.leaf a) (T.leaf b) (T.leaf c)
  by_cases xc : between T v x c
  · exact .inr (separate ac xc fun cd => p v ⟨ab,cd⟩)
  · exact .inl (separate ac bc fun cx => xc cx.symm)

def starAt (T : TaxonTree n s) (v : Fin s) (a b c d : Fin n) : Prop :=
  between T v a b ∧ between T v a c ∧ between T v a d ∧
    between T v b c ∧ between T v b d ∧ between T v c d

lemma display_or_star (T : TaxonTree n s) (a b c d : Fin n) :
    disjointPaths T a b c d ∨ disjointPaths T a c b d ∨ disjointPaths T a d b c ∨
      ∃ v, starAt T v a b c d := by
  obtain ⟨v,ab,ac,bc⟩ := onPath.median T (T.leaf a) (T.leaf b) (T.leaf c)
  by_cases cd : between T v c d
  · by_cases bd : between T v b d
    · by_cases ad : between T v a d
      · exact .inr (.inr (.inr ⟨v,ab,ac,ad,bc,bd,cd⟩))
      · exact .inr (.inr (.inl (separate ab.symm ac.symm ad).swap))
    · exact .inr (.inl (separate ab bc.symm bd))
  · exact .inl (separate ac bc cd)

end WernQuartets
