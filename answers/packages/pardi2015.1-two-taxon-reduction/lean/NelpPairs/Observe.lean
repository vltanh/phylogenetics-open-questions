import NelpPairs.Extend

namespace NelpPairs.Trace

open Relation
open scoped Classical

variable {n m k : ℕ} {G H : Graph n} {u v w x y z : Vert n} {p q r : WeightedPath n}

lemma obs (N : Network n m) (i j : Fin m) (h p q : ℝ) :
    PairDisplay N i j h p q ↔ ∃ D, Displays N D ∧
      h = D.2 i j ∧ p = D.1 i - h ∧ q = D.1 j - h := by
  constructor
  · rintro ⟨s,t,hs,ht,c,rfl,rfl,rfl⟩
    obtain ⟨a,ha,ca,si,tj⟩ := extend hs ht c
    refine ⟨(fun x => pathLength (a x),fun x y => commonPrefixLength (a x) (a y)),
      ⟨a,ha,ca,fun _ => rfl,fun _ _ => rfl⟩,?_⟩
    simp only [si,tj,and_self]
  rintro ⟨D,⟨a,ha,ca,l,d⟩,rfl,rfl,rfl⟩
  exact ⟨_,_,ha i,ha j,ca i j,d i j,by rw [l],by rw [l]⟩

lemma pairCodes (N : Network n 2) (D : FullTreeCode 2) :
    Displays N D ↔
    PairDisplay N 0 1 (D.2 0 1) (D.1 0-D.2 0 1) (D.1 1-D.2 0 1) ∧
    D.2 0 0 = D.1 0 ∧ D.2 1 1 = D.1 1 ∧ D.2 1 0 = D.2 0 1 := by
  constructor
  · rintro ⟨a,ha,ca,l,d⟩
    exact ⟨⟨_,_,ha 0,ha 1,ca 0 1,d 0 1,by rw [l],by rw [l]⟩,
      by rw [l,d,commonSelf],by rw [l,d,commonSelf],by rw [d,d,commonSymm]⟩
  rintro ⟨⟨p,q,hp,hq,c,e,f,g⟩,u,v,w⟩
  have l : D.1 0 = pathLength p := by linarith
  have r : D.1 1 = pathLength q := by linarith
  refine ⟨![p,q],?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact hp
    exact hq
  · intro i j
    fin_cases i <;> fin_cases j
    · exact selfCompat N.acyclic hp
    · exact c
    · exact symCompat c
    exact selfCompat N.acyclic hq
  · intro i
    fin_cases i
    · exact l
    exact r
  intro i j
  fin_cases i <;> fin_cases j
  · exact u.trans (l.trans (commonSelf p).symm)
  · exact e
  · exact w.trans (e.trans (commonSymm p q))
  exact v.trans (r.trans (commonSelf q).symm)

end NelpPairs.Trace

namespace NelpPairs

open Trace

theorem two_indist {n k : ℕ} (N : Network n 2) (M : Network k 2) :
    Indistinguishable N M ↔ ∀ h p q, PairDisplay N 0 1 h p q ↔ PairDisplay M 0 1 h p q := by
  constructor
  · intro e h p q
    rw [obs,obs]
    exact exists_congr fun D => and_congr (e D) Iff.rfl
  intro e D
  rw [pairCodes,pairCodes,e]

end NelpPairs
