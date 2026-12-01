module
public import StarRefinement.AlignmentFinite
@[expose] public noncomputable section
namespace StarRefinement
open scoped BigOperators

def pairAln (P : List (PairCol α)) : Aln α 2 :=
  P.map (fun q i => if i = 0 then q.1 else q.2)
def alnPair (A : Aln α 2) : List (PairCol α) := A.map (fun q => (q 0,q 1))

theorem alnPair_pairAln (P : List (PairCol α)) : alnPair (pairAln P) = P := by
  simp [alnPair,pairAln,List.map_map,Function.comp_def]

theorem pairAln_legal (P : List (PairCol α)) (u v : List α) (legal : pairLegal P u v) :
    aligns (pairAln P) ![u,v] := by
  constructor
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have h := legal.1 r hr
    simp only [Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
  · intro i
    fin_cases i
    · simpa [word,pairAln,List.filterMap_map,Function.comp_def] using legal.2.1
    · simpa [word,pairAln,List.filterMap_map,Function.comp_def] using legal.2.2

theorem alnPair_legal (A : Aln α 2) (u v : List α) (legal : aligns A ![u,v]) :
    pairLegal (alnPair A) u v := by
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨i,hi⟩ := legal.1 r hr
    fin_cases i
    · simpa only [Bool.or_eq_true] using (Or.inl hi : (r 0).isSome ∨ (r 1).isSome)
    · simpa only [Bool.or_eq_true] using (Or.inr hi : (r 0).isSome ∨ (r 1).isSome)
  · simpa [alnPair,List.filterMap_map,Function.comp_def,word] using legal.2 0
  · simpa [alnPair,List.filterMap_map,Function.comp_def,word] using legal.2 1

theorem pairAlignments_finite (u v : List α) : {P : List (PairCol α) | pairLegal P u v}.Finite := by
  have finite := (alignments_finite ![u,v]).image alnPair
  apply finite.subset
  intro P hp
  exact ⟨pairAln P,pairAln_legal P u v hp,alnPair_pairAln P⟩

theorem pair_alignment_exists (u v : List α) : ∃ P, pairLegal P u v := by
  obtain ⟨A,ha⟩ := alignment_exists ![u,v]
  exact ⟨alnPair A,alnPair_legal A u v ha⟩

theorem pair_attained (d : Price α) (u v : List α) :
    ∃ P, pairLegal P u v ∧ pairCost d P = distance d u v ∧
      ∀ Q, pairLegal Q u v → pairCost d P ≤ pairCost d Q := by
  let S : Set ℝ := {z | ∃ P, pairLegal P u v ∧ pairCost d P = z}
  have finite : S.Finite := by
    convert (pairAlignments_finite u v).image (pairCost d) using 1
    ext z
    rfl
  have ne : S.Nonempty := by
    obtain ⟨P,hp⟩ := pair_alignment_exists u v
    exact ⟨pairCost d P,P,hp,rfl⟩
  obtain ⟨z,least⟩ := finite_real_min S finite ne
  obtain ⟨P,hp,score⟩ := least.1
  refine ⟨P,hp,score.trans least.csInf_eq.symm,?_⟩
  intro Q hq
  rw [score]
  exact least.2 ⟨Q,hq,rfl⟩

theorem distance_le_pairCost (d : Price α) (u v : List α) (P : List (PairCol α))
    (legal : pairLegal P u v) : distance d u v ≤ pairCost d P := by
  obtain ⟨Q,hq,score,best⟩ := pair_attained d u v
  rw [← score]
  exact best P legal

theorem pairCost_nonneg (d : Price α) (hd : good d) (P : List (PairCol α)) : 0 ≤ pairCost d P := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  exact hd.1 q.1 q.2

theorem distance_nonneg (d : Price α) (hd : good d) (u v : List α) : 0 ≤ distance d u v := by
  obtain ⟨P,hp,score,best⟩ := pair_attained d u v
  rw [← score]
  exact pairCost_nonneg d hd P

theorem distance_self (d : Price α) (hd : good d) (u : List α) : distance d u u = 0 := by
  let P := u.map (fun a => (some a,some a))
  have legal : pairLegal P u u := by
    refine ⟨?_,?_,?_⟩
    · intro q hq
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
      rfl
    · simp [P,List.filterMap_map,Function.comp_def]
    · simp [P,List.filterMap_map,Function.comp_def]
  have score : pairCost d P = 0 := by simp [pairCost,P,List.map_map,Function.comp_def,hd.2.2]
  have bound := distance_le_pairCost d u u P legal
  rw [score] at bound
  exact le_antisymm bound (distance_nonneg d hd u u)

theorem pair_swap_legal (P : List (PairCol α)) (u v : List α) (legal : pairLegal P u v) :
    pairLegal (P.map Prod.swap) v u := by
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    simpa only [Prod.swap, Bool.or_comm] using legal.1 r hr
  · simpa [List.filterMap_map,Function.comp_def] using legal.2.2
  · simpa [List.filterMap_map,Function.comp_def] using legal.2.1

theorem pairCost_swap (d : Price α) (hd : good d) (P : List (PairCol α)) :
    pairCost d (P.map Prod.swap) = pairCost d P := by
  unfold pairCost
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro q hq
  exact hd.2.1 q.2 q.1

theorem distance_symm (d : Price α) (hd : good d) (u v : List α) : distance d u v = distance d v u := by
  have bound (u v : List α) : distance d v u ≤ distance d u v := by
    obtain ⟨P,hp,score,best⟩ := pair_attained d u v
    have le := distance_le_pairCost d v u (P.map Prod.swap) (pair_swap_legal P u v hp)
    rwa [pairCost_swap d hd P,score] at le
  exact le_antisymm (bound v u) (bound u v)

theorem proj_first_word (A : Aln α k) (c i : Fin k) : (proj A c i).filterMap Prod.fst = word A c := by
  induction A with
  | nil => rfl
  | cons q A ih => cases hc : q c <;> cases hi : q i <;> simp_all [proj,word]

theorem proj_second_word (A : Aln α k) (c i : Fin k) : (proj A c i).filterMap Prod.snd = word A i := by
  induction A with
  | nil => rfl
  | cons q A ih => cases hc : q c <;> cases hi : q i <;> simp_all [proj,word]

theorem proj_legal (A : Aln α k) (w : Fin k → List α) (legal : aligns A w) (c i : Fin k) :
    pairLegal (proj A c i) (w c) (w i) := by
  refine ⟨fun q hq => (List.mem_filter.mp hq).2,?_,?_⟩
  · rw [proj_first_word,legal.2 c]
  · rw [proj_second_word,legal.2 i]

theorem pairCost_proj (d : Price α) (hd : good d) (A : Aln α k) (c i : Fin k) :
    pairCost d (proj A c i) = (A.map (fun q => d (q c) (q i))).sum := by
  induction A with
  | nil => rfl
  | cons q A ih =>
    cases hc : q c <;> cases hi : q i <;>
      simp_all [proj,pairCost,hd.2.2 none]

end StarRefinement
