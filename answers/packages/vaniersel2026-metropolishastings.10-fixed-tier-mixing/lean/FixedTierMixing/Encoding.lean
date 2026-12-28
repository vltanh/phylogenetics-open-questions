module

public import FixedTierMixing.Insertion
public import FixedTierMixing.Regraft

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {k : ℕ} {A : ArcBag} {H T : Multiset ℕ}

/-- `lem:word` -/
theorem encoded_tree (k : ℕ) (w : Word k) :
    TreeOn (roster k) (branches k) (encode k w) := by
  induction k with
  | zero =>
    simp only [encode,roster,branches]
    refine ⟨by simp [arc],by simp [arc],by simp,by simp,?_⟩
    intro x y h
    simp [arc] at h
    rw [h.2]
    exact .next (.refl _) (by simp [arc])
  | succ k ih =>
    rw [encode]
    generalize he : encode k (initialPart w) = A
    have old := ih (initialPart w)
    rw [he] at old
    have h : target w ∈ A.map Prod.snd := old.heads.symm ▸ target_ok w
    obtain ⟨p,B,rfl⟩ := host_of_mem h
    rw [at_host (by rw [old.heads]; exact old.nodup)]
    refine ⟨?_,?_,roster_nodup _,by simp [mem_roster],reached_growth old _ _⟩
    · rw [roster,← old.heads]
      simp only [arc,Multiset.map_add,Multiset.map_singleton]
      ac_rfl
    · rw [branches,← old.tails]
      simp only [arc,Multiset.map_add,Multiset.map_singleton]

lemma split_hosts {c d : ℕ} (h : (A.map Prod.snd).Nodup)
    (hc : c ∈ A.map Prod.snd) (hd : d ∈ A.map Prod.snd) (ne : c ≠ d) (t a : ℕ) :
    CoordinateChange (grow A c t a) (grow A d t a) := by
  obtain ⟨p,B,rfl⟩ := host_of_mem hc
  have db : d ∈ B.map Prod.snd := by
    simpa [arc,Ne.symm ne] using hd
  obtain ⟨q,M,rfl⟩ := host_of_mem db
  rw [at_host h]
  have eq : M + arc q d + arc p c = M + arc p c + arc q d := add_right_comm ..
  rw [eq] at h ⊢
  rw [at_host h]
  convert CoordinateChange.split M p c q d t a using 1
  ac_rfl

lemma code_difference {x y : Word k} (edit : OneEdit x y) :
    encode k x = encode k y ∨ CoordinateChange (encode k x) (encode k y) := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [encode,encode]
    obtain ⟨i,hi⟩ := edit
    by_cases e : i = Fin.last k
    · have same : initialPart x = initialPart y := by
        funext j
        exact hi j.castSucc (e.symm ▸ Fin.castSucc_ne_last j)
      rw [same]
      by_cases c : target x = target y
      · left; rw [c]
      right
      have t := encoded_tree k (initialPart y)
      refine split_hosts ?_ ?_ ?_ c _ _ <;> rw [t.heads]
      · exact t.nodup
      · exact target_ok x
      · exact target_ok y
    have he : OneEdit (initialPart x) (initialPart y) := by
      refine ⟨i.castPred e,fun j hj => hi j.castSucc ?_⟩
      exact fun h => hj (Fin.ext (congrArg (Fin.val (n:=k+1)) h))
    have c : target x = target y := congrArg (fun z => Fin.val z + 1)
      (hi (Fin.last k) (Ne.symm e))
    rw [c]
    rcases ih he with same|change
    · left; rw [same]
    exact .inr (.later change _ _ _)

/-- `lem:word` -/
theorem code_path {V : Type*} [Fintype V] (N : V → Finset V)
    (k : ℕ) (J : ArcBag → V)
    (action : TailAction N (roster k) (branches k) J)
    (x y : Word k) (edit : OneEdit x y) :
    Reach N univ 3 (J (encode k x)) (J (encode k y)) := by
  rcases code_difference edit with same|change
  · rw [same]; exact .same
  exact coordinate_path N _ _ J action _ _ (encoded_tree k x) (encoded_tree k y) change

end FixedTierMixing.Proof
