module

public import QuartetBlob.Neighbors
public import QuartetBlob.Chart

set_option autoImplicit false

@[expose] public section

namespace QuartetBlobProof

open QuartetBlob

variable {n : ℕ}

open Finset

lemma four_boundary {e : Key n} (p : nontrivial e) :
    Spaced (predecessor e.1) e.2 e.1 (predecessor e.2) := by
  have := pred_cases e.1
  have := pred_cases e.2
  unfold nontrivial at p
  unfold Spaced
  unfold Gap at *
  omega

lemma same_fingerprint {q : Oracle (Gap n)} {s : Support n}
    (h : ∀ e ∈ s, nontrivial e) (v : ValidRows q s) :
    fingerprintRead q = s := by
  classical
  ext e
  simp only [fingerprintRead,mem_filter,mem_univ,true_and]
  by_cases he : nontrivial e
  · obtain ⟨p,u,w,x,y,z⟩ := four_boundary he
    have eq : boundaryOracle (displayed s) e ↔ boundaryOracle q e := v _ _ _ _ p u w x y z
    rw [←eq,circular_split_boundary _ h _ he]
    simp [he]
  exact ⟨fun m => (he m.1).elim,fun m => (he (h _ m)).elim⟩

variable [NeZero n] {q : Oracle (Gap n)} {P : Entry}

lemma realized (h : Realizes q P) : ValidRows q (imageSet n P.1) := by
  intro a b c d m u v w y z
  exact (projection_support P.1 _ _ _ _).symm.trans (h.2 _ _ _ _ m u v w y z)

theorem input_readout (h : Realizes q P) : fingerprintRead q = imageSet n P.1 := by
  exact same_fingerprint (nontriv_support _) (realized h)

lemma result_exists (hn : 4 ≤ n) (h : Realizes q P) :
    ValidRows q (fingerprintRead q) ∧ ∃ Q ∈ finalists (fingerprintRead q), Q.2 ≤ P.2 := by
  rw [input_readout h]
  exact ⟨realized h,finalist_complete hn h.1 rfl⟩

theorem recovery_sound (hn : 4 ≤ n) (h : recover q = some P) :
    Realizes q P ∧ ∀ R, Realizes q R → P.2 ≤ R.2 := by
  classical
  let S := fingerprintRead q
  let B := finalists S
  change (if ValidRows q S ∧ B.Nonempty then some (best n B) else none) = some P at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    obtain ⟨m,dom⟩ := best_spec n ok.2
    obtain ⟨hp,matchP⟩ := finalist_sound hn m
    refine ⟨⟨hp,?_⟩,?_⟩
    · intro a b c d v x z r s y
      rw [projection_support,matchP]
      exact ok.1 _ _ _ _ v x z r s y
    intro R hr
    obtain ⟨_,U,hu,le⟩ := result_exists hn hr
    have eq := (finalist_sound hn hu).2
    exact le_trans ((dom U hu).2 (by rw [matchP,eq])) le
  contradiction

theorem recovery_complete (hn : 4 ≤ n) (q : Oracle (Gap n)) :
    (∃ P, recover q = some P) ↔ ∃ P, Realizes q P := by
  constructor
  · rintro ⟨P,hp⟩
    exact ⟨P,(recovery_sound hn hp).1⟩
  rintro ⟨P,hp⟩
  obtain ⟨u,Q,v,_⟩ := result_exists hn hp
  exact ⟨_,ite_eq_left (show ValidRows q (fingerprintRead q) ∧
    (finalists (fingerprintRead q)).Nonempty from ⟨u,Q,v⟩)⟩

end QuartetBlobProof
