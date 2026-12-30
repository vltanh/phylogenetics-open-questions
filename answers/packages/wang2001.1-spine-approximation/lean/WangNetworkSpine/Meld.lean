module

public import WangNetworkSpine.Peel

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h r : ℕ} {M : Matrix n m} {P Q R C : Sites m}
  {F S U T A B : Finset (Sites m)} {x y : Fin m}

open WangNetworkSpineChallenge.Frame

lemma Can.pair (h : Can S F k) (p : P ∈ S) (q : Q ∈ S) (u : P ∪ Q ∉ S) : Can (insert (P ∪ Q) S) (insert (P ∪ Q) (F.erase Q)) (k+1) := by
  obtain ⟨G,t,rfl,rfl,b⟩ := h
  obtain ⟨i,v,rfl⟩ := mem_seen.mp p
  obtain ⟨j,w,rfl⟩ := mem_seen.mp q
  have x : i ≠ j := by
    rintro rfl
    exact u (by simpa using G.seen_of i v)
  have c : (insert i {j} : Finset ℕ).card = 2 := by simp [x]
  have a : G.Next (G.state i ∪ G.state j) {i,j} := by
    refine ⟨u,.inr c,by simp [v,w],by simp [c],?_,by simp [c]⟩
    intro _ z
    by_cases h : z ∈ G.state j
    · exact ⟨j,by simp,iff_of_true (mem_union_right _ h) h⟩
    · exact ⟨i,by simp,by simp [h]⟩
  refine ⟨G.push (G.state i ∪ G.state j) {i,j},push_correct t a,push_seen _ _ _,by rw [push_score,ite_eq_left c],?_⟩
  intro y y' z
  rcases Nat.lt_succ_iff_lt_or_eq.mp y' with l|rfl
  · rw [(G.push_eq _ _ l).1]
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun f => push_ne z (mem_insert_of_mem (mem_singleton.mpr (t.distinct _ l _ w f))),
       b y l (push_old z)⟩)
  · simp [push]


def Built (S : Finset (Sites m)) (k : ℕ) :=
  ∃ U c, c ≤ k ∧ Can U S c ∧ S ⊆ U ∧ sitesOf U ⊆ sitesOf S

def Pending (S U : Finset (Sites m)) (D : Sites m) (c : ℕ) :=
  (S ⊆ U ∧ Can U S c) ∨ (¬ S ⊆ U ∧ D ∈ U ∧ Can U (insert D S) c)

lemma pending_step (h : ¬ S ⊆ U) (t : Can (insert P U) (insert P S) k) :
    Pending S (insert P U) P k := by
  by_cases d : S ⊆ insert P U
  · have a : P ∈ S := by
      obtain ⟨r,f,e⟩ := not_subset.mp h
      exact (Or.resolve_right (mem_insert.mp (d f)) e) ▸ f
    rw [insert_eq_of_mem a] at t
    exact .inl ⟨d,t⟩
  exact .inr ⟨d,mem_insert_self _ _,t⟩

lemma sites_mono (u : T ⊆ S) : sitesOf T ⊆ sitesOf S := by
  intro x t
  obtain ⟨Q,y,z⟩ := sites_iff.mp t
  exact sites_iff.mpr ⟨Q,u y,z⟩

lemma active_in (p : P ∈ S) : P ⊆ sitesOf S := fun _ y => sites_iff.mpr ⟨P,p,y⟩

lemma sites_insert : sitesOf (insert P S) = P ∪ sitesOf S := by simp [sitesOf]

lemma collect (w : Can U S k) (z : ∅ ∈ U) (e : A ⊆ U) :
    ∃ V c, c ≤ k + A.card ∧ U ⊆ V ∧ sitesOf V ⊆ sitesOf U ∧
      (∀ D ∈ V, D ∉ U → D ⊆ sitesOf A) ∧ Pending S V (sitesOf A) c := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨U,k,by simp,Subset.rfl,Subset.rfl,fun _ i t => (t i).elim,?_⟩
    by_cases h : S ⊆ U
    · exact .inl ⟨h,w⟩
    · exact .inr ⟨h,by simpa [sitesOf],w.weaken (subset_insert _ _)⟩
  | @insert x A n ih =>
    obtain ⟨p,j⟩ := insert_subset_iff.mp e
    rw [card_insert_of_notMem n,sites_insert]
    obtain ⟨V,c,g,t,l,o,b|⟨f,q,y⟩⟩ := ih j
    · exact ⟨V,c,by omega,t,l,fun _ j u => (o _ j u).trans subset_union_right,.inl b⟩
    by_cases m : x ∪ sitesOf A ∈ U
    · exact ⟨U,k,by omega,Subset.rfl,Subset.rfl,fun _ i t => (t i).elim,.inr
        ⟨fun o => f (o.trans t),m,w.weaken (subset_insert _ _)⟩⟩
    by_cases r : x ∪ sitesOf A = sitesOf A
    · rw [r]
      exact ⟨V,c,by omega,t,l,o,.inr ⟨f,q,y⟩⟩
    by_cases d : x ∪ sitesOf A ∈ V
    · exact (r (Subset.antisymm (o _ d m) subset_union_right)).elim
    have a := (y.pair (t p) q d).weaken (insert_subset_insert _ (erase_insert_subset _ _))
    refine ⟨_,_,by omega,t.trans (subset_insert _ _),?_,?_,pending_step f a⟩
    · rw [sites_insert]
      exact union_subset (union_subset (active_in p) (sites_mono j)) l
    · intro D z m
      rcases mem_insert.mp z with rfl|u
      · exact Subset.rfl
      · exact (o _ u m).trans subset_union_right

end
end WangNetworkSpineChallenge
