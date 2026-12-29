module

public import WangNetworkSpine.Frame

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h : ℕ} {M : Matrix n m} {P Q R : Sites m}
  {F S U : Finset (Sites m)} {A : Sites m}


open WangNetworkSpineChallenge.Frame

def Can (S F : Finset (Sites m)) (k : ℕ) :=
  ∃ G : Frame m, G.Correct ∧ G.seen = S ∧ G.score = k ∧
    ∀ v < G.size, G.ends v → G.state v ∈ F

lemma Can.start (m : ℕ) : Can ({∅} : Finset (Sites m)) {∅} 0 := by
  let G : Frame m := ⟨1,fun _ => ∅,fun _ => ∅⟩
  refine ⟨G,?_,by simp [Frame.seen,G],by simp [Frame.score,G],by simp [G]⟩
  constructor <;> simp [G]

lemma Can.weaken (h : Can S F k) (e : F ⊆ U) : Can S U k := by
  obtain ⟨G,t,a,d,b⟩ := h
  exact ⟨G,t,a,d,fun i v s => e (b i v s)⟩

lemma Can.mutate (h : Can S F k) (p : P ∈ S) (e : P ⊆ Q) (d : Q ∉ S)
    (u : ∀ R ∈ S, R ∩ Q ⊆ P) : Can (insert Q S) (insert Q (F.erase P)) k := by
  obtain ⟨G,t,rfl,rfl,b⟩ := h
  obtain ⟨i,v,rfl⟩ := mem_seen.mp p
  have a : G.Next Q {i} := by
    refine ⟨d,by simp,by simpa,by simpa,by simp,?_⟩
    intro _ j y w z
    rw [mem_singleton.mp y]
    exact u _ (G.seen_of _ z)
  refine ⟨G.push Q {i},push_correct t a,push_seen _ _ _,by simp [push_score],?_⟩
  intro j v' c
  rcases Nat.lt_succ_iff_lt_or_eq.mp v' with l|rfl
  · rw [(G.push_eq _ _ l).1]
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun f => push_ne c (mem_singleton.mpr (t.distinct _ l _ v f)),b j l (push_old c)⟩)
  · simp [push]

lemma Can.combine (h : Can S F k) (p : P ∈ S) (q : Q ∈ S) (e : P ⊆ R)
    (d : R ⊆ Q) (u : R ∉ S) : Can (insert R S) (insert R (F.erase Q)) (k+1) := by
  obtain ⟨G,t,rfl,rfl,b⟩ := h
  obtain ⟨i,v,rfl⟩ := mem_seen.mp p
  obtain ⟨j,w,rfl⟩ := mem_seen.mp q
  have x : i ≠ j := by
    rintro rfl
    exact u ((Subset.antisymm e d) ▸ G.seen_of i v)
  have c : (insert i {j} : Finset ℕ).card = 2 := by simp [x]
  have a : G.Next R {i,j} := by
    refine ⟨u,.inr c,by simp [v,w],by simp [c],?_,by simp [c]⟩
    intro _ z
    by_cases h : z ∈ R
    · exact ⟨j,by simp,iff_of_true h (d h)⟩
    · exact ⟨i,by simp,iff_of_false h (fun k => h (e k))⟩
  refine ⟨G.push R {i,j},push_correct t a,push_seen _ _ _,by rw [push_score,ite_eq_left c],?_⟩
  intro y y' z
  rcases Nat.lt_succ_iff_lt_or_eq.mp y' with l|rfl
  · rw [(G.push_eq _ _ l).1]
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun f => push_ne z (mem_insert_of_mem (mem_singleton.mpr (t.distinct _ l _ w f))),
       b y l (push_old z)⟩)
  · simp [push]

lemma Can.batch {T : Finset (Sites m)} (h : Can S F k) (p : P ∈ S) (q : Q ∈ S)
    (e : ∀ R ∈ T, P ⊆ R ∧ R ⊆ Q ∧ R ∉ S) :
    Can (T ∪ S) (T ∪ (if T = ∅ then F else F.erase Q)) (k+T.card) := by
  induction T using Finset.induction_on with
  | empty => simpa
  | @insert x T hx ih =>
    obtain ⟨a,b,c⟩ := e x (mem_insert_self x _)
    have w := ih (fun y j => e _ (mem_insert_of_mem j))
    have z := w.combine (mem_union_right _ p) (mem_union_right _ q) a b
      (by simp [hx,c])
    rw [card_insert_of_notMem hx,← add_assoc,insert_union,ite_eq_right (insert_nonempty _ _).ne_empty]
    apply z.weaken
    intro y u
    simp only [mem_insert,mem_union,mem_erase] at *
    split_ifs at u <;> grind

end
end WangNetworkSpineChallenge
