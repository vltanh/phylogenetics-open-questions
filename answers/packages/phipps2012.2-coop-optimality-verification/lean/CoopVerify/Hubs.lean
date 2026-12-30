module

public import CoopVerify.HubDefs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

variable {n s : ℕ} {c : ℕ → Bool} {L R Z A B : Set Chord} {x y z : Chord}

lemma same_color (arc : ArcBits n c) (k : SectorClique n A)
    (p : x ∈ A) (q : y ∈ A) (a : Same c x) (b : Same c y) : c x.lo = c y.lo := by
  unfold Same at a b
  rcases k.2 _ p _ q with (⟨u,v,w⟩|⟨u,v,w⟩)|⟨u,v⟩|⟨u,v⟩
  · exact arc.2 _ _ _ _ u v w (k.1 _ q) ⟨a,b⟩
  · exact (arc.2 _ _ _ _ u v w (k.1 _ p) ⟨b,a⟩).symm
  · rw [u,arc.1,b,v]
  rw [u,arc.1,a,v]

def Forces (A : Set Chord) (c : ℕ → Bool) (v : Bool) :=
  ∀ x ∈ A, Same c x → c x.lo = v

lemma select_colors (arc : ArcBits n c) (h : StarPlan n s L R Z) :
    ∃ a b : Bool, Forces (L ∪ Z) c a ∧ Forces (R ∪ Z) c b ∧
      (a ≠ b → (∃ x ∈ L, Same c x) ∧ (∃ y ∈ R, Same c y)) := by
  by_cases l : ∃ x ∈ L ∪ Z, Same c x
  · obtain ⟨x,p,t⟩ := l
    have lc : Forces (L ∪ Z) c (c x.lo) := by
      exact fun _ v e => same_color arc h.first v p e t
    by_cases r : ∃ y ∈ R ∪ Z, Same c y
    · obtain ⟨y,q,u⟩ := r
      have rc : Forces (R ∪ Z) c (c y.lo) := by
        exact fun _ v e => same_color arc h.last v q e u
      refine ⟨_,_,lc,rc,fun ne => ⟨⟨x,?_,t⟩,⟨y,?_,u⟩⟩⟩
      · exact p.resolve_right (fun g => ne (rc _ (.inr g) t))
      exact q.resolve_right (fun g => ne (lc _ (.inr g) u).symm)
    exact ⟨_,_,lc,fun y v e => (r ⟨y,v,e⟩).elim,fun k => (k rfl).elim⟩
  have free : ∀ a, Forces (L ∪ Z) c a := fun _ x v e => (l ⟨x,v,e⟩).elim
  by_cases r : ∃ y ∈ R ∪ Z, Same c y
  · obtain ⟨y,q,u⟩ := r
    exact ⟨_,_,free (c y.lo),fun _ v e => same_color arc h.last v q e u,
      fun k => (k rfl).elim⟩
  exact ⟨false,false,free _,fun y v e => (r ⟨y,v,e⟩).elim,fun k => (k rfl).elim⟩

lemma two_bits {a b c : Bool} (l : a ≠ b) (r : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma forced_sides (arc : ArcBits n c) (h : StarPlan n s L R Z)
    (p : x ∈ L) (q : y ∈ R) (r : z ∈ Z)
    (u : Same c x) (v : Same c y) (ne : c x.lo ≠ c y.lo) :
    c z.lo = c x.lo ∧ c z.hi = c y.lo := by
  have a := h.first.2 x (.inl p) z (.inr r)
  have b := h.last.2 y (.inl q) z (.inr r)
  have m := h.through _ r
  have k := h.low _ p
  have w := h.high _ q
  have g := h.last.1 y (.inl q)
  have yo := y.ordered
  have xo := x.ordered
  unfold SeamMeet Meet at a b
  have low : x.lo ≤ z.lo ∧ z.lo ≤ x.hi := by omega
  have high : y.lo ≤ z.hi ∧ z.hi ≤ y.hi := by omega
  constructor
  · by_contra n
    have zc : c z.lo = c y.lo := two_bits (Ne.symm n) ne
    exact n (arc.2 x.lo z.lo x.hi y.lo low.1 low.2 (k.trans w) (by omega) ⟨u,zc⟩).symm
  by_contra n
  have zc : c x.lo = c z.hi := two_bits ne.symm (Ne.symm n)
  exact ne (arc.2 x.lo y.lo z.hi y.hi (by omega) high.1 high.2 g ⟨zc,v⟩)

lemma bit_path (p q a : Bool) (h : p = q → p = a) :
    delta p a + delta a q = delta p q := by
  cases p <;> cases q <;> cases a <;> simp_all [delta]

lemma extension (arc : ArcBits n c) (h : StarPlan n s L R Z) : ∃ a b, StarCheck c L R Z a b := by
  obtain ⟨a,b,l,r,draw⟩ := select_colors arc h
  refine ⟨a,b,fun x p => bit_path _ _ _ (l x (.inl p)),
    fun y q => bit_path _ _ _ (r y (.inl q)),fun z k => ?_⟩
  by_cases eq : a = b
  · subst b
    have d : delta a a = 0 := by simp [delta]
    rw [d,add_zero]
    exact bit_path _ _ _ (l z (.inr k))
  obtain ⟨⟨x,p,u⟩,⟨y,q,v⟩⟩ := draw eq
  have lc := l x (.inl p) u
  have rc := r y (.inl q) v
  obtain ⟨i,j⟩ := forced_sides arc h p q k u v (by rwa [lc,rc])
  simp [i,j,lc,rc,delta]

end
end CoopVerify
