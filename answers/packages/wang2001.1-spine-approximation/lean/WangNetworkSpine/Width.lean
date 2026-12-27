module

public import WangNetworkSpine.Plain

set_option autoImplicit false

@[expose] public section

namespace WangNetworkSpineChallenge
noncomputable section
open Finset
open scoped Classical

variable {n m k h r : ℕ} {M : Matrix n m} {P Q R C : Sites m}
  {F S U T A B : Finset (Sites m)} {x y : Fin m}

variable {N : Network n m} {a b c d v w : Fin N.size} {E : Finset (Fin N.size)}

def marked (N : Network n m) (C P : Sites m) (t : Fin N.size) :=
  ∃ a, N.state a ∩ C = P ∧ Plain N a t

lemma marked.unique (h : Realizes N M) (p : P ∈ peak T) (q : Q ∈ peak T)
    (u : marked N C P v) (w : marked N C Q v) : P = Q := by
  obtain ⟨a,d,r⟩ := u
  obtain ⟨b,e,s⟩ := w
  rcases r.compare s with t|t
  · exact (peak_iff.mp p).2.2 Q (peak_sub q)
      (d.ge.trans ((inter_subset_inter_right (t.mono h)).trans e.le))
  · exact ((peak_iff.mp q).2.2 P (peak_sub p)
      (e.ge.trans ((inter_subset_inter_right (t.mono h)).trans d.le))).symm

lemma peak_count (h : Realizes N M)
    (u : ∀ P ∈ peak T, ∃ v ∈ E, marked N C P v) : (peak T).card ≤ E.card := by
  choose f hf hg using u
  rw [← card_attach]
  apply card_le_card_of_injOn (fun x => f x.val x.property)
  · exact fun x _ => hf _ x.property
  · intro a _ b _ e
    change f a.val a.property = f b.val b.property at e
    apply Subtype.ext
    have t := hg _ a.property
    rw [e] at t
    exact marked.unique h a.property b.property t (hg _ b.property)

lemma Live.location (h : Realizes N M) (e : Live N C E S) (sh : shared S)
    (p : P ∈ S) (n : P ≠ ∅) :
    (∃ v ∈ E ∪ incoming N, marked N C P v) ∨
    (∃ Q ∈ peak S, Q ≠ P ∧ P ⊆ Q ∧ ∀ v, N.state v ∩ C = Q → marked N C P v) := by
  obtain ⟨v,y,live⟩ := e _ p
  obtain ⟨a,path,d,t|⟨x,b,g⟩⟩ := arrive h y n
  · exact .inl ⟨a,mem_union_left _ (live a t path),a,d,.refl⟩
  by_cases t : ∃ v ∈ incoming N, Plain N a v
  · obtain ⟨v,v',w⟩ := t
    exact .inl ⟨v,mem_union_right _ v',a,d,w⟩
  have j (Q) (v) (q : N.state v ∩ C = Q) (l : x ∈ Q) : Plain N a v :=
    (meet h g (mem_inter.mp (q.ge l)).1).resolve_right t
  obtain ⟨R,r,u,w⟩ := sh _ p _ b
  obtain ⟨i,f,_⟩ := e _ r
  have z : P ⊆ R := d.ge.trans ((inter_subset_inter_right ((j R i f w).mono h)).trans f.le)
  obtain ⟨Q,q,l⟩ := peak_above r (ne_empty_iff_nonempty.mpr ⟨x,w⟩)
  exact .inr ⟨Q,q,fun k => u (Subset.antisymm (l.trans k.le) z),z.trans l,fun v g =>
    ⟨a,d,j Q v g (l w)⟩⟩

lemma Live.top (h : Realizes N M) (e : Live N C E S) (sh : shared S) (p : P ∈ peak S) :
    ∃ v ∈ E ∪ incoming N, marked N C P v := by
  rcases e.location h sh (peak_sub p) (peak_iff.mp p).2.1 with y|⟨Q,t,u,l,_⟩
  · exact y
  · exact (u ((peak_iff.mp p).2.2 Q (peak_sub t) l).symm).elim

lemma layer_width (h : Realizes N M) (e : Live N C E S) (sh : shared S) (u : T ⊆ S) :
    (peak T).card ≤ E.card + 2 * cost N := by
  refine le_trans (peak_count (C := C) (E := E ∪ incoming N) h ?_)
    ((card_union_le _ _).trans (Nat.add_le_add_left (incoming_max N) _))
  intro P p
  rcases e.location h sh (u (peak_sub p)) (peak_iff.mp p).2.1 with y|⟨Q,q,_,_,g⟩
  · exact y
  · obtain ⟨v,t,a,d,r⟩ := e.top h sh q
    obtain ⟨b,f,s⟩ := g _ d
    exact ⟨v,t,b,f,s.join r⟩

lemma layer_cost (h : Realizes N M) (e : Live N C E S) (sh : shared S) :
    stepCost S ≤ 3 * (E.card + 2 * cost N) := by
  have a := layer_width h e sh (Subset.refl S)
  have b := layer_width h e sh residue_sub
  have c := layer_width h e sh (residue_sub.trans residue_sub)
  unfold stepCost
  omega

end
end WangNetworkSpineChallenge
