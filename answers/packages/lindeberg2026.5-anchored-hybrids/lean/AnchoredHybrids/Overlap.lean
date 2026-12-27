module

public import AnchoredHybrids.Block
public import AnchoredHybrids.Lower

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {I X V : Type*} [Fintype I] [DecidableEq I] [PartialOrder I] [DecidableLE I]
  [DecidableEq V] {g : DAG V} {row : I ↪ V} {i j k : I} {v w : V} {P : V → Prop}

def LocalTops (g : DAG V) (row : I ↪ V) :=
  ∀ i j, ∃ r, Descends g r (row i) ∧ Descends g r (row j)

lemma desc_survives {a b : V} (h : SingleDelete P) (hw : ¬ P w)
    (p : Descends g a b) (hn : ¬ Descends g a w) : Walk g P a b := by
  refine directed_walk p ?_
  intro z he _
  exact h.keep hw (fun k => hn (k ▸ he))

lemma asc_survives {a b : V} (h : SingleDelete P) (hw : ¬ P w)
    (p : Descends g a b) (hn : ¬ Descends g w b) : Walk g P a b := by
  refine directed_walk p ?_
  intro z _ he
  exact h.keep hw (fun k => hn (k ▸ he))

lemma common_walk {a b c : V} (p : Descends g c a) (q : Descends g c b)
    (h : ∀ z, Descends g z a ∨ Descends g z b → P z) : Walk g P a b := by
  exact (directed_walk p (fun z _ hz => h z (.inl hz))).flip.join
    (directed_walk q (fun z _ hz => h z (.inr hz)))

lemma row_peers (ha : AllIncomparable I)
    (hr : ∀ i, ActualSignature g row (row i) = Principal i)
    (ht : LocalTops g row) (l : Descends g (row i) v) (r : Descends g (row j) v) :
    Together g (row i) (row j) := by
  intro P h hi hj
  by_cases htop : ∀ z, Descends g z (row i) ∨ Descends g z (row j) → P z
  · obtain ⟨t,u,w⟩ := ht i j
    exact common_walk u w htop
  push Not at htop
  obtain ⟨z,hz,hdel⟩ := htop
  have safe (k : I) (hk : P (row k)) : ¬ Descends g (row k) z := by
    intro pk
    apply hdel
    have pz : Descends g z (row k) := by
      rcases hz with hz | hz
      · exact (row_incmp ha hr (down pk hz)).symm ▸ hz
      · exact (row_incmp ha hr (down pk hz)).symm ▸ hz
    exact antisymm_down pk pz ▸ hk
  exact (desc_survives h hdel l (safe i hi)).join
    (desc_survives h hdel r (safe j hj)).flip

lemma row_chain {m : X → Finset I} {tip : X → V}
    (ha : AllIncomparable I) (hr : ∀ i, ActualSignature g row (row i) = Principal i)
    (ht : LocalTops g row) (hx : ∀ x, ActualSignature g row (tip x) = m x)
    (chain : ReflTransGen (Overlap m) i j) : Together g (row i) (row j) := by
  intro P h hi hj
  by_cases all : ∀ k, P (row k)
  · clear hj
    induction chain with
    | refl => exact .refl
    | @tail u v _ e ih =>
      obtain ⟨x,hux,hvx⟩ := e
      rw [← hx x,in_sig] at hux hvx
      exact ih.join (row_peers ha hr ht hux hvx P h (all u) (all v))
  push Not at all
  obtain ⟨k,hk⟩ := all
  obtain ⟨t,l,r⟩ := ht i j
  have safe (a : I) (hp : P (row a)) : ¬ Descends g (row k) (row a) :=
    fun e => hk ((row_incmp ha hr e).symm ▸ hp)
  exact (asc_survives h hk l (safe i hi)).flip.join (asc_survives h hk r (safe j hj))

lemma highest_peer (ha : AllIncomparable I)
    (hr : ∀ i, ActualSignature g row (row i) = Principal i)
    (ht : LocalTops g row) (hv : Highest g row v) (hi : Descends g (row i) v) :
    Together g v (row i) := by
  intro P h hp hq
  by_cases all : ∀ w, Descends g (row i) w → Descends g w v → P w
  · exact (directed_walk hi all).flip
  push Not at all
  obtain ⟨w,_,hw,hd⟩ := all
  have skip : ∃ j, Descends g (row j) v ∧ ¬ Descends g (row j) w := by
    by_contra! hn
    have he : w = v := by
      apply hv _ hw
      ext j
      rw [in_sig,in_sig]
      exact ⟨fun p => down p hw,hn j⟩
    exact hd (he ▸ hp)
  obtain ⟨j,hj,hskip⟩ := skip
  have pk : P (row j) := h.keep hd (by rintro he; rw [he] at hskip; exact hskip .refl)
  exact (desc_survives h hd hj hskip).flip.join (row_peers ha hr ht hj hi P h pk hq)

end Proof

end AnchoredHybridsDraft
