module

public import SampledNetwork.Frontier

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}

variable {i j : X} {τ : V → ℕ}
namespace Network


inductive Exit (N : Network V X) : V → V → Prop where
  | last {v : V} : ¬N.retic v → N.Exit v v
  | next {u v w : V} : N.retic u → N.arc u v → N.Exit v w → N.Exit u w

lemma Exit.tip (a : N.Exit u v) : ¬N.retic v := by
  induction a with
  | last n => exact n
  | next _ _ _ ih => exact ih

lemma Exit.path (a : N.Exit u v) : N.Above u v := by
  induction a with
  | last _ => exact .refl
  | next _ b _ ih => exact .head b ih

lemma Exit.identity (a : N.Exit u v) (n : ¬N.retic u) : u = v := by
  cases a with
  | last _ => rfl
  | next b _ _ => exact (n b).elim

lemma Exit.opening (a : N.Exit u v) (e : N.arc p u) :
    ∃ q, ReflTransGen (fun x y => N.arc x y ∧ N.retic y) p q ∧ N.arc q v := by
  induction a generalizing p with
  | last _ => exact ⟨p,.refl,e⟩
  | next n b _ ih =>
    obtain ⟨q,f,g⟩ := ih b
    exact ⟨q,.head ⟨e,n⟩ f,g⟩

lemma skel_iff : N.skeletonArc u v ↔ ¬N.retic u ∧ ∃ y, N.arc u y ∧ N.Exit y v := by
  constructor
  · rintro ⟨n,m,w,e,b⟩
    refine ⟨n,?_⟩
    clear n
    induction e using ReflTransGen.head_induction_on with
    | refl => exact ⟨_,b,.last m⟩
    | head c _ ih =>
      obtain ⟨_,a,k⟩ := ih
      exact ⟨_,c.1,.next c.2 a k⟩
  rintro ⟨n,y,b,e⟩
  exact ⟨n,e.tip,e.opening b⟩

lemma skeletonArc.path (a : N.skeletonArc u v) : N.Above u v := by
  obtain ⟨_,_,b,e⟩ := skel_iff.mp a
  exact .head b e.path

lemma skeletonArc.ne (a : N.skeletonArc u v) (h : N.binary) : u ≠ v := by
  obtain ⟨_,_,b,e⟩ := skel_iff.mp a
  rintro rfl
  exact h.no_return b e.path

lemma above_line (a : N.Above x z) (e : N.Line y z) : N.Above x y ∨ N.Line y x := by
  induction e with
  | refl => exact .inl a
  | tail r b ih =>
    rcases a.cases_tail with eq|⟨w,l,c⟩
    · exact .inr (eq ▸ r.tail b)
    rw [one_pa b.2 c b.1] at l
    exact ih l

lemma down_line (a : N.Down s x z) (e : N.Line y z) : N.Down s x y ∨ N.Line y x := by
  induction e with
  | refl => exact .inl a
  | tail r b ih =>
    rcases a.cases_tail with eq|⟨w,l,c⟩
    · exact .inr (eq ▸ r.tail b)
    rw [one_pa b.2 c.1 b.1] at l
    exact ih l

namespace binary
variable (h : N.binary)
include h

lemma root_solid : ¬N.retic N.root := by simp [retic,h.2.2.1]
lemma leaf_solid (i : X) : ¬N.retic (N.leaf i) := by simp [retic,h.leaf_in]

lemma visible (n : ¬N.retic u) : ∃ i, N.Line u (N.leaf i) := by
  let A := univ.filter (N.Line u)
  obtain ⟨x,hx,ma⟩ := A.exists_max_image (fun w => (univ.filter (N.Above · w)).card)
    (show A.Nonempty from ⟨u,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩)
  have e := (mem_filter.mp hx).2
  by_cases o : N.outdegree x = 0
  · obtain ⟨i,rfl⟩ := (h.leaf_iff _).mp o
    exact ⟨i,e⟩
  have normal : ¬N.retic x := by
    rcases e.cases_tail with eq|⟨_,_,b⟩
    · exact eq.symm ▸ n
    simp [retic,b.2]
  obtain ⟨v,b,m⟩ := h.tree_arc normal (Nat.pos_of_ne_zero o)
  exact (not_le.mpr (h.ancestry b) (ma v (mem_filter.mpr ⟨mem_univ _,e.tail ⟨b,m⟩⟩))).elim

lemma exit (u : V) : ∃ v, N.Exit u v := by
  induction u using (measure (fun x => Fintype.card V -
      (univ.filter (N.Above · x)).card)).wf.induction with
  | h u ih =>
    by_cases n : N.retic u
    · have pos := card_pos.mp (show 0 < (N.ch u).card by rw [ch_card,h.retic_out n]; decide)
      obtain ⟨v,m⟩ := pos
      have b := mem_ch.mp m
      have bound : (univ.filter (N.Above · v)).card ≤ Fintype.card V := card_le_univ _
      have lt := h.ancestry b
      obtain ⟨z,a⟩ := ih v (by
        change Fintype.card V - (univ.filter (N.Above · v)).card <
          Fintype.card V - (univ.filter (N.Above · u)).card
        omega)
      exact ⟨_,.next n b a⟩
    exact ⟨_,.last n⟩

lemma directed (a : N.Exit u v) (n : ¬N.retic w) (d : N.Above u w) : N.Above v w := by
  induction a with
  | last _ => exact d
  | next r b _ ih =>
    rcases d.cases_head with eq|⟨z,e,f⟩
    · exact (n (eq ▸ r)).elim
    rw [one_ch (h.retic_out r) e b] at f
    exact ih f

lemma selected (a : N.Exit u v) (n : ¬N.retic w) (d : N.Down s u w) :
    N.Down s u v ∧ N.Down s v w := by
  induction a with
  | last _ => exact ⟨.refl,d⟩
  | next r b _ ih =>
    rcases d.cases_head with eq|⟨z,e,f⟩
    · exact (n (eq ▸ r)).elim
    obtain rfl := one_ch (h.retic_out r) e.1 b
    have k := ih f
    exact ⟨.head e k.1,k.2⟩

lemma binary_children (n : ¬N.retic u) (a : N.arc u v) :
    ∃ w, v ≠ w ∧ N.arc u w ∧ ∀ z, N.arc u z → z = v ∨ z = w := by
  have two : N.outdegree u = 2 := by
    by_cases eq : u = N.root
    · exact eq.symm ▸ h.root_out
    exact ((h.degrees eq (positive_out a)).resolve_right (fun e => n e.1)).2
  obtain ⟨r,t,ne,eq⟩ := card_eq_two.mp (show (N.ch u).card = 2 from two)
  have spec (z : V) : N.arc u z ↔ z = r ∨ z = t := by simp [← mem_ch,eq]
  rcases (spec _).mp a with rfl|rfl
  · exact ⟨t,ne,(spec _).mpr (.inr rfl),fun z => (spec z).mp⟩
  exact ⟨r,ne.symm,(spec _).mpr (.inl rfl),fun z b => ((spec z).mp b).symm⟩

lemma incompatible (a : N.arc u v) (o : N.indegree v = 1) (b : N.arc u w) (ne : v ≠ w) :
    ¬N.Above w v := by
  intro d
  rcases d.cases_tail with eq|⟨z,e,c⟩
  · exact ne eq
  rw [one_pa o c a] at e
  exact h.no_return b e

lemma distinct (n : ¬N.retic u) (a : N.arc u v) (b : N.arc u w)
    (ne : v ≠ w) (e : N.Exit v x) (f : N.Exit w y) : x ≠ y := by
  obtain ⟨r,c,o⟩ := h.tree_arc n (positive_out a)
  obtain ⟨z,_,_,spec⟩ := h.binary_children n a
  obtain rfl := (spec _ b).resolve_left ne.symm
  rintro rfl
  rcases spec r c with rfl|rfl
  · have eq := e.identity (by simp [retic,o])
    exact h.incompatible a o b ne (eq.symm ▸ f.path)
  have eq := f.identity (by simp [retic,o])
  exact h.incompatible b o a ne.symm (eq.symm ▸ e.path)

lemma last_strict (t : N.temporal τ) (a : N.Above u v) (ne : u ≠ v)
    (n : ¬N.retic v) : τ u < τ v := by
  rcases a.cases_tail with eq|⟨x,e,b⟩
  · exact (ne eq.symm).elim
  exact (t.mono e).trans_lt (t.step b ((h.child_cases b).resolve_right n))

lemma between (t : N.temporal τ) (a : N.skeletonArc u v)
    (e : N.Above u x) (f : N.Above x v) (n : ¬N.retic x) (ne : u ≠ x) : x = v := by
  obtain ⟨_,nv,q,g,b⟩ := a
  have same : τ u = τ q := by
    clear b
    induction g with
    | refl => rfl
    | tail _ a ih => exact ih.trans (t.flat a.1 a.2)
  rcases f.cases_tail with eq|⟨z,d,c⟩
  · exact eq.symm
  rw [one_pa ((h.child_cases b).resolve_right nv) c b] at d
  exact (not_lt.mpr (t.mono d) (same ▸ h.last_strict t e ne n)).elim

end binary
end Network

end

end SampledNetwork
