module

public import SampledNetwork.Roles

set_option autoImplicit false

@[expose] public section

namespace SampledNetwork
open Relation Finset
open scoped Classical BigOperators

noncomputable section

variable {V W X : Type} [Fintype V] [Fintype W]
  {N : Network V X} {M : Network W X} {u v w x y z a b c p q : V}
  {S : Finset X} {s t : V → V}

variable {i j k l d : X} {τ : V → ℕ}
open Network

namespace Frontier
variable {F : Frontier N S} {h r : V}


lemma Pair.unique (a : F.Pair s i j) (b : F.Pair s i k) (hj : j ∈ S) (hk : k ∈ S)
    (ij : i ≠ j) (ik : i ≠ k) : j = k := by
  by_contra ne
  exact Trip.exclude (a _ hk ik ne) F.net (b _ hj ij (Ne.symm ne))

lemma Two.pair (C : F.Two i j p) (s : V → V) : F.Pair s i j := by
  intro k hk ik jk
  refine ⟨p,(F.direct C.iS C.pi s).1,(F.direct C.jS C.pj s).1,?_⟩
  intro r
  rcases r.cases_head with eq|⟨v,a,d⟩
  · exact (F.under C.pi (F.here C.iS)).2 k hk eq.symm
  rcases C.which a.1 with rfl|rfl
  · exact ik (F.unique C.iS hk (down_above d))
  exact jk (F.unique C.jS hk (down_above d))

lemma Bent.pair (C : F.Bent i j p q h) (sel : s h = p) : F.Pair s i j := by
  intro k hk ik jk
  refine ⟨p,(F.via C.iS C.r C.hi (s := s) ⟨C.ph,fun _ => sel⟩).1,(F.direct C.jS C.pj s).1,?_⟩
  intro r
  rcases r.cases_head with eq|⟨v,a,d⟩
  · exact (F.under C.pj (F.here C.jS)).2 k hk eq.symm
  rcases C.which a.1 with rfl|rfl
  · exact ik (F.single_child C.r C.hi C.iS hk d)
  exact jk (F.unique C.jS hk (down_above d))

lemma Pair.swap (a : F.Pair s i j) : F.Pair s j i :=
  fun _ hk jk ik => Trip.swap (a _ hk ik jk)

lemma Bent.first (C : F.Bent i j p q h) : ∃ s, N.legalSwitch s ∧ F.Pair s i j := by
  obtain ⟨s,hs⟩ := N.choose_switch
  exact ⟨_,update_legal hs C.ph,C.pair (Function.update_self ..)⟩

lemma Bent.move_path (C : F.Bent i j p q h) (hk : k ∈ S) (ik : i ≠ k)
    (same : ∀ v, v ≠ h → s v = t v) (a : N.Down s u (F.tip k)) :
    N.Down t u (F.tip k) := by
  induction a using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x y b r ih =>
    have ne : y ≠ h := by rintro rfl; exact ik (F.single_child C.r C.hi C.iS hk r)
    exact .head ⟨b.1,fun n => (same y ne).symm.trans (b.2 n)⟩ ih

lemma Bent.move (C : F.Bent i j p q h) (hk : k ∈ S) (hl : l ∈ S) (hd : d ∈ S)
    (ik : i ≠ k) (il : i ≠ l) (id : i ≠ d) (a : F.T s k l d) (_e : N.arc v h) :
    F.T (Function.update s h v) k l d := by
  have same (x : V) (ne : x ≠ h) : s x = Function.update s h v x := by simp [ne]
  obtain ⟨u,b,c,f⟩ := a
  exact ⟨u,C.move_path hk ik same b,C.move_path hl il same c,
    fun g => f (C.move_path hd id (fun x ne => (same x ne).symm) g)⟩

lemma Bent.side_witness (C : F.Bent i j p q h) :
    ∃ l ∈ S, i ≠ l ∧ j ≠ l ∧ ∀ s, s h = q → N.Down s q (F.tip i) ∧
      N.Down s q (F.tip l) ∧ ¬N.Down s q (F.tip j) := by
  obtain ⟨v,b,o,_⟩ := F.sister C.r C.qh
  have hq := F.under C.qh (F.closed C.hi (F.here C.iS))
  obtain ⟨l,hl,f⟩ := F.end_of_line ((F.full hq.1 hq.2).2 _ b)
  have dl (s : V → V) : N.Down s q (F.tip l) := .head (legal_edge b o s) (line_down s f)
  have no (s : V → V) : ¬ N.Down s q (F.tip j) := by
    intro e
    rcases F.net.core.down_last (F.pin C.jS C.pj s) e with eq|e
    · exact hq.2 _ C.jS eq.symm
    exact F.sync.separate F.net C.qh C.ph C.r C.pq.symm (down_above e)
  have jl : j ≠ l := fun eq => no id (eq.symm ▸ dl id)
  have il : i ≠ l := by
    rintro rfl
    let t := Function.update id h q
    have d : N.switchArcs t q h := ⟨C.qh,fun _ => Function.update_self ..⟩
    have eq := F.same_child d (legal_edge b o t) (F.direct C.iS C.hi t).1 (line_down t f)
    exact absurd (show N.indegree h = 2 from C.r) (by rw [eq,o]; decide)
  exact ⟨l,hl,il,jl,fun s sel =>
    ⟨(F.via C.iS C.r C.hi ⟨C.qh,fun _ => sel⟩).1,dl s,no s⟩⟩

lemma Bent.other (C : F.Bent i j p q h) (sel : s h = q) : ¬ F.Pair s j i := by
  obtain ⟨l,hl,il,jl,aux⟩ := C.side_witness
  obtain ⟨a,b,c⟩ := aux _ sel
  intro pair
  exact Trip.exclude (pair.swap _ hl il jl) F.net ⟨q,a,b,c⟩

def Seen (F : Frontier N S) (i j k : X) := ∃ s, N.legalSwitch s ∧ F.T s i j k

def Transfer (F : Frontier N S) (i j k : X) :=
  ∀ l ∈ S, i ≠ l → j ≠ l → k ≠ l → F.Seen j l k → F.Seen i l k

structure Signal (F : Frontier N S) (i j k : X) : Prop where
  iS : i ∈ S
  jS : j ∈ S
  kS : k ∈ S
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  split : ∀ s, N.legalSwitch s → F.Pair s i j ∨ F.Pair s i k
  left : ∃ s, N.legalSwitch s ∧ F.Pair s i j
  right : ∃ s, N.legalSwitch s ∧ F.Pair s i k
  from_j : F.Transfer i j k
  from_k : F.Transfer i k j

lemma Signal.flip (a : F.Signal i j k) : F.Signal i k j :=
  ⟨a.iS,a.kS,a.jS,a.ik,a.ij,a.jk.symm,fun s hs => (a.split s hs).symm,
    a.right,a.left,a.from_k,a.from_j⟩

lemma Fan.transfer (C : F.Fan i j k p q h) : F.Transfer i j k := by
  rintro l hl il jl _ ⟨s,hs,z⟩
  obtain ⟨u,a,b,c⟩ := C.move C.jS hl C.kS C.ij il C.ik z C.ph
  refine ⟨_,update_legal hs C.ph,u,?_,b,c⟩
  exact ((F.direct C.jS C.pj _).2 l hl jl u a b).trans
    (F.via C.iS C.r C.hi ⟨C.ph,fun _ => Function.update_self ..⟩).1

lemma Fan.signal (C : F.Fan i j k p q h) : F.Signal i j k :=
  ⟨C.iS,C.jS,C.kS,C.ij,C.ik,C.jk,fun _ hs =>
    (C.chosen hs).imp C.pair C.flip.pair,C.first,C.flip.first,C.transfer,C.flip.transfer⟩

lemma Signal.choices (a : F.Signal i j k) (hs : N.legalSwitch s) (hl : l ∈ S)
    (il : i ≠ l) (pair : F.Pair s i l) : l = j ∨ l = k :=
  (a.split _ hs).imp (fun b => pair.unique b hl a.jS il a.ij)
    (fun b => pair.unique b hl a.kS il a.ik)

lemma Signal.not_side (a : F.Signal i j k) (C : F.Bent j i p q h) : False := by
  obtain ⟨s,hs⟩ := N.choose_switch
  let t := Function.update s h q
  have pick : t h = q := Function.update_self ..
  have ht := update_legal hs C.qh
  have pk := (a.split t ht).resolve_left (C.other pick)
  obtain ⟨l,hl,jl,il,right⟩ := C.side_witness
  obtain ⟨qj,ql,qi⟩ := right t pick
  have qk := Trip.separate (pk j a.jS a.ij a.jk.symm) F.net qj qi
  have kl : k ≠ l := fun e => qk (e.symm ▸ ql)
  obtain ⟨r,hr,seen⟩ := a.from_j l hl il jl kl ⟨t,ht,q,qj,ql,qk⟩
  have atq := C.move a.iS hl a.kS a.ij.symm jl a.jk seen C.qh
  have pair := (a.split _ (update_legal hr C.qh)).resolve_left
    (C.other (Function.update_self ..))
  exact Trip.exclude (pair _ hl il kl) F.net atq

end Frontier

end

end SampledNetwork
