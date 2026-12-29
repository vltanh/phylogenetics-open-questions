module

public import CoupledClusters.Ports

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row}
variable {i j k c d x : ℕ} {a b z : V} {U S B D E J : Finset V} {F : Family}
variable {T : Plan P K} {keep : ℕ → Bool → Prop} {s : Bool}

def allKeep (_ : ℕ) (_ : Bool) := True
def rowKeep (K : Template) (t : Row) (i : ℕ) (s : Bool) := K.choice t i = s

lemma valuation {α : Type} (T : Plan P K) (f : ℕ → α) (g : ℕ → Finset V → α) :
    ∃ val : V → α, (∀ c, val (plug c) = f c) ∧
      ∀ c D, Entry T c D → val (localV c D) = g c D := by
  have ex (a : V) : ∃ x, (∀ c, a = plug c → x = f c) ∧
      ∀ c D, Entry T c D → a = localV c D → x = g c D := by
    by_cases m : ∃ c, a = plug c
    · obtain ⟨c,rfl⟩ := m
      exact ⟨f c,fun d e => congrArg f (plug_eq.mp e),
        fun _ _ _ e => (plug_local e).elim⟩
    by_cases n : ∃ c D, Entry T c D ∧ a = localV c D
    · obtain ⟨c,D,h,rfl⟩ := n
      refine ⟨g c D,fun _ e => (local_plug e).elim,?_⟩
      intro d E k e
      obtain ⟨rfl,rfl⟩ := h.eq k e
      rfl
    exact ⟨f 0,fun c e => (m ⟨c,e⟩).elim,fun c D h e => (n ⟨c,D,h,e⟩).elim⟩
  exact ⟨fun a => (ex a).choose,fun _ => (ex _).choose_spec.1 _ rfl,
    fun _ _ h => (ex _).choose_spec.2 _ _ h rfl⟩

lemma wiring_height (T : Plan P K) :
    ∃ d : V → ℕ, ∀ e ∈ (wired T).arcs, d e.1 < d e.2 := by
  let R := range (K.rank+1)
  obtain ⟨n,_,max⟩ := exists_max_image R (fun c => (symbols P K c).card)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  let M := (symbols P K n).card
  have bound {c D} (h : Entry T c D) : D.card ≤ M :=
    (card_le_card h.inclusion).trans (max c (mem_range.mpr (Nat.lt_succ_of_le h.1)))
  obtain ⟨d,p,q⟩ := valuation T (fun c => c * (M+2)) (fun c D => c * (M+2) + (M-D.card+1))
  refine ⟨d,?_⟩
  rintro ⟨a,b⟩ h
  change d a < d b
  rcases mem_wiring.mp h with ⟨c,m,rfl,rfl⟩|⟨c,D,E,hD,he,k,rfl,rfl⟩|⟨j,j0,jk,s,_,rfl,rfl⟩
  · rw [p,q _ _ (root_valid T m)]
    omega
  · rw [q _ _ hD,q _ _ ⟨hD.1,he⟩]
    have le := bound hD
    have lt := card_lt_card k.1
    omega
  rw [port,q _ _ (port_valid T j0 jk s),p]
  have le := Nat.mul_le_mul_right (M+2) (T.layout.donor _ j0 jk s)
  rw [Nat.succ_mul] at le
  omega

lemma tip_valid (T : Plan P K) (hx : x ∈ P.taxa) : Entry T (K.home x) {Sum.inl x} :=
  ⟨T.layout.home _ hx,(T.sound _ (T.layout.home _ hx)).tips _ (sym_tip.mpr ⟨hx,rfl⟩)⟩

lemma plug_degree (T : Plan P K) (hc : c ≤ K.rank) :
    (pre (wired T).arcs (plug c)).card ≤ 2 ∧
      ((pre (wired T).arcs (plug c)).card = 0 ↔ plug c = (wired T).root) := by
  have eq : pre (wired T).arcs (plug c) =
      if 0 < c then {port K c false,port K c true} else ∅ := by
    ext a
    change a ∈ pre (wiring T allKeep) (plug c) ↔ _
    rw [plug_in hc]
    by_cases h : 0 < c <;> simp [allKeep,h]
  rw [eq]
  change _ ∧ (_ ↔ plug c = plug 0)
  rw [plug_eq]
  split
  next p =>
    refine ⟨card_le_two,?_⟩
    have pos : 0 < ({port K c false,port K c true} : Finset V).card :=
      card_pos.mpr ⟨_,mem_insert_self _ _⟩
    omega
  next p => simp [Nat.eq_zero_of_not_pos p]

lemma local_degree (h : Entry T c D) :
    (post (wired T).arcs (localV c D)).card ≤ 2 ∧
      ((post (wired T).arcs (localV c D)).card = 0 ↔ localV c D ∈ tips P.taxa) := by
  by_cases big : 2 ≤ D.card
  · obtain ⟨E,he,J,hj,dis,eq⟩ := (T.sound _ h.1).split _ h.2 big
    rw [show (wired T).arcs = wiring T allKeep from rfl,branch_out h big he hj dis eq]
    refine ⟨card_le_two,iff_of_false ?_ ?_⟩
    · exact ne_of_gt (card_pos.mpr ⟨_,mem_insert_self _ _⟩)
    intro m
    obtain ⟨x,_,e⟩ := tip_form m
    rw [local_label.mp e,card_singleton] at big
    omega
  obtain ⟨a,rfl⟩ := card_eq_one.mp
    (Nat.le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge big)) (card_pos.mpr h.nonempty))
  have m := h.inclusion (mem_singleton_self a)
  rcases symbol_cases m with ⟨x,hx,_,rfl⟩|⟨j,p,q,s,rfl,rfl⟩
  · rw [show (wired T).arcs = wiring T allKeep from rfl,label_out h]
    simp [hx]
  change (post (wiring T allKeep) (port K j s)).card ≤ 2 ∧
    ((post (wiring T allKeep) (port K j s)).card = 0 ↔ _)
  rw [port_out _ p q]
  simp only [allKeep,↓reduceIte,card_singleton]
  refine ⟨by decide,iff_of_false (by decide) ?_⟩
  intro m
  obtain ⟨x,_,e⟩ := tip_form m
  exact nomatch singleton_inj.mp (local_label.mp e)

lemma wired_loose (T : Plan P K) : Loose (wired T) P.taxa := by
  refine ⟨fun _ m => mem_product.mp (mem_filter.mp m).1,?_,?_,
    plug_mem T (Nat.zero_le _),wiring_height T,?_,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := tip_form ha
    exact label_local ▸ (tip_valid T hx).mem
  · intro x h
    rcases point_cases h with ⟨_,_,e⟩|⟨_,_,m,k⟩
    · exact nomatch e
    exact (m.tip (local_label.mp k.symm)).1
  · intro u hu
    rcases point_cases hu with ⟨c,hc,rfl⟩|⟨c,D,h,rfl⟩
    · exact plug_degree T hc
    rw [show (wired T).arcs = wiring T allKeep from rfl,local_one h]
    exact ⟨by decide,iff_of_false (by decide) local_plug⟩
  · intro u hu
    rcases point_cases hu with ⟨c,hc,rfl⟩|⟨c,D,h,rfl⟩
    · rw [show (wired T).arcs = wiring T allKeep from rfl,plug_out T hc,card_singleton]
      exact ⟨by decide,iff_of_false (by decide) (by simp [tips,plug])⟩
    exact local_degree h
  intro u hu m
  rcases point_cases hu with ⟨c,hc,rfl⟩|⟨c,D,h,rfl⟩
  · rw [show (wired T).arcs = wiring T allKeep from rfl,plug_out T hc,card_singleton]
  rw [show (wired T).arcs = wiring T allKeep from rfl,local_one h] at m
  omega

lemma wired_rank (T : Plan P K) : rank (wired T) ≤ K.rank := by
  rw [(wired_loose T).rank_eq]
  let R := (range (K.rank+1)).erase 0
  have size : R.card = K.rank := by
    rw [show R = _ from rfl,card_erase_of_mem (mem_range.mpr (Nat.succ_pos _)),card_range]
    rfl
  refine le_trans ?_ size.le
  apply card_le_card_of_surjOn plug
  intro a ha
  obtain ⟨m,h⟩ := mem_filter.mp ha
  rcases point_cases m with ⟨c,hc,rfl⟩|⟨c,D,g,rfl⟩
  · refine ⟨c,mem_erase.mpr ⟨?_,mem_range.mpr (Nat.lt_succ_of_le hc)⟩,rfl⟩
    intro e
    subst c
    have z := (wired_loose T).zero
    change (pre (wired T).arcs (plug 0)).card = 0 at z
    omega
  rw [show (wired T).arcs = wiring T allKeep from rfl,local_one g] at h
  omega

lemma wired_switch (T : Plan P K) (t : Row) : switching (wired T) (wiring T (rowKeep K t)) := by
  constructor
  · rintro ⟨a,b⟩ h
    change (a,b) ∈ wiring T allKeep
    apply mem_wiring.mpr
    rcases mem_wiring.mp h with g|g|⟨i,p,q,s,_,e,k⟩
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    exact Or.inr (Or.inr ⟨i,p,q,s,trivial,e,k⟩)
  intro a ha h
  rcases point_cases ha with ⟨c,hc,rfl⟩|⟨c,D,g,rfl⟩
  · have pos : 0 < c := Nat.pos_of_ne_zero (fun e => h (e ▸ rfl))
    refine card_eq_one.mpr ⟨port K c (K.choice t c),?_⟩
    ext a
    rw [plug_in hc]
    simp [pos,rowKeep]
  exact local_one g _

end
end CoupledClustersChallenge
