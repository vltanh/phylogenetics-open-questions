module

public import ReticulateTargets.Rows

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma Network.Link.sep (h : B.Link x H) : Disjoint (B.leaves.erase x) H.leaves := by
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨hn,hl⟩ := mem_erase.mp ha
  exact h.above (mem_leaf.mp hl).1 hn (mem_leaf.mp hb).1

lemma Network.Link.picked_top (h : B.Link x H) (hb : B.Binary) (ne : p.1 ≠ x) :
    (B.pick p).Link x H :=
  h.top_sub (hb.pick_nodes p) (hb.pick_keep h.hole (Ne.symm ne))

lemma Network.Link.picked_bottom (h : B.Link x H) (hh : H.Binary) (p : Pair) :
    B.Link x (H.pick p) := h.bottom_sub (hh.pick_nodes p)

lemma fill_empty (e : (B.fill x H).arcs = ∅) : H.arcs = ∅ := by
  exact eq_empty_of_forall_notMem fun _ ha => notMem_empty _
    (e ▸ show _ ∈ (B.fill x H).arcs from mem_union_right _ ha)

/-- Interleaving of the picks in an attachment with the remaining picks.
The outside row uses the placeholder x until the attachment has a winner. -/
inductive Factor : Network → ℕ → Network → List Pair → List Pair → List Pair → Prop
  | done {B : Network} {O : List Pair} (x y : ℕ) (h : MinimalReduction B O) :
      Factor B x (tip y) (O.map (act (Equiv.swap x y))) [] O
  | inside {B : Network} {x : ℕ} {H : Network} {p : Pair} {e : Arc} {S I O : List Pair} (hp : H.PickAt p e) (k : Factor B x (H.pick p) S I O) :
      Factor B x H (p::S) (p::I) O
  | outside {B : Network} {x : ℕ} {H : Network} {p : Pair} {e : Arc} {S I O : List Pair} (hp : B.PickAt p e) (ne : p.1 ≠ x) (nf : p.2 ≠ x)
      (k : Factor (B.pick p) x H S I O) : Factor B x H (p::S) I (p::O)

lemma Network.Link.factor (h : B.Link x H) (hb : B.Binary) (hh : H.Binary)
    (hs : MinimalReduction (B.fill x H) S) : ∃ I O, Factor B x H S I O := by
  induction S generalizing B H with
  | nil =>
    have he := fill_empty (show (B.fill x H).arcs = ∅ from hs.2.2)
    have hg := tip_of_empty he
    generalize hy : H.root = y at hg
    subst H
    rw [h.end_fill] at hs
    exact ⟨[],[],.done x y (minimal_empty hb (ren_arcs_empty.mp hs.2.2))⟩
  | cons p S ih =>
    by_cases he : H.arcs = ∅
    · have hg := tip_of_empty he
      generalize hy : H.root = y at hg
      subst H
      rw [h.end_fill] at hs
      let σ := Equiv.swap x y
      have hm := hs.rename (hb.ren σ) σ.symm
      rw [ren_symm] at hm
      have eq : ((p::S).map (act σ.symm)).map (act σ) = p::S := by
        rw [List.map_map]
        rw [show act σ ∘ act σ.symm = id from funext (fun a => act_symm σ.symm a),List.map_id]
      exact ⟨_,_,eq ▸ Factor.done x y hm⟩
    obtain ⟨e,hp⟩ := hs.first
    have rest := hs.tail (h.binary hb hh)
    rcases h.action hb hh he hp with ⟨hf,hg⟩|⟨hf,hg⟩
    · have ht := (h.up_pick hf hg).mp hp
      rw [h.upper_step hb hh hf hg ht] at rest
      have ne := (mem_erase.mp hf).1
      obtain ⟨_,_,k⟩ := ih (h.picked_top hb ne) (hb.pick p) hh rest
      exact ⟨_,_,.outside ht ne (mem_erase.mp hg).1 k⟩
    have ht := (h.down_pick hb hh hf hg hp.ne).mp hp
    rw [h.lower_step hb hh ht] at rest
    obtain ⟨_,_,k⟩ := ih (h.picked_bottom hh p) hb (hh.pick p) rest
    exact ⟨_,_,.inside ht k⟩

lemma Factor.rows (k : Factor B x H S I O) (hb : B.Binary) (hh : H.Binary) :
    MinimalReduction H I ∧ MinimalReduction B O := by
  induction k with
  | done _ _ h => exact ⟨minimal_empty hh rfl,h⟩
  | inside hp _ ih =>
    obtain ⟨hi,ho⟩ := ih hb (hh.pick _)
    exact ⟨hi.cons hh hp.changes,ho⟩
  | outside hp _ _ _ ih =>
    obtain ⟨hi,ho⟩ := ih (hb.pick _) hh
    exact ⟨hi,ho.cons hb hp.changes⟩

lemma Factor.sub (k : Factor B x H S I O) (hb : B.Binary) (hh : H.Binary) (h : B.Link x H) :
    I.Sublist S ∧ (O.map (act (Equiv.swap x (wins H I)))).Sublist S := by
  induction k with
  | done _ _ _ => exact ⟨List.nil_sublist _,List.Sublist.refl _⟩
  | inside hp _ ih =>
    obtain ⟨i,o⟩ := ih hb (hh.pick _) (h.picked_bottom hh _)
    exact ⟨i.cons_cons _,o.cons _⟩
  | @outside B x H p e S I O hp ne nf k ih =>
    have l := h.picked_top hb ne
    obtain ⟨i,o⟩ := ih (hb.pick _) hh l
    have wy := (k.rows (hb.pick _) hh).1.winner hh
    have eq (a : ℕ) (ha : a ∈ B.leaves) (ea : a ≠ x) :
        Equiv.swap x (wins H I) a = a :=
      Equiv.swap_apply_of_ne_of_ne ea (fun e => disjoint_left.mp h.sep
        (mem_erase.mpr ⟨ea,ha⟩) (e.symm ▸ wy))
    have p' : act (Equiv.swap x (wins H I)) p = p :=
      Prod.ext (eq _ hp.first ne) (eq _ hp.second nf)
    rw [List.map_cons,p']
    exact ⟨i.cons _,o.cons_cons _⟩

lemma Factor.tc (k : Factor B x H S I O) (hb : B.Binary) (hh : H.Binary)
    (h : B.Link x H) (tc : TreeChildSequence S) :
    TreeChildSequence I ∧ TreeChildSequence O := by
  have sub := k.sub hb hh h
  exact ⟨tc_sublist sub.1 tc,(tc_map _ _).mp (tc_sublist sub.2 tc)⟩

lemma Factor.full (k : Factor B x H S I O) (hb : B.Binary) (hh : H.Binary)
    (h : B.Link x H) : MinimalReduction (B.fill x H) S ∧
    wins (B.fill x H) S = Equiv.swap x (wins H I) (wins B O) := by
  induction k with
  | @done B O x y ho =>
    rw [h.end_fill]
    refine ⟨ho.rename hb _,?_⟩
    rw [wins,hb.ren_reduce]
    rfl
  | inside hp _ ih =>
    obtain ⟨hs,hw⟩ := ih hb (hh.pick _) (h.picked_bottom hh _)
    have he := h.lower_step hb hh hp
    rw [← he] at hs hw
    have hj := ((h.down_pick hb hh hp.first hp.second hp.ne).mpr hp).changes
    exact ⟨hs.cons (h.binary hb hh) hj,hw⟩
  | outside hp ne nf _ ih =>
    obtain ⟨hs,hw⟩ := ih (hb.pick _) hh (h.picked_top hb ne)
    have f := mem_erase.mpr ⟨ne,hp.first⟩
    have g := mem_erase.mpr ⟨nf,hp.second⟩
    have he := h.upper_step hb hh f g hp
    rw [← he] at hs hw
    exact ⟨hs.cons (h.binary hb hh) ((h.up_pick f g).mpr hp).changes,hw⟩

def assemble (x : ℕ) (H : Network) (I O : List Pair) :=
  I ++ O.map (act (Equiv.swap x (wins H I)))

lemma compose (x : ℕ) (hh : H.Binary) (hi : MinimalReduction H I) (ho : MinimalReduction B O) :
    Factor B x H (assemble x H I O) I O := by
  induction I generalizing H with
  | nil =>
    have e := tip_of_empty (show H.arcs = ∅ from hi.2.2)
    generalize hc : H.root = y at e
    subst H
    exact .done x y ho
  | cons p I ih =>
    obtain ⟨_,hp⟩ := hi.first
    exact .inside hp (ih (hh.pick p) (hi.tail hh))

lemma assemble_tc (h : B.Link x H) (hh : H.Binary) (hi : MinimalReduction H I)
    (ho : MinimalReduction B O) (ti : TreeChildSequence I) (to' : TreeChildSequence O) :
    TreeChildSequence (assemble x H I O) := by
  refine tc_append ti ((tc_map _ _).mpr to') ?_
  intro p hp q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  change Equiv.swap x (wins H I) r.2 ≠ p.1
  by_cases e : r.2 = x
  · rw [e,Equiv.swap_apply_left]; exact (hi.no_first hh ti hp).symm
  have n := disjoint_left.mp h.sep (mem_erase.mpr ⟨e,(ho.label hr).2.2⟩)
  rw [Equiv.swap_apply_of_ne_of_ne e (show r.2 ≠ wins H I from
    fun he => n (he.symm ▸ hi.winner hh))]
  exact fun he => n (he.symm ▸ (hi.label hp).2.1)

end
end ReticulateTargets
