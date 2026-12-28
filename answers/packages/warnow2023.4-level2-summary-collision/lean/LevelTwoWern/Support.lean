module
public import LevelTwoWern.WitnessGain
public import LevelTwoWern.Clades
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LevelTwoWern
open Finset Relation
open scoped Classical

private lemma switched_source {N : Network} (v : Valid N) {h : History} {x y : ℕ}
    (e : Switch N h x y) : x ∉ N.leaves := by
  rcases e with ⟨g,_⟩|⟨c,hc,⟨_,rfl⟩|⟨_,rfl⟩⟩
  · intro hx
    have size := v.2.2.2.2.2.2.2.2.1 x hx
    have mem : (x,y) ∈ N.genetic.filter fun e => e.1 = x := mem_filter.mpr ⟨g,rfl⟩
    exact (card_pos.mpr ⟨_,mem⟩).ne' size
  · exact (v.2.2.2.1 _ hc).1
  · exact (v.2.2.2.1 _ hc).2.1

private lemma supports_from_background {N : Network} (v : Valid N) {S : Finset ℕ}
    {tip : ℕ → ℕ} (sub : S ⊆ N.leaves) (h : History) (bg origin : ℕ → ℕ)
    (root : origin (bg N.root) = N.root)
    (start : ∀ x y, Switch N h x y → bg x ≠ bg y → origin (bg y) = y)
    (con : ∀ c ∈ N.contacts, h c ≠ .zero → bg c.1 = bg c.2)
    (agree : ∀ x ∈ S, tip x ∈ Repeated S tip → bg x = tip x)
    (avoid : ∀ x ∈ S, tip x ∉ Repeated S tip → ∀ z, tip x ≠ bg z) :
    Supports N S tip := by
  let state (x : ℕ) := if x ∈ S then tip x else bg x
  let walk (a b : ℕ) := (Switch N h a b ∨ Switch N h b a) ∧ state a = state b
  have internalState {x : ℕ} (hx : x ∉ N.leaves) : state x = bg x :=
    ite_eq_right fun e => hx (sub e)
  have ordinary {x y : ℕ} (ne : x ≠ y) (same : state x = state y) : state x = bg x := by
    by_cases hx : x ∈ S
    · rw [show state x = tip x from ite_eq_left hx] at same ⊢
      suffices rep : tip x ∈ Repeated S tip from (agree _ hx rep).symm
      by_cases hy : y ∈ S
      · rw [show state y = tip y from ite_eq_left hy] at same
        exact mem_filter.mpr ⟨mem_image_of_mem _ hx,one_lt_card.mpr
          ⟨x,mem_filter.mpr ⟨hx,rfl⟩,y,mem_filter.mpr ⟨hy,same.symm⟩,ne⟩⟩
      · by_contra rep
        exact avoid x hx rep y (same.trans (ite_eq_right hy))
    · exact ite_eq_right hx
  have path {x : ℕ} (px : ReflTransGen (Switch N h) N.root x)
      (eq : state x = bg x) : ReflTransGen walk (origin (state x)) x := by
    induction px with
    | refl =>
      rw [eq,root]
    | @tail a b _ edge ih =>
      have ia := internalState (switched_source v edge)
      by_cases same : bg a = bg b
      · have s := ia.trans (same.trans eq.symm)
        rw [←s]
        exact (ih ia).tail ⟨.inl edge,s⟩
      · rw [eq,start _ _ edge same]
  have rev {x y : ℕ} (p : ReflTransGen walk x y) : ReflTransGen walk y x := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.head ⟨e.1.symm,e.2.symm⟩
  refine ⟨h,state,fun x hx => ite_eq_left hx,?_,?_⟩
  · intro c hc active
    have ends := v.2.2.2.1 _ hc
    rw [internalState ends.1,internalState ends.2.1]
    exact con c hc active
  intro x hx y hy same
  by_cases eq : x = y
  · subst y; exact .refl
  have px := path (Switched.rooted v h hx) (ordinary eq same)
  have py := path (Switched.rooted v h hy) (ordinary (Ne.symm eq) same.symm)
  rw [same] at px
  exact (rev px).trans py

private lemma constant_background {N : Network} (v : Valid N)
    {S : Finset ℕ} {tip : ℕ → ℕ} (sub : S ⊆ N.leaves) (r : ℕ)
    (matchTip : ∀ x ∈ S, tip x ∈ Repeated S tip → r = tip x)
    (outside : ∀ x ∈ S, tip x ∉ Repeated S tip → tip x ≠ r) : Supports N S tip := by
  refine supports_from_background v sub (fun _ => .zero) (fun _ => r) (fun _ => N.root)
    rfl (fun _ _ _ ne => (ne rfl).elim) (fun _ _ _ => rfl) matchTip ?_
  exact fun x hx h _ => outside _ hx h

private lemma gain_background {N : Network} (v : Valid N) {S : Finset ℕ}
    {tip : ℕ → ℕ} (sub : S ⊆ N.leaves) {r s : ℕ} (ne : r ≠ s)
    (rep : Repeated S tip = {r,s}) {C : Finset ℕ} (gain : C ∈ GainSets N)
    (left : ∀ x ∈ S, tip x = r → x ∈ C) (right : ∀ x ∈ S, tip x = s → x ∉ C) :
    Supports N S tip := by
  obtain ⟨_,h,a,b,gen,e,desc⟩ := gain
  let bg (x : ℕ) := if ReflTransGen (Switch N h) b x then r else s
  let origin (i : ℕ) := if i = r then b else N.root
  have change {u w : ℕ} (edge : Switch N h u w) (diff : bg u ≠ bg w) : w = b := by
    by_contra nw
    exact diff (by simp only [bg,Switched.descend_step v edge nw])
  refine supports_from_background v sub h bg origin ?_ ?_ ?_ ?_ ?_
  · have no : ¬ ReflTransGen (Switch N h) b N.root :=
      fun p => Switched.no_return v e (p.trans (Switched.rooted v h (Switched.vertices v e).1))
    simp [bg,origin,no,ne.symm]
  · intro u w edge diff
    rw [change edge diff]
    simp [bg,origin,show ReflTransGen (Switch N h) b b from .refl]
  · intro c hc used
    by_contra diff
    cases act : h c with
    | zero => exact used act
    | forward =>
      have live : Switch N h c.1 c.2 := .inr ⟨c,hc,.inl ⟨act,rfl⟩⟩
      have eq := change live diff
      rw [eq] at live
      have pa := Switched.parent v e live
      rw [pa,←eq] at gen
      exact (v.2.2.2.1 c hc).2.2.2.2.1 gen
    | backward =>
      have live : Switch N h c.2 c.1 := .inr ⟨c,hc,.inr ⟨act,rfl⟩⟩
      have eq := change live (Ne.symm diff)
      rw [eq] at live
      have pa := Switched.parent v e live
      rw [pa,←eq] at gen
      exact (v.2.2.2.1 c hc).2.2.2.2.2 gen
  · intro x hx repeatState
    rw [rep,mem_insert,mem_singleton] at repeatState
    unfold bg
    rw [← desc.2 _ (sub hx)]
    rcases repeatState with hr|hs
    · exact (ite_eq_left (left x hx hr)).trans hr.symm
    · exact (ite_eq_right (right x hx hs)).trans hs.symm
  · intro x _ outside z
    rw [rep,mem_insert,mem_singleton] at outside
    unfold bg
    split
    · exact fun eq => outside (.inl eq)
    · exact fun eq => outside (.inr eq)

lemma Supports.transfer {N M : Network} {S : Finset ℕ} {tip : ℕ → ℕ}
    (pat : Supports N S tip) (v : Valid N) (w : Valid M) (sn : S ⊆ N.leaves) (sm : S ⊆ M.leaves)
    (gains : GainSets N ⊆ GainSets M) (few : (Repeated S tip).card ≤ 2) :
    Supports M S tip := by
  rcases (show (Repeated S tip).card = 0 ∨ (Repeated S tip).card = 1 ∨
      (Repeated S tip).card = 2 by omega) with none | one | two
  · refine constant_background w sm (S.sup tip + 1) ?_ ?_
    · intro x _ hx
      rw [card_eq_zero.mp none] at hx
      exact (notMem_empty _ hx).elim
    · intro x hx _
      exact (Nat.lt_succ_of_le (le_sup (f := tip) hx)).ne
  · obtain ⟨r,eq⟩ := card_eq_one.mp one
    refine constant_background w sm r ?_ ?_
    · intro x _ hx
      exact (mem_singleton.mp (eq ▸ hx : tip x ∈ ({r} : Finset ℕ))).symm
    · intro x _ hx
      simpa only [eq,mem_singleton] using hx
  · obtain ⟨r,s,diff,eq⟩ := card_eq_two.mp two
    have occurs : Repeated S tip ⊆ S.image tip := filter_subset _ _
    obtain ⟨C,gain,h⟩ := pat.separates v sn r s (occurs (by simp [eq]))
      (occurs (by simp [eq])) diff
    rcases h with h|h
    · exact gain_background w sm diff eq (gains gain) h.1 h.2
    · rw [pair_comm] at eq
      exact gain_background w sm diff.symm eq (gains gain) h.1 h.2

theorem two_support (S : Finset ℕ) (tip : ℕ → ℕ)
    (sub : S ⊆ firstNet.leaves) (few : (Repeated S tip).card ≤ 2) :
    Supports firstNet S tip ↔ Supports secondNet S tip := by
  exact ⟨fun h => h.transfer base_valid.1 base_valid.2 sub sub base_clades.2.subset few,
    fun h => h.transfer base_valid.2 base_valid.1 sub sub base_clades.2.symm.subset few⟩

theorem small_support (S : Finset ℕ) (tip : ℕ → ℕ)
    (sub : S ⊆ firstNet.leaves) (size : S.card ≤ 5) :
    Supports firstNet S tip ↔ Supports secondNet S tip := by
  apply two_support _ _ sub
  have bound : ∑ _ ∈ Repeated S tip, 2 ≤ S.card := by
    calc
      _ ≤ ∑ r ∈ Repeated S tip, (S.filter fun x => tip x = r).card :=
        sum_le_sum (fun _ hr => (mem_filter.mp hr).2)
      _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
  simp only [sum_const,smul_eq_mul] at bound
  omega

end LevelTwoWern
