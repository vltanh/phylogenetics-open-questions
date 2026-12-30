module

public import CompatibleCuts.Main
public import CompatibleCuts.Extensions

@[expose] public section
namespace CompatibleCuts

open Finset

variable {C : Type*} [Fintype C] [LinearOrder C]

private theorem order_decodes (a b : C) (x y p : C → C)
    (xx : ∀ i, Reserved a b i → x i = p i)
    (lower : x a < y a) (lo : ∀ i, Reserved a b i → x a ≠ p i)
    (yy : ∀ i, Reserved a b i → y i = p i)
    (range : ∀ t, (∀ i, Reserved a b i → p i ≠ t) → t = x a ∨ t = y a) :
    decode a b x ≠ decode a b y := by
  classical
  have left : ¬ ∃ t, t < x a ∧ ∀ i, Reserved a b i → x i ≠ t := by
    rintro ⟨t, he, h⟩
    rcases range t (fun i r => by rw [← xx i r]; exact h i r) with rfl | rfl
    · exact (lt_irrefl _ he)
    · exact (lt_asymm he lower)
  have right : ∃ t, t < y a ∧ ∀ i, Reserved a b i → y i ≠ t :=
    ⟨x a, lower, fun i r => by rw [yy i r]; exact (lo i r).symm⟩
  simp [decode, left, right]

theorem palette_decode (a b : C) (x y p : C → C)
    (good : ∀ g ∈ guardSet a b, guardCross x y p g)
    (cut : x a ≠ y a) : decode a b x ≠ decode a b y := by
  classical
  have strict {i j : C} (h : i < j) : p i ≠ p j :=
    good (none, i, j) (by simpa [guardSet] using h)
  have hi : Function.Injective p := by
    intro i j hij
    exact le_antisymm (le_of_not_gt fun h => strict h hij.symm)
      (le_of_not_gt fun h => strict h hij)
  have onto := Finite.surjective_of_injective hi
  have xa (i) (r : Reserved a b i) : x a ≠ p i :=
    good (some false, a, i) (by simp [guardSet, r])
  have ya (i) (r : Reserved a b i) : y a ≠ p i :=
    good (some true, a, i) (by simp [guardSet, r])
  have xx (i) (r : Reserved a b i) : x i = p i := by
    obtain ⟨j,hj⟩ := onto (x i)
    by_cases e : i = j
    · rw [e] at hj ⊢
      exact hj.symm
    exact False.elim (good (some false, i, j) (by simp [guardSet, r, e]) hj.symm)
  have yy (i) (r : Reserved a b i) : y i = p i := by
    obtain ⟨j,hj⟩ := onto (y i)
    by_cases e : i = j
    · rw [e] at hj ⊢
      exact hj.symm
    exact False.elim (good (some true, i, j) (by simp [guardSet, r, e]) hj.symm)
  have allowed (t) (h : ∀ i, Reserved a b i → p i ≠ t) : t = p a ∨ t = p b := by
    obtain ⟨i,hi⟩ := onto t
    by_cases ia : i = a
    · exact Or.inl (hi.symm.trans (congrArg p ia))
    by_cases ib : i = b
    · exact Or.inr (hi.symm.trans (congrArg p ib))
    exact False.elim (h i ⟨ia,ib⟩ hi)
  have xpos := allowed (x a) (fun i r => (xa i r).symm)
  have ypos := allowed (y a) (fun i r => (ya i r).symm)
  have range (t) (h : ∀ i, Reserved a b i → p i ≠ t) : t = x a ∨ t = y a := by
    have z := allowed t h
    grind
  rcases lt_or_gt_of_ne cut with l | r
  · exact order_decodes a b x y p xx l xa yy range
  · exact (order_decodes a b y x p yy r ya xx (fun t h => (range t h).symm)).symm

theorem edge_upper (a b : C) (x y p : C → C) :
    edgeReward a b x y p ≤ (guardSet a b).card + indicator (decode a b x ≠ decode a b y) := by
  classical
  have bound := card_filter_le (guardSet a b) (guardCross x y p)
  by_cases cut : x a ≠ y a
  · by_cases clear : ∀ g ∈ guardSet a b, guardCross x y p g
    · have different := palette_decode a b x y p clear cut
      simpa [edgeReward,indicator,cut,different] using bound
    · have loss : ((guardSet a b).filter (guardCross x y p)).card ≠ (guardSet a b).card :=
        fun e => clear (card_filter_eq_iff.mp e)
      simp only [edgeReward,indicator]
      split_ifs <;> omega
  · simp only [edgeReward,indicator]
    split_ifs <;> omega

theorem edge_paint (a b : C) (hab : a ≠ b) (u v : Fin 2) :
    edgeReward a b (paint a b u) (paint a b v) id =
      (guardSet a b).card + indicator (u ≠ v) := by
  classical
  have edge (d : Fin 2) (i j : C)
      (h : (i = a ∧ Reserved a b j) ∨ (Reserved a b i ∧ i ≠ j)) :
      paint a b d i ≠ j := by
    rcases h with ⟨rfl,ha,hb⟩ | ⟨⟨ha,_⟩,ij⟩
    · simp [paint]
      split <;> exact Ne.symm (by assumption)
    · simp [paint, ha, ij]
  have good : ∀ g ∈ guardSet a b, guardCross (paint a b u) (paint a b v) id g := by
    rintro ⟨_ | (_|_),i,j⟩ hg
    · exact (show i < j by simpa [guardSet] using hg).ne
    · exact edge u i j (by simpa [guardSet] using hg)
    · exact edge v i j (by simpa [guardSet] using hg)
  unfold edgeReward
  rw [card_filter_eq_iff.mpr good]
  fin_cases u <;> fin_cases v <;> simp [indicator,paint,hab,Ne.symm hab]

variable {V : Type*}

theorem palette_extract (a b : C) (E : Finset (V × V)) (x : V → C → C) (p : V × V → C → C) :
    graphReward a b E x p ≤ E.card * (guardSet a b).card +
      cutScore E (fun v => decode a b (x v)) := by
  calc
    _ ≤ ∑ e ∈ E, ((guardSet a b).card + indicator (decode a b (x e.1) ≠ decode a b (x e.2))) :=
      sum_le_sum (fun e _ => edge_upper a b (x e.1) (x e.2) (p e))
    _ = _ := by rw [sum_add_distrib]; simp [cutScore]

theorem palette_construct (a b : C) (hab : a ≠ b) (E : Finset (V × V)) (c : V → Fin 2) :
    graphReward a b E (fun v => paint a b (c v)) (fun _ => id) =
      E.card * (guardSet a b).card + cutScore E c := by
  simp only [graphReward,edge_paint a b hab,sum_add_distrib,cutScore]
  simp

variable [Fintype V] [DecidableEq V]

theorem palette_optimum (a b : C) (hab : a ≠ b) (E : Finset (V × V)) :
    let M := E.card * (guardSet a b).card + cutOpt E 2
    (∀ x p, graphReward a b E x p ≤ M) ∧ ∃ x p, graphReward a b E x p = M := by
  constructor
  · intro x p
    exact (palette_extract a b E x p).trans (Nat.add_le_add_left (cutScore_le_opt E _) _)
  · obtain ⟨c,hc⟩ := cutOpt_achieved E (by decide : 0 < 2)
    refine ⟨fun v => paint a b (c v), fun _ => id, ?_⟩
    rw [palette_construct a b hab, hc]

end CompatibleCuts
