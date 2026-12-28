module
public import SplitHexagon.Descent

@[expose] public section
namespace SplitHexagon

open Finset

variable {k : ℕ} {s : Fin k → Mode} {x y z : Word k}

lemma select_block (hx : allowed s x) (hy : allowed s y) (h : x ≠ y) :
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = 0 := by
  by_cases h0 : ∃ i, x i ≠ 0
  · obtain ⟨i,hi⟩ := h0
    refine ⟨i, ?_, hx.2 i hi⟩
    intro hi'
    apply h
    funext j
    by_cases e : j = i
    · exact e.symm ▸ hi'
    · exact (hx.2 i hi j e).trans (hy.2 i (hi' ▸ hi) j e).symm
  · push Not at h0
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,hi,fun j _ => h0 j⟩

lemma supported {i : Fin k} (hi : active (s i) (x i) = true)
    (hz : ∀ j, j ≠ i → x j = 0) : allowed s x := by
  refine ⟨fun j => ?_, fun a ha b hb => ?_⟩
  · by_cases h : j = i
    · subst j; exact hi
    · rw [hz j h]; exact node_codes.2.2.1 _
  · have : a = i := Classical.byContradiction fun e => ha (hz a e)
    subst a
    exact hz b hb

lemma split_weight (i : Fin k) (h : ∀ j, j ≠ i → x j = y j) (z : Word k) :
    weight x z = ham (x i) (z i) + ∑ j ∈ univ.erase i, ham (y j) (z j) := by
  unfold weight
  rw [← add_sum_erase _ _ (mem_univ i)]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => by rw [h j (mem_erase.mp hj).1])

lemma progress (hx : allowed s x) (hy : allowed s y) (h : x ≠ y) :
    ∃ z, change s x z ∧ weight x y = weight z y + 1 := by
  obtain ⟨i,hi,hx'⟩ := select_block hx hy h
  obtain ⟨c,hc,ha,he⟩ := greedy (s i) _ _ (hx.1 i) (hy.1 i) hi
  let z := Function.update x i c
  have hxz : ∀ j, j ≠ i → x j = z j := fun j hj => (Function.update_of_ne hj _ _).symm
  have hzi : z i = c := Function.update_self _ _ _
  have hz := supported (s := s) (x := z) (i := i) (hzi.symm ▸ ha)
    (fun j hj => (hxz j hj).symm.trans (hx' j hj))
  refine ⟨z, ⟨hx,hz,i,by rw [hzi]; exact hc,hxz⟩,?_⟩
  rw [split_weight i hxz y,split_weight (x := z) (y := z) i (by intros; rfl) y,hzi,he]
  omega

theorem isometric (s : Fin k → Mode) (x y : Word k) (hx : allowed s x)
    (hy : allowed s y) : IsLeast {n | Travel s x y n} (weight x y) := by
  constructor
  · change Travel s x y (weight x y)
    generalize he : weight x y = m
    induction m using Nat.strong_induction_on generalizing x with
    | ind m ih =>
      by_cases h : x = y
      · subst x
        have : weight y y = 0 := sum_eq_zero fun i _ => node_codes.2.1 _
        rw [← he,this]
        exact .stop _ hy
      · obtain ⟨z,hz,eq⟩ := progress hx hy h
        rw [← he,eq]
        exact .move hz (ih (weight z y) (by omega) z hz.2.1 rfl)
  · intro n hn
    change Travel s x y n at hn
    clear hx hy
    induction hn with
    | stop a _ =>
      exact le_of_eq (sum_eq_zero fun i _ => node_codes.2.1 _)
    | @move x z y m a _ ih =>
      obtain ⟨_,_,i,hi,h⟩ := a
      have e := edge_cost _ _ _ hi (y i)
      rw [split_weight i h y]
      rw [split_weight (x := z) (y := z) i (by intros; rfl) y] at ih
      omega

theorem distinguish : Function.Injective (fun s : Fin k → Mode => {x | allowed s x}) := by
  intro s t h
  change {x | allowed s x} = {x | allowed t x} at h
  have eq (i : Fin k) (a : Node) : active (s i) a = active (t i) a := by
    let x : Word k := Function.update (fun _ => 0) i a
    have hxi : x i = a := Function.update_self _ _ _
    have hx (r : Fin k → Mode) : x ∈ {z | allowed r z} ↔ active (r i) a = true := by
      rw [← hxi]
      exact ⟨fun hv => hv.1 i, fun hv => supported hv (fun j hj => Function.update_of_ne hj _ _)⟩
    exact Bool.eq_iff_iff.mpr ((hx s).symm.trans (by rw [h];exact hx t))
  exact funext fun i => node_codes.2.2.2 _ _ (eq i)

theorem sizes (s : Fin k → Mode) :
    faceCost s = 12*k + 3*(univ.filter (fun i => s i ≠ 0)).card := by
  have cost (m : Mode) : (edges m).length = 12 + if m ≠ 0 then 3 else 0 := by
    fin_cases m <;> decide
  simp only [faceCost,cost,sum_add_distrib,← sum_filter,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  ring

theorem multiplicities (k : ℕ) :
    Fintype.card (Fin k → Mode) = 3^k ∧ Fintype.card (fullModes k) = 2^k := by
  let e : fullModes k ≃ (Fin k → {m : Mode // m ≠ 0}) :=
    ⟨fun s i => ⟨s.val i,s.property i⟩,
      fun f => ⟨fun i => (f i).val,fun i => (f i).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin]
  exact ⟨rfl,by rw [show Fintype.card {m : Mode // m ≠ 0} = 2 by decide]⟩

end SplitHexagon
