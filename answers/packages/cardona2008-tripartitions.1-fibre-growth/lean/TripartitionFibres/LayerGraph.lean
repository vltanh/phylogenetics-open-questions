module

public import TripartitionFibres.StageModel
public import TripartitionFibres.Degrees

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

namespace Layers
open Network V
variable {n : ℕ} {x y : V n} {i j : Fin n} (w : Layout n)

def stamp (w : Layout n) : V n → ℕ
  | .atP t => 2*t.val
  | .gate u => 2*w.p u+1
  | .label u => 2*w.p u+2

def step (w : Layout n) (i : Fin n) : V n :=
  if w.pivot i then gate i else primary w i
def pKid (w : Layout n) (i : Fin n) : V n :=
  if w.pivot i then label i else afterP w i
def gKid (w : Layout n) (i : Fin n) : V n :=
  if w.pivot i then afterP w i else label i

theorem tick (h : edge w x y) : stamp w x < stamp w y := by
  cases y with
  | gate i =>
    rcases h with rfl | rfl <;> simp [stamp,primary,donor]
    have := w.span i
    omega
  | label i =>
    change x = tail w i at h
    subst x
    unfold tail
    split <;> simp [primary,stamp]
  | atP t =>
    rcases h with ⟨i,h,rfl⟩ | ⟨i,h,rfl⟩
    · simp [stamp,donor,h.symm]
    · split <;> simp [stamp,primary,h.symm]; omega

@[simp] theorem net_arc : (net w).arc x y = true ↔ edge w x y := by simp

theorem monotone {x y} (hr : (net w).reaches x y) : stamp w x ≤ stamp w y := by
  obtain ⟨p,hp⟩ := hr
  obtain ⟨post,rfl⟩ := List.head?_eq_some_iff.mp hp.1
  induction post generalizing x with
  | nil =>
    have e : x = y := Option.some.inj hp.2.1
    rw [e]
  | cons a post ih =>
    have hc := List.isChain_cons_cons.mp hp.chain
    exact ((tick w ((net_arc _).mp hc.1)).le).trans (ih (x := a) ⟨rfl,hp.2.1,(chain_iff _).mp hc.2⟩)

theorem acyclic (v : V n) (p : List (V n)) (h : (net w).path v v p) : p.length = 1 := by
  rcases first_edge h with h' | ⟨u,hu,hr⟩
  · exact h'.2
  · exact ((tick w ((net_arc _).mp hu)).not_ge (monotone w hr)).elim

theorem incS {t : Fin (2*n+1)} (ht : t.val = w.s i+1) (x : V n) :
    edge w x (atP t) ↔ x = donor w i := by
  refine ⟨fun h => ?_,fun h => Or.inl ⟨i,ht.symm,h⟩⟩
  rcases h with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · rw [w.donor (Nat.succ.inj (hj.trans ht))]
  · exact (w.separate i j (Nat.succ.inj (hj.trans ht)).symm).elim

theorem incP {t : Fin (2*n+1)} (ht : t.val = w.p i+1) (x : V n) :
    edge w x (atP t) ↔ x = step w i := by
  refine ⟨fun h => ?_,fun h => Or.inr ⟨i,ht.symm,h⟩⟩
  rcases h with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · exact (w.separate j i (Nat.succ.inj (hj.trans ht))).elim
  · rw [w.primary.injective (Nat.succ.inj (hj.trans ht))]
    rfl

theorem slots (j : Fin (2*n+1)) : atP j = lastV n ∨
    (∃ i, atP j = donor w i) ∨ ∃ i, atP j = primary w i := by
  by_cases hj : j.val = 2*n
  · exact Or.inl (congrArg atP (Fin.ext hj))
  rcases w.total j.val (by omega) with ⟨i,hi⟩|⟨i,hi⟩
  · exact Or.inr (Or.inl ⟨i,congrArg atP (Fin.ext hi)⟩)
  · exact Or.inr (Or.inr ⟨i,congrArg atP (Fin.ext hi)⟩)

theorem after_slots (j : Fin (2*n+1)) : atP j = startV n ∨
    (∃ i, atP j = afterS w i) ∨ ∃ i, atP j = afterP w i := by
  by_cases hj : j.val = 0
  · exact Or.inl (congrArg atP (Fin.ext hj))
  rcases w.total (j.val-1) (by omega) with ⟨i,hi⟩|⟨i,hi⟩
  · exact Or.inr (Or.inl ⟨i,congrArg atP (Fin.ext (by change j.val = w.s i+1;omega))⟩)
  · exact Or.inr (Or.inr ⟨i,congrArg atP (Fin.ext (by change j.val = w.p i+1;omega))⟩)

theorem prev {t : Fin (2*n+1)} (ht : t.val ≠ 0) :
    ∃ x, ∀ y, edge w y (atP t) ↔ y = x := by
  rcases w.total (t.val-1) (by omega) with ⟨i,hi⟩|⟨i,hi⟩
  · exact ⟨donor w i,incS w (by omega)⟩
  · exact ⟨step w i,incP w (by omega)⟩

theorem indeg (v : V n) :
    (net w).inDegree v = if v = startV n then 0 else
      if ∃ i, v = gate i then 2 else 1 := by
  have aux (z : V n) (e : ∀ y, edge w y v ↔ y = z) : (net w).inDegree v = 1 := by
    rw [← Network.card_pred]
    exact card_eq_one.mpr ⟨z,by ext y;rw [mem_pred,net_arc,e,mem_singleton]⟩
  cases v with
  | gate i =>
    rw [← Network.card_pred]
    simp [startV]
    refine card_eq_two.mpr ⟨donor w i,primary w i,?_,?_⟩
    · exact fun he => w.separate i i (congrArg Fin.val (V.atP.inj he))
    · ext x
      rw [mem_pred,net_arc,mem_insert,mem_singleton]
      rfl
  | label i =>
    simp only [startV,reduceCtorEq,ite_false,exists_false]
    exact aux (tail w i) (fun _ => Iff.rfl)
  | atP t =>
    by_cases ht : t.val = 0
    · have he : atP t = startV n := congrArg atP (Fin.ext ht)
      rw [he,ite_eq_left rfl,← Network.card_pred,card_eq_zero]
      ext x
      rw [mem_pred,net_arc]
      simp [startV,edge]
    · obtain ⟨z,hz⟩ := prev w ht
      have he : atP t ≠ startV n := fun eq => ht (congrArg Fin.val (V.atP.inj eq))
      simp only [he,reduceCtorEq,ite_false,exists_false]
      exact aux z hz

theorem out_form (u v : V n) :
    edge w u v ↔
      (∃ i, u = donor w i ∧ (v = gate i ∨ v = afterS w i)) ∨
      (∃ i, u = primary w i ∧ (v = gate i ∨ v = pKid w i)) ∨
      (∃ i, u = gate i ∧ v = gKid w i) := by
  constructor
  · intro h
    cases v with
    | gate i =>
      rcases h with rfl|rfl
      · exact Or.inl ⟨i,rfl,Or.inl rfl⟩
      exact Or.inr (Or.inl ⟨i,rfl,Or.inl rfl⟩)
    | label i =>
      change u = tail w i at h
      subst u
      by_cases hp : w.pivot i
      · exact Or.inr (Or.inl ⟨i,by simp [tail,hp],Or.inr (by simp [pKid,hp])⟩)
      exact Or.inr (Or.inr ⟨i,by simp [tail,hp],by simp [gKid,hp]⟩)
    | atP t =>
      rcases h with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
      · exact Or.inl ⟨i,rfl,Or.inr (congrArg atP (Fin.ext hi.symm))⟩
      · have eq : atP t = afterP w i := congrArg atP (Fin.ext hi.symm)
        by_cases hp : w.pivot i
        · exact Or.inr (Or.inr ⟨i,by simp [hp],by simp [gKid,hp,eq]⟩)
        exact Or.inr (Or.inl ⟨i,by simp [hp],Or.inr (by simp [pKid,hp,eq])⟩)
  · rintro (⟨i,rfl,rfl|rfl⟩|⟨i,rfl,rfl|rfl⟩|⟨i,rfl,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl ⟨i,rfl,rfl⟩
    · exact Or.inr rfl
    · unfold pKid
      split
      · rename_i h
        exact show primary w i = tail w i by simp [tail,h]
      · rename_i h
        exact Or.inr ⟨i,rfl,by simp [h]⟩
    · unfold gKid
      split
      · rename_i h
        exact Or.inr ⟨i,rfl,by simp [h]⟩
      · rename_i h
        exact show gate i = tail w i by simp [tail,h]

end Layers

end TripartitionFibresChallenge
