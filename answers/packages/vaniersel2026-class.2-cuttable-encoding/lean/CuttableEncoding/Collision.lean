module

public import CuttableEncoding.Heavy
public import CuttableEncoding.Renaming

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

variable {V W X Y : Type} {G J : Graph V} {l : X ↪ V}

lemma push_adj (G : Graph V) (e : V ≃ W) (a b : V) :
    G.Adj a b ↔ (push G e).Adj (e a) (e b) := by simp [push]

lemma push_binary (e : V ≃ W) (f : X ≃ Y) (b : Binary G.Adj l) :
    Binary (push G e).Adj (encode e f l) :=
  carry_binary e f (push_adj G e) (by simp [encode]) b

lemma push_displays (G : Graph V) (e : V ≃ W) (f : X ≃ Y) (t : Fin 4 ↪ Y) :
    DisplaysSplit (push G e).Adj (encode e f l) t ↔
      DisplaysSplit G.Adj l (t.trans f.symm.toEmbedding) := by
  exact ⟨carry_displays e.symm (fun _ _ h => h) (by simp [encode]),
    carry_displays e (fun x y => (push_adj G e x y).mp) (fun _ => rfl)⟩

lemma push_noniso (e : V ≃ W) (f : X ≃ Y) (h : ¬SameCore G.Adj J.Adj l l) :
    ¬ SameCore (push G e).Adj (push J e).Adj (encode e f l) (encode e f l) := by
  rintro ⟨g,adj,hl⟩
  apply h
  refine ⟨(e.trans g).trans e.symm,fun a b => (push_adj G e a b).trans (adj _ _),?_⟩
  intro x
  have eq := hl (f x)
  simp [encode] at eq
  simp [eq]

open Wheel

theorem quartet_and_weighted_distance_collision {q : ℕ} (hq : 1 ≤ q) :
    ∃ (n m : ℕ) (G H : Graph (Fin n)) (labels : Fin m ↪ Fin n)
      (w₁ w₂ : Fin n → Fin n → ℕ) (d : Fin m → Fin m → ℕ),
      m = 4 * max q 2 ∧ Binary G.Adj labels ∧ Binary H.Adj labels ∧
      Cuttable G.Adj q ∧ Cuttable H.Adj q ∧ ¬ SameCore G.Adj H.Adj labels labels ∧
      (∀ t : Fin 4 ↪ Fin m, DisplaysSplit G.Adj labels t ↔ DisplaysSplit H.Adj labels t) ∧
      HasWeightedMetric G.Adj labels w₁ d ∧ HasWeightedMetric H.Adj labels w₂ d := by
  let s := max q 2 - 2
  have ys : s + 2 = max q 2 := by omega
  have hs : q ≤ s + 2 := by omega
  let e := Fintype.equivFin (Wheel s)
  let f := Fintype.equivFin (Taxa s)
  let w := (simple (base s)).dist
  let label₀ := Wheel.label s
  let d := fun a b => w (label₀ a) (label₀ b)
  have metric (i : Bool) : HasWeightedMetric (wheel s i).Adj label₀ w d :=
    weighted_extension (G := simple (base s)) (J := simple (wheel s i)) _
      (ring_connected s) (fun _ _ h => Or.inl h)
  refine ⟨_,_,push (wheel s false) e,push (wheel s true) e,encode e f label₀,
    _,_,_,?_,push_binary e f (wheel_binary _ _),push_binary e f (wheel_binary _ _),
    carry_cuttable e (fun _ _ => Iff.rfl) (wheel_cuttable _ q hs false),
    carry_cuttable e (fun _ _ => Iff.rfl) (wheel_cuttable _ q hs true),
    push_noniso e f (different _),?_,carry_metric e f (fun _ _ => Iff.rfl) (metric false),
    carry_metric e f (fun _ _ => Iff.rfl) (metric true)⟩
  · simp [Taxa,ys]
  intro t
  rw [push_displays,push_displays]
  exact (ring_displays s false _).trans (ring_displays s true _).symm

end CuttableEncodingProof
