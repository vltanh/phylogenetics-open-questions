module

public import MasnHardness.Layout
public import MasnHardness.Comb

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {q t : ℕ} {M F : Finset (Triple q)} {e f : Triple q}
  {a : Token q t} {i : Slot q} {c : Axis}

def component (e : Triple q) (c : Axis) := if c = 0 then e.1 else if c = 1 then e.2.1 else e.2.2
def port (e : Triple q) (c : Axis) : Slot q := (component e c).castSucc

lemma matching_iff : Matching M ↔
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ c, port e c ≠ port f c := by
  constructor
  · intro h e p f g d c
    have b := h e p f g d
    fin_cases c <;> simp [port,component,b.1,b.2.1,b.2.2]
  · intro h e p f g d
    have t := h e p f g d
    exact ⟨fun j => t 0 (congrArg Fin.castSucc j),fun j => t 1 (congrArg Fin.castSucc j),
      fun j => t 2 (congrArg Fin.castSucc j)⟩

def batch (M : Finset (Triple q)) (c : Axis) (v : Fin q) :=
  M.filter fun f => component f c = v

lemma batch_size (h : DegreeThree M) (c : Axis) (v : Fin q) :
    (batch M c v).card ≤ 3 := by
  fin_cases c
  · exact (h v).1
  · exact (h v).2.1
  · exact (h v).2.2

def indexAt (M : Finset (Triple q)) (e : Triple q) (c : Axis) (v : Fin q) :=
  if h : e ∈ batch M c v then ((equivFin (batch M c v)) ⟨e,h⟩).val else 0

def index (M : Finset (Triple q)) (e : Triple q) (c : Axis) :=
  indexAt M e c (component e c)

lemma index_lt (h : DegreeThree M) (e : Triple q) (c : Axis) : index M e c < 3 := by
  unfold index indexAt
  split
  · exact lt_of_lt_of_le (Fin.isLt _) (batch_size h c _)
  · decide

def rank (h : DegreeThree M) (e : Triple q) (c : Axis) : Axis :=
  ⟨index M e c,index_lt h e c⟩

def receipt (h : DegreeThree M) (e : Triple q) (c : Axis) : Token q t :=
  .occurrence c (port e c) (rank h e c)

lemma receipt_inj {h : DegreeThree M} {d : Axis} (u : e ∈ M) (v : f ∈ M)
    (eq : receipt (t:=t) h e c = receipt h f d) : e = f := by
  obtain ⟨rfl,y,z⟩ := Token.occurrence.inj eq
  have i : component e c = component f c := Fin.castSucc_injective _ y
  have k : index M e c = index M f c := congrArg Fin.val z
  unfold index at k
  rw [i] at k
  have m : e ∈ batch M c (component f c) := mem_filter.mpr ⟨u,i⟩
  have n : f ∈ batch M c (component f c) := mem_filter.mpr ⟨v,rfl⟩
  simp only [indexAt,dite_eq_left m,dite_eq_left n] at k
  exact congrArg Subtype.val ((equivFin _).injective (Fin.ext k))

def parcel (h : DegreeThree M) (e : Triple q) : Form (Token q t) :=
  .fork (.leaf (receipt h e 0)) (.fork (.leaf (receipt h e 1)) (.leaf (receipt h e 2)))

def pair (i : Slot q) : Form (Token q t) :=
  .fork (.leaf (.localPair i false)) (.leaf (.localPair i true))

lemma parcel_mem {h : DegreeThree M} : a ∈ (parcel h e).tags ↔ ∃ c, a = receipt h e c := by
  simp only [parcel,Form.tags,mem_union,mem_singleton]
  constructor
  · rintro (k|k|k)
    · exact ⟨0,k⟩
    · exact ⟨1,k⟩
    · exact ⟨2,k⟩
  · rintro ⟨c,rfl⟩
    fin_cases c <;> simp

lemma pair_mem : a ∈ (pair i).tags ↔ ∃ b, a = .localPair i b := by
  simp [pair,Form.tags,Bool.exists_bool]

lemma parcel_sound (h : DegreeThree M) (e : Triple q) : (parcel (t:=t) h e).sound := by
  simp [parcel,Form.sound,Form.tags,receipt]

lemma pair_sound (i : Slot q) : (pair (t:=t) i).sound := by
  simp [pair,Form.sound,Form.tags]

lemma parcel_card (h : DegreeThree M) (e : Triple q) : (parcel (t:=t) h e).tags.card = 3 := by
  have g := parcel_sound (t:=t) h e
  rw [parcel,Form.sound] at g
  rw [parcel,Form.tags,card_union_of_disjoint g.2.2,Form.tags,Form.tags,card_union_of_disjoint g.2.1.2.2]
  simp [Form.tags]

lemma pair_card (i : Slot q) : (pair (t:=t) i).tags.card = 2 := by
  simp [pair,Form.tags]

end
end MasnHardnessChallenge
