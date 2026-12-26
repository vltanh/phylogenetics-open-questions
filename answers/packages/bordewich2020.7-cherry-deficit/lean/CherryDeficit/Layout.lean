module
public import CherryDeficit.Extract
@[expose] public noncomputable section
namespace CherryDeficit
open List
variable {ι : Type} [Fintype ι]

def early (c : ι → Bool) (i : ι) := if c i then left i else right i
def late (c : ι → Bool) (i : ι) := if c i then right i else left i
def red (c : ι → Bool) := (indices ι).filter c
def blue (c : ι → Bool) := (indices ι).filter fun i => !c i

def topSlots (c : ι → Bool) (r : ι → ℤ) :=
  ((blue c ++ byScore (red c) r).map left) ++
  (((byScore (blue c) r).reverse ++ red c).map right)

open Classical in
def build (c : ι → Bool) (r : ι → ℤ) : Diagram where
  order := 0 :: 1 :: ((indices ι).map (early c) ++ (indices ι).map (late c))
  slots v :=
    if v = 0 then 1 :: 1 :: topSlots c r
    else if v = 1 then (indices ι).map (early c)
    else if h : ∃ i, early c i = v then [late c h.choose] else []

variable (c : ι → Bool) (r : ι → ℤ)

@[simp] theorem e0 (i) : early c i ≠ 0 := by unfold early;split <;> simp
@[simp] theorem e1 (i) : early c i ≠ 1 := by unfold early;split <;> simp
@[simp] theorem t0 (i) : late c i ≠ 0 := by unfold late;split <;> simp
@[simp] theorem t1 (i) : late c i ≠ 1 := by unfold late;split <;> simp

theorem e_inj : Function.Injective (early c) := by
  intro i j e
  unfold early at e
  split_ifs at e <;> first | exact l_inj e | exact r_inj e | simp at e
theorem t_inj : Function.Injective (late c) := by
  intro i j e
  unfold late at e
  split_ifs at e <;> first | exact l_inj e | exact r_inj e | simp at e
@[simp] theorem el (i j) : early c i ≠ late c j := by
  intro e
  unfold early late at e
  split_ifs at e <;> first | simp at e | (obtain rfl := l_inj e; contradiction) |
    (obtain rfl := r_inj e; contradiction)

@[simp] theorem eslots (i) : (build c r).slots (early c i) = [late c i] := by
  have h : ∃ j, early c j = early c i := ⟨_,rfl⟩
  simp [build,h,(e_inj c h.choose_spec)]
@[simp] theorem tslots (i) : (build c r).slots (late c i) = [] := by simp [build]

@[simp] theorem emem (i) : early c i ∈ taxa ι := by unfold early;split <;> simp
@[simp] theorem tmem (i) : late c i ∈ taxa ι := by unfold late;split <;> simp

theorem tax_cases {v} (h : v ∈ taxa ι) :
    v = 0 ∨ v = 1 ∨ (∃ i, v = early c i) ∨ ∃ i, v = late c i := by
  simp [taxa] at h
  rcases h with e|e|⟨i,rfl⟩|⟨i,rfl⟩
  · exact .inl e
  · exact .inr (.inl e)
  · by_cases hc : c i = true
    · exact .inr (.inr (.inl ⟨i,by simp [early,hc]⟩))
    exact .inr (.inr (.inr ⟨i,by simp [late,hc]⟩))
  by_cases hc : c i = true
  · exact .inr (.inr (.inr ⟨i,by simp [late,hc]⟩))
  exact .inr (.inr (.inl ⟨i,by simp [early,hc]⟩))

theorem order_nd : (build c r).order.Nodup := by
  simp [build,nodup_append,(indices_nd ι).map (e_inj c),(indices_nd ι).map (t_inj c)]

theorem order_mem (v : ℕ) : v ∈ (build c r).order ↔ v ∈ taxa ι := by
  simp [build]
  constructor
  · rintro (rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩) <;> simp
  simpa only [eq_comm] using tax_cases c (ι:=ι) (v:=v)

theorem rises (i j) :
    (build c r).order.idxOf (early c i) < (build c r).order.idxOf (late c j) := by
  let a := (indices ι).map (early c)
  have u : early c i ∈ a := by simp [a]
  have v : late c j ∉ a := by simp [a]
  have h := idxOf_lt_length_iff.mpr u
  change idxOf (early c i) (0::1::(a++_)) < idxOf (late c j) (0::1::(a++_))
  simp [Ne.symm (e0 c i),Ne.symm (t0 c j),Ne.symm (e1 c i),Ne.symm (t1 c j),
    idxOf_append_of_mem u,idxOf_append_of_notMem v]
  omega

theorem one_up {v} (p : v ≠ 0) (q : v ≠ 1) :
    (build c r).order.idxOf 1 < (build c r).order.idxOf v := by
  simp [build,Ne.symm p,Ne.symm q]

theorem zero_up {v} (p : v ≠ 0) :
    (build c r).order.idxOf 0 < (build c r).order.idxOf v := by
  simp [build,Ne.symm p]

end CherryDeficit
