import ReflectiveLevel

set_option autoImplicit false

open ReflectiveLevel

namespace ReductionExamples

def edge (_ : Unit) : Bool → Bool := id
def rank (i : Hard.Block Bool) : Fin 8 :=
  ⟨2 * i.1.val + (if i.2 then 1 else 0), by
    have := i.1.isLt
    split <;> omega⟩

lemma inj : Function.Injective rank := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have eq := congrArg Fin.val h
  cases a <;> cases b <;> simp [rank] at eq ⊢ <;> omega

def row (k : ℕ) := Hard.table edge false rank k

example : Reflective (row 0) ∧
    ¬ ConsistentCap (row 0) (Hard.threshold Bool Unit 0) := by
  have h := vertex_cover_reduction edge (fun _ => Bool.false_ne_true) false rank inj 0
  refine ⟨h.1,?_⟩
  intro yes
  obtain ⟨A,small,cover⟩ := h.2.2.mpr yes
  obtain ⟨b,t⟩ := cover ()
  exact (Finset.card_pos.mpr ⟨_,t⟩).not_ge small

example : Reflective (row 1) ∧
    ConsistentCap (row 1) (Hard.threshold Bool Unit 1) := by
  have h := vertex_cover_reduction edge (fun _ => Bool.false_ne_true) false rank inj 1
  exact ⟨h.1,h.2.2.mp ⟨{true},by decide,fun _ => ⟨true,Finset.mem_singleton_self _⟩⟩⟩

example : Hard.threshold Bool Unit 0 = 27 ∧ Hard.span Bool Unit 1 = 159 := by
  simp [Hard.threshold,Hard.span,Hard.Mob,Hard.Copy,Hard.Block,sides]

example : Gap.reflector.test 1 2 4 = false ∧ Gap.container.test 1 2 4 = true := by
  decide +kernel

end ReductionExamples
