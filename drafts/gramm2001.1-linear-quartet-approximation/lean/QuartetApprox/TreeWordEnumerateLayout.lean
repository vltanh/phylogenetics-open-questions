module
public import QuartetApprox.TreeWordEnumerateData
@[expose] public section
namespace QuartetApprox.TreeWordEnumerate
open WordProgram
variable {K : Nat}

def headSlots (l : Layer K) : Fin 3 → Fin (K+1) := ![l.bound,l.counter,l.temp]

theorem head_index_counter {l : Layer K} {ls : List (Layer K)} {writes : Finset (Fin (K+1))}
    (h : WellFormed (l::ls) writes) : l.index≠l.counter := by
  have hd : (l.index::l.counter::l.temp::workRegisters ls).Nodup := h.distinct
  intro he
  exact (List.nodup_cons.mp hd).1 (by simp [he])

theorem head_index_temp {l : Layer K} {ls : List (Layer K)} {writes : Finset (Fin (K+1))}
    (h : WellFormed (l::ls) writes) : l.index≠l.temp := by
  have hd : (l.index::l.counter::l.temp::workRegisters ls).Nodup := h.distinct
  intro he
  exact (List.nodup_cons.mp hd).1 (by simp [he])

theorem head_counter_temp {l : Layer K} {ls : List (Layer K)} {writes : Finset (Fin (K+1))}
    (h : WellFormed (l::ls) writes) : l.counter≠l.temp := by
  have hd : (l.counter::l.temp::workRegisters ls).Nodup := h.distinct.of_cons
  intro he
  exact (List.nodup_cons.mp hd).1 (by simp [he])

theorem head_work_tail {l : Layer K} {ls : List (Layer K)} {writes : Finset (Fin (K+1))}
    (h : WellFormed (l::ls) writes) (i : Fin (K+1))
    (head : i=l.index ∨ i=l.counter ∨ i=l.temp) : i∉workRegisters ls := by
  have hd : (l.index::l.counter::l.temp::workRegisters ls).Nodup := h.distinct
  rcases head with rfl | rfl | rfl
  · intro ht; exact (List.nodup_cons.mp hd).1 (by simp [ht])
  · intro ht; exact (List.nodup_cons.mp hd.of_cons).1 (by simp [ht])
  · exact (List.nodup_cons.mp hd.of_cons.of_cons).1

theorem head_work_not_mutable {l : Layer K} {ls : List (Layer K)} {writes : Finset (Fin (K+1))}
    (h : WellFormed (l::ls) writes) (i : Fin (K+1))
    (head : i=l.index ∨ i=l.counter ∨ i=l.temp) : i∉mutable ls writes := by
  simp only [mutable,Finset.mem_union,List.mem_toFinset,not_or]
  exact ⟨head_work_tail h i head,h.workWrites i (by simp only [workRegisters,List.mem_cons]; tauto)⟩

theorem head_bound_not_mutable {l : Layer K} {ls : List (Layer K)} {writes : Finset (Fin (K+1))}
    (h : WellFormed (l::ls) writes) : l.bound∉mutable ls writes := by
  simp only [mutable,Finset.mem_union,List.mem_toFinset,not_or]
  refine ⟨?_,h.boundWrites l (by simp)⟩
  intro hi
  exact h.boundWork l (by simp) l.bound (mem_work_tail l ls hi) rfl

theorem headSlots_injective {l : Layer K} {ls : List (Layer K)} {writes : Finset (Fin (K+1))}
    (h : WellFormed (l::ls) writes) : Function.Injective (headSlots l) := by
  have bc := h.boundWork l (by simp) l.counter (by simp [workRegisters])
  have bt := h.boundWork l (by simp) l.temp (by simp [workRegisters])
  have ct := head_counter_temp h
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [headSlots]

theorem mutable_head_frame {l : Layer K} {ls : List (Layer K)} {writes : Finset (Fin (K+1))}
    {r final : RegisterFile K}
    (frame : StreamFrame (streamMutable (mutable ls writes) (headSlots l) l.index) final r) :
    StreamFrame (mutable (l::ls) writes) final r := by
  intro j hj
  apply frame j
  simpa only [streamMutable,headSlots,Matrix.cons_val,mutable,workRegisters,List.toFinset_cons,
    Finset.mem_insert,Finset.mem_union,not_or,and_assoc] using hj

end QuartetApprox.TreeWordEnumerate
