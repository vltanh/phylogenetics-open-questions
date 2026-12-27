module
public import QuartetApprox.TreeWordLocalStore
@[expose] public section
namespace QuartetApprox.TreeWordLocalCollection

def storedWords {I : Type} (done : List I) (N : I → Tree Nat) : List Bool :=
  encodeWords (done.reverse.map (fun i => outputCode (N i)))

theorem storedWords_nil {I : Type} (N : I → Tree Nat) : storedWords [] N=[] := rfl

theorem storedWords_update {I : Type} [DecidableEq I] (done : List I) (N : I → Tree Nat)
    (i : I) (fresh : i∉done) (tree : Tree Nat) :
    storedWords (done++[i]) (Function.update N i tree)=encodeWord (outputCode tree)++storedWords done N := by
  have hsame : done.reverse.map (fun j => outputCode (Function.update N i tree j))=
      done.reverse.map (fun j => outputCode (N j)) := by
    apply List.map_congr_left
    intro j hj
    have hji : j≠i := by intro he; subst j; exact fresh (List.mem_reverse.mp hj)
    rw [Function.update_of_ne hji]
  simp only [storedWords,List.reverse_append,List.reverse_singleton,List.map_append,List.map_cons,List.map_nil,
    Function.update_self,encodeWords_append,encodeWords_cons,encodeWords_nil,List.append_nil,hsame]

theorem storedWords_length {I : Type} (done : List I) (N : I → Tree Nat) (R : Nat)
    (bounded : ∀ i∈done,(outputCode (N i)).length ≤ R) :
    (storedWords done N).length ≤ done.length*(2*R+1) := by
  have hb := TreeWordLocalInput.encodeWords_length_bound
    (done.reverse.map (fun i => outputCode (N i))) R (by
      intro word hw
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
      exact bounded i (List.mem_reverse.mp hi))
  simpa only [storedWords,List.length_map,List.length_reverse] using hb

theorem fresh_of_split {I : Type} (done rest : List I) (i : I) (unique : (done++i::rest).Nodup) : i∉done := by
  induction done with
  | nil => simp
  | cons j done ih =>
    have hu : (j::(done++i::rest)).Nodup := unique
    obtain ⟨hhead,htail⟩ := List.nodup_cons.mp hu
    intro hm
    rcases List.mem_cons.mp hm with h | h
    · subst i
      exact hhead (List.mem_append_right done (List.mem_cons_self))
    · exact ih htail h

theorem storedWords_complete (E : Nat) (N : Fin E → Tree Nat) :
    storedWords (List.finRange E).reverse N=encodeWords ((List.finRange E).map (fun i => outputCode (N i))) := by
  simp only [storedWords,List.reverse_reverse]

theorem updated_valid {I : Type} [DecidableEq I] (property : I → Tree Nat → Prop)
    (done : List I) (N : I → Tree Nat) (i : I) (fresh : i∉done) (tree : Tree Nat)
    (valid : ∀ j∈done,property j (N j)) (newValid : property i tree) :
    ∀ j∈done++[i],property j (Function.update N i tree j) := by
  intro j hj
  rcases List.mem_append.mp hj with h | h
  · have hji : j≠i := by intro he; subst j; exact fresh h
    rw [Function.update_of_ne hji]
    exact valid j h
  · have he : j=i := by simpa only [List.mem_singleton] using h
    subst j
    simpa only [Function.update_self] using newValid

end QuartetApprox.TreeWordLocalCollection
