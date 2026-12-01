module
public import QuartetApprox.TreeWordClassify
@[expose] public section
namespace QuartetApprox.TreeWordClassAt
open WordProgram
open TreeWordRelabel (unary)
variable {K : Nat}

def words (classes : List (Fin 3)) := classes.map (fun c => unary c.val)
def before (classes : List (Fin 3)) (x : Nat) := words (classes.take x)
def after (classes : List (Fin 3)) (x : Nat) := words (classes.drop (x+1))

theorem split_words (classes : List (Fin 3)) (x : Nat) (hx : x<classes.length) :
    words classes=before classes x++unary classes[x].val::after classes x := by
  have hs := List.take_append_drop (x+1) classes
  rw [List.take_succ_eq_append_getElem hx,List.append_assoc,List.singleton_append] at hs
  simpa only [words,before,after,List.map_append,List.map_cons] using (congrArg words hs).symm

theorem before_length (classes : List (Fin 3)) (x : Nat) (hx : x<classes.length) :
    (before classes x).length=x := by
  simp only [before,words,List.length_map,List.length_take]
  omega

noncomputable def registers (slot : Fin 6 → Fin (K+1)) (classes : List (Fin 3))
    (x : Nat) (hx : x<classes.length) (r : RegisterFile K) :=
  TreeWordClassify.registers slot (after classes x) classes[x].val r

/-- Literal read-only indexed lookup in the complete unary class array,
with the actual class returned in finite control and all work bounded. -/
theorem eval_at (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (classes : List (Fin 3)) (x : Nat) (hx : x<classes.length)
    (r : RegisterFile K) (S : Nat) (hsize : ∀ i,(r i).length ≤ S)
    (array : r (slot 0)=encodeWords (words classes)) (index : r (slot 1)=unary x) :
    (TreeWordClassify.program 2 slot).eval (35*(S+1))
      ⟨(TreeWordClassify.program 2 slot).start,r⟩=
      some ⟨.second (.done classes[x]),registers slot classes x hx r⟩ := by
  have ha : r (slot 0)=encodeWords (before classes x++unary classes[x].val::after classes x) := by
    rw [array,split_words classes x hx]
  have hind : r (slot 1)=unary (before classes x).length := by
    rw [before_length classes x hx,index]
  exact TreeWordClassify.eval_classify_poly 2 slot hi (before classes x) (after classes x)
    classes[x] r S hsize ha hind

theorem registers_bound (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (classes : List (Fin 3)) (x : Nat) (hx : x<classes.length)
    (r : RegisterFile K) (S : Nat) (hsize : ∀ i,(r i).length ≤ S)
    (array : r (slot 0)=encodeWords (words classes)) :
    ∀ i,(registers slot classes x hx r i).length ≤ S := by
  apply TreeWordClassify.registers_bound slot hi (before classes x) (after classes x) classes[x].val r S hsize
  rw [array,split_words classes x hx]

end QuartetApprox.TreeWordClassAt
