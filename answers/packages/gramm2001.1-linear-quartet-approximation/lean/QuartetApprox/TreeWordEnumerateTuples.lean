module
public import QuartetApprox.TreeWordEnumerateData
@[expose] public section
namespace QuartetApprox.TreeWordEnumerate

/-- Outside-first Cartesian enumeration; zero coordinates give one empty
tuple, while an empty range gives no tuples. -/
def tuples : List Nat → List (List Nat)
  | [] => [[]]
  | n::ns => (List.range n).flatMap (fun i => (tuples ns).map (i::·))

def Bounded (tuple ns : List Nat) : Prop := List.Forall₂ (·<·) tuple ns

theorem mem_tuples (ns tuple : List Nat) : tuple∈tuples ns ↔ Bounded tuple ns := by
  induction ns generalizing tuple with
  | nil =>
    cases tuple with
    | nil => simp [tuples,Bounded]
    | cons x xs => simp [tuples,Bounded]
  | cons n ns ih =>
    cases tuple with
    | nil => simp [tuples,Bounded]
    | cons x xs =>
      simp only [tuples,List.mem_flatMap,List.mem_range,List.mem_map]
      constructor
      · rintro ⟨i,hi,ys,hy,eq⟩
        have same : i=x ∧ ys=xs := List.cons.inj eq
        rcases same with ⟨rfl,rfl⟩
        exact List.Forall₂.cons hi ((ih ys).1 hy)
      · intro bounded
        obtain ⟨hx,hxs⟩ := List.forall₂_cons.mp bounded
        exact ⟨x,hx,xs,(ih xs).2 hxs,rfl⟩

theorem tuple_length {ns tuple : List Nat} (h : tuple∈tuples ns) : tuple.length=ns.length :=
  (mem_tuples ns tuple).1 h |>.length_eq

/-- The semantic fold in the same order visited by the nested controller. -/
def fold {α : Type} (next : List Nat → α → α) (ns : List Nat) (initial : α) :=
  (tuples ns).foldl (fun state tuple => next tuple state) initial

@[simp] theorem fold_nil {α : Type} (next : List Nat → α → α) (initial : α) :
    fold next [] initial=next [] initial := rfl

theorem fold_cons {α : Type} (next : List Nat → α → α) (n : Nat) (ns : List Nat) (initial : α) :
    fold next (n::ns) initial=(List.range n).foldl
      (fun state i => fold (fun tuple state => next (i::tuple) state) ns state) initial := by
  unfold fold
  simp only [tuples,List.foldl_flatMap,List.foldl_map,Function.comp_def]

end QuartetApprox.TreeWordEnumerate
