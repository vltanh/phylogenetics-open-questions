module
public import QuartetApprox.MinCutWordProblem
@[expose] public section
namespace QuartetApprox.MinCut.Word.Forest

def wire (ps : List Problem) : List Bool := encodeWords (ps.map Problem.wire)
def vertices (ps : List Problem) : Nat := (ps.map (fun p => p.vertices.length)).sum
def nodes (ps : List Problem) : Nat := (ps.map Problem.nodes).sum
def codeSize (ps : List Problem) : Nat := (ps.map Problem.codeSize).sum
def code (ts : List (Tree Nat)) : List Bool := ts.flatMap outputCode
def Solutions (ps : List Problem) (ts : List (Tree Nat)) : Prop := List.Forall₂ Problem.Solution ps ts

structure Bounded (L : Nat) (ps : List Problem) : Prop where
  valid : ∀ p∈ps,p.Valid
  wire : ∀ p∈ps,p.wire.length≤L
  vertices : vertices ps≤L

theorem length_le_vertices (L : Nat) (ps : List Problem) (bounded : Bounded L ps) : ps.length≤vertices ps := by
  induction ps with
  | nil => simp [vertices]
  | cons p ps ih =>
    have valid := bounded.valid p (by simp)
    have positive := valid.positive p
    have tailBound : Bounded L ps := ⟨fun q hq => bounded.valid q (List.mem_cons_of_mem p hq),
      fun q hq => bounded.wire q (List.mem_cons_of_mem p hq),by
        have h := bounded.vertices
        simp only [vertices,List.map_cons,List.sum_cons] at h ⊢
        omega⟩
    have tail := ih tailBound
    simp only [List.length_cons,vertices,List.map_cons,List.sum_cons] at tail ⊢
    omega

theorem wire_bound (L : Nat) (ps : List Problem) (bounded : Bounded L ps) : (wire ps).length≤LocalStorage.budget L := by
  have each : ∀ w∈ps.map Problem.wire,w.length≤L := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact bounded.wire p hp
  have encoded := encodeWords_length_bound (ps.map Problem.wire) L each
  have count : ps.length≤L := (length_le_vertices L ps bounded).trans bounded.vertices
  have product := Nat.mul_le_mul_right (2*L+1) count
  have bound : (wire ps).length≤ps.length*(2*L+1) := by simpa only [wire,List.length_map] using encoded
  exact bound.trans (product.trans (LocalStorage.budget_stack L))

theorem nodes_bound (L : Nat) (ps : List Problem) (bounded : Bounded L ps) : nodes ps≤2*L := by
  have total : nodes ps≤2*vertices ps := by
    clear bounded
    induction ps with
    | nil => simp [nodes,vertices]
    | cons p ps ih =>
      have subtract : p.nodes≤2*p.vertices.length := Nat.sub_le _ _
      simp only [nodes,vertices,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have count := bounded.vertices
  omega

inductive Step (parent : Problem) (tail : List Problem) (acc : List Bool) : List Problem → List Bool → Prop
  | tip (x : Nat) (singleton : parent.vertices=[x]) :
      Step parent tail acc tail ((outputCode (.tip x)).reverse++acc)
  | split (left right : Problem) (certificate : parent.Split left right)
      (leftWire : left.wire.length≤parent.wire.length) (rightWire : right.wire.length≤parent.wire.length) :
      Step parent tail acc (left::right::tail) (false::acc)

theorem Step.nodes (parent : Problem) (tail : List Problem) (acc : List Bool)
    (after : List Problem) (next : List Bool) (step : Step parent tail acc after next) :
    Forest.nodes (parent::tail)=Forest.nodes after+1 := by
  cases step with
  | tip x singleton => simp [Forest.nodes,Problem.nodes,singleton,Nat.add_comm]
  | split left right certificate leftWire rightWire =>
    have count := certificate.nodes parent left right
    simp only [Forest.nodes,List.map_cons,List.sum_cons] at count ⊢
    omega

theorem Step.codeSize (parent : Problem) (tail : List Problem) (acc : List Bool)
    (after : List Problem) (next : List Bool) (step : Step parent tail acc after next) :
    acc.length+Forest.codeSize (parent::tail)=next.length+Forest.codeSize after := by
  cases step with
  | tip x singleton =>
    simp only [Forest.codeSize,List.map_cons,List.sum_cons,Problem.codeSize,singleton,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,outputCode,List.length_append,List.length_reverse,List.length_replicate]
    omega
  | split left right certificate leftWire rightWire =>
    have cost := certificate.codeSize parent left right
    simp only [Forest.codeSize,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem Step.bounded (L : Nat) (parent : Problem) (tail : List Problem) (acc : List Bool)
    (after : List Problem) (next : List Bool) (step : Step parent tail acc after next)
    (bounded : Bounded L (parent::tail)) : Bounded L after := by
  have tailValid : ∀ q∈tail,q.Valid := fun q hq => bounded.valid q (List.mem_cons_of_mem parent hq)
  have tailWire : ∀ q∈tail,q.wire.length≤L := fun q hq => bounded.wire q (List.mem_cons_of_mem parent hq)
  have parentWire := bounded.wire parent (by simp)
  have count := bounded.vertices
  simp only [vertices,List.map_cons,List.sum_cons] at count
  cases step with
  | tip x singleton =>
    refine ⟨tailValid,tailWire,?_⟩
    simp only [vertices]
    omega
  | split left right certificate leftWire rightWire =>
    refine ⟨?_,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact certificate.leftValid
      rcases List.mem_cons.mp hq with rfl | hq
      · exact certificate.rightValid
      exact tailValid q hq
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact leftWire.trans parentWire
      rcases List.mem_cons.mp hq with rfl | hq
      · exact rightWire.trans parentWire
      exact tailWire q hq
    · have eq := certificate.vertex_count parent left right
      simp only [vertices,List.map_cons,List.sum_cons]
      omega

theorem Step.lift_solution (parent : Problem) (tail : List Problem) (acc : List Bool)
    (after : List Problem) (next : List Bool) (step : Step parent tail acc after next)
    (trees : List (Tree Nat)) (solutions : Solutions after trees) :
    ∃ beforeTrees,Solutions (parent::tail) beforeTrees ∧
      (code trees).reverse++next=(code beforeTrees).reverse++acc := by
  cases step with
  | tip x singleton =>
    refine ⟨Tree.tip x::trees,List.Forall₂.cons (Problem.tip_solution parent x singleton) solutions,?_⟩
    simp only [code,List.flatMap_cons,List.reverse_append,List.append_assoc]
  | split left right certificate leftWire rightWire =>
    cases trees with
    | nil => cases solutions
    | cons l rest =>
      cases rest with
      | nil => cases solutions with | cons hl rest => cases rest
      | cons r trees =>
        cases solutions with
        | cons hl rest =>
          cases rest with
          | cons hr tailSolutions =>
            refine ⟨Tree.fork l r::trees,List.Forall₂.cons (certificate.join parent left right l r hl hr) tailSolutions,?_⟩
            simp only [code,List.flatMap_cons,outputCode,List.reverse_cons,List.reverse_append,
              List.append_assoc,List.append_nil,List.singleton_append]

end QuartetApprox.MinCut.Word.Forest
