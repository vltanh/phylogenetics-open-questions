module
public import MultideckSampling
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight SamplingCounts

/-- An original leaf is identified by its successive choices of daughter. -/
def Tip : Tree → Type
  | .leaf => Unit
  | .node a b => Tip a ⊕ Tip b

/-- A marker records a Boolean decision separately at each original leaf. -/
def Marker : Tree → Type
  | .leaf => Bool
  | .node a b => Marker a × Marker b

def maskEquiv : (H:Tree) → (Tip H → Bool) ≃ Marker H
  | .leaf => ⟨fun f=>f (),fun x _=>x,fun f=>by funext u;cases u;rfl,fun _=>rfl⟩
  | .node a b => (Equiv.sumArrowEquivProdArrow (Tip a) (Tip b) Bool).trans
      (Equiv.prodCongr (maskEquiv a) (maskEquiv b))

def marks : (H:Tree) → List (Marker H)
  | .leaf => [false,true]
  | .node a b => (marks a).product (marks b)

theorem marks_complete (H:Tree) (b:Marker H) : b∈marks H := by
  induction H with
  | leaf=>change (b:Bool)∈[false,true];cases b <;> decide
  | node l r il ir=>exact List.mem_product.mpr ⟨il b.1,ir b.2⟩

theorem marks_nodup (H:Tree) : (marks H).Nodup := by
  induction H with
  | leaf=>change [false,true].Nodup;decide
  | node l r il ir=>exact il.product ir

/-- Suppressing unary vertices is exactly the Option-valued join. -/
def restrictMark : (H:Tree) → Marker H → Option Tree
  | .leaf,b => cond b (some .leaf) none
  | .node l r,b => join (restrictMark l b.1) (restrictMark r b.2)

def markedSize : (H:Tree) → Marker H → ℕ
  | .leaf,b => cond b 1 0
  | .node l r,b => markedSize l b.1+markedSize r b.2

theorem restriction_size (H:Tree) (m:Marker H) : SamplingCounts.order (restrictMark H m)=markedSize H m := by
  induction H with
  | leaf=>cases m <;> rfl
  | node l r il ir=>exact (order_join _ _).trans (congrArg₂ Nat.add (il m.1) (ir m.2))

def masks (H:Tree) : List (Tip H→Bool) := (marks H).map (maskEquiv H).symm

theorem masks_complete (H:Tree) (f:Tip H→Bool) : f∈masks H :=
  List.mem_map.mpr ⟨_,marks_complete H (maskEquiv H f),(maskEquiv H).symm_apply_apply f⟩

theorem masks_nodup (H:Tree) : (masks H).Nodup :=
  (marks_nodup H).map (maskEquiv H).symm.injective

theorem marks_run (H:Tree) (f:Option Tree→ℕ) :
    run (marks H) (fun m=>f (restrictMark H m))=run (choices H) f := by
  induction H generalizing f with
  | leaf=>rfl
  | node l r il ir=>
    change run ((marks l).product (marks r))
      (fun m:Marker l × Marker r=>f (join (restrictMark l m.1) (restrictMark r m.2)))=_
    rw [List.product,run_flat,run_choices_node]
    simp only [run_map]
    refine Eq.trans ?_ (il (fun s=>run (choices r) (fun t=>f (join s t))))
    apply congrArg (run (marks l))
    funext m
    exact ir (fun t=>f (join (restrictMark l m) t))

/-- The multiplicity counts exactly the subsets of the original leaf positions
whose induced, unary-suppressed tree has the unordered shape of t. -/
theorem multiplicity_on_original_leaves (t H:Tree) :
    run (masks H) (fun f=>hit t (restrictMark H (maskEquiv H f)))=multiplicity t H := by
  rw [masks,run_map]
  simp only [Equiv.apply_symm_apply]
  rw [marks_run,choices_hit]

inductive UnorderedIso : Tree→Tree→Prop
  | leaf : UnorderedIso .leaf .leaf
  | straight {a b c d} : UnorderedIso a c → UnorderedIso b d → UnorderedIso (.node a b) (.node c d)
  | swapped {a b c d} : UnorderedIso a d → UnorderedIso b c → UnorderedIso (.node a b) (.node c d)

theorem iso_iff_code (a b:Tree) : UnorderedIso a b ↔ code a=code b := by
  constructor
  · intro h;induction h with
    | leaf=>rfl
    | straight _ _ ih jh=>simp only [code,ih,jh]
    | swapped _ _ ih jh=>simp only [code,ih,jh,fork_comm]
  · induction a generalizing b with
    | leaf=>cases b with
      | leaf=>intro _;exact .leaf
      | node c d=>intro e;exact ((fork_pos ..).ne e).elim
    | node l r il ir=>cases b with
      | leaf=>intro e;exact ((fork_pos ..).ne' e).elim
      | node c d=>intro e;rcases fork_inj e with ⟨x,y⟩|⟨x,y⟩
                  · exact .straight (il _ x) (ir _ y)
                  · exact .swapped (il _ x) (ir _ y)
end TreeReconstruction
