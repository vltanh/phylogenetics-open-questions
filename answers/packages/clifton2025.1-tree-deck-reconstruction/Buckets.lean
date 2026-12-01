module
public import Reconstruction
public import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight Finset

def joins (A B:List Tree) := A.flatMap fun a=>B.map (fun b=>LeafGrowth.Tree.node a b)
def sampled : Tree→List Tree
  | .leaf=>[.leaf]
  | .node A B=>sampled A++sampled B++joins (sampled A) (sampled B)

def layer (H:Tree) (k:ℕ) := (sampled H).filter (fun t=>leaves t==k)

theorem sampled_codes (H:Tree) : (sampled H).map code=cards H := by
  induction H with
  | leaf=>rfl
  | node A B ia ib=>
    simp only [sampled,cards,List.map_append,ia,ib]
    congr 1
    rw [←ia,←ib];simp [joins,cross,List.map_flatMap,List.flatMap_map,Function.comp_def,code]

private theorem count_filter (xs:List Tree) (t:Tree) (k:ℕ) :
    ((xs.filter (fun s=>leaves s==k)).map code).count (code t)=
      if leaves t=k then (xs.map code).count (code t) else 0 := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    by_cases eq:code a=code t
    · have sz:=code_size eq
      by_cases ok:leaves t=k <;> simp [eq,sz,ok,ih]
    · by_cases here:leaves a=k <;> by_cases there:leaves t=k <;> simp [eq,here,there,ih]

theorem layer_count (H t:Tree) (k:ℕ) : ((layer H k).map code).count (code t)=
    if leaves t=k then multiplicity t H else 0 := by rw [layer,count_filter,sampled_codes,multiplicity]

theorem layer_perm {A B k} (h:SameMulti k A B) : List.Perm ((layer A k).map code) ((layer B k).map code) := by
  apply List.perm_iff_count.mpr
  intro i
  by_cases existsShape:∃t:Tree,code t=i
  · obtain ⟨t,rfl⟩:=existsShape;rw [layer_count,layer_count]
    split_ifs with eq
    · exact h t eq
    · rfl
  · have z (T:Tree) : ((layer T k).map code).count i=0:=by
      apply List.count_eq_zero.mpr
      intro m;obtain ⟨t,_,e⟩:=List.mem_map.mp m;exact existsShape ⟨t,e⟩
    rw [z,z]

private noncomputable def decoded (i:ℕ) : Tree := by
  classical
  exact if h:∃t:Tree,code t=i then Classical.choose h else .leaf

private theorem decoded_code (t:Tree) : code (decoded (code t))=code t := by
  rw [decoded,dite_eq_left (show ∃s:Tree,code s=code t from ⟨_,rfl⟩)]
  exact Classical.choose_spec (show ∃s:Tree,code s=code t from ⟨_,rfl⟩)

theorem layer_exchange {A B k} (h:SameMulti k A B) (f:Tree→ℕ)
    (inv:∀s t,code s=code t → f s=f t) :
    ((layer A k).map f).sum=((layer B k).map f).sum := by
  have eq:(f∘decoded)∘code=f:=by funext s;exact inv _ _ (decoded_code s)
  have u:=((layer_perm h).map (f∘decoded)).sum_eq
  simpa only [List.map_map,eq] using u

def orderCount (xs:List Tree) (i:ℕ) := (xs.filter (fun t=>leaves t==i)).length

private theorem order_zero (xs:List Tree) : orderCount xs 0=0 := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp [orderCount,(leaves_pos a).ne'] at ih ⊢;exact ih

private theorem order_join (xs ys:List Tree) (k:ℕ) :
    orderCount (joins xs ys) k=∑i∈range (k+1),orderCount xs i*orderCount ys (k-i) := by
  induction xs with
  | nil=>simp [joins,orderCount]
  | cons a xs ih=>
    have cons_count (i:ℕ): orderCount (a::xs) i=(if leaves a=i then 1 else 0)+orderCount xs i := by
      by_cases eq:leaves a=i <;> simp [orderCount,eq,add_comm]
    simp_rw [cons_count,add_mul,Finset.sum_add_distrib]
    have lane :
        orderCount (ys.map (fun b=>LeafGrowth.Tree.node a b)) k =
          if leaves a≤k then orderCount ys (k-leaves a) else 0 := by
      clear ih
      induction ys with
      | nil=>simp [orderCount]
      | cons b ys iy=>
        by_cases small:leaves a≤k
        · simp only [small,ite_true,orderCount] at iy ⊢
          by_cases yes:leaves a+leaves b=k <;>
            simp [leaves,yes,show (leaves b=k-leaves a)↔leaves a+leaves b=k by omega,iy]
        · simp only [small,ite_false,orderCount] at iy ⊢
          simp [leaves,show leaves a+leaves b≠k by omega,iy]
    have pivot : (∑ i∈range (k+1), (if leaves a=i then 1 else 0)*orderCount ys (k-i)) =
        if leaves a≤k then orderCount ys (k-leaves a) else 0 := by
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff]
    rw [pivot,←ih,←lane]
    simp [joins,orderCount]

/-- Include the empty card so that root sampling is ordinary binomial convolution. -/
private def augmented (xs:List Tree) (i:ℕ) := (if i=0 then 1 else 0)+orderCount xs i

private theorem augmented_join (A B:Tree) (k:ℕ) :
    augmented (sampled (.node A B)) k =
      ∑i∈range (k+1),augmented (sampled A) i*augmented (sampled B) (k-i) := by
  let X:=sampled A;let Y:=sampled B
  have sum0 (f:ℕ→ℕ) : (∑i∈range (k+1),(if i=0 then 1 else 0)*f i)=f 0 := by simp [ite_mul]
  have sumK (f:ℕ→ℕ) : (∑i∈range (k+1), f i*(if k-i=0 then 1 else 0))=f k := by
    calc
      _ = ∑i∈range (k+1),if i=k then f i else 0 := by
        apply Finset.sum_congr rfl;intro i hi;have:=Finset.mem_range.mp hi
        by_cases h:i=k <;> simp [h,show (k-i=0)↔i=k by omega]
      _ = _ := by simp
  have join_append (x y:List Tree) : orderCount (x++y) k=orderCount x k+orderCount y k:=by simp [orderCount]
  simp only [augmented,add_mul,mul_add,Finset.sum_add_distrib,sum0,sumK,sampled,join_append,order_join,Nat.sub_zero]
  ring

theorem layer_length (H:Tree) {k:ℕ} (hk:0<k) : (layer H k).length=(leaves H).choose k := by
  suffices ∀ i,augmented (sampled H) i=(leaves H).choose i by
    simpa [augmented,hk.ne',orderCount,layer] using this k
  induction H with
  | leaf=>intro i;cases i with
    | zero=>rfl
    | succ i=>cases i with
      | zero=>rfl
      | succ i=>simp [augmented,orderCount,sampled,leaves,Nat.choose_eq_zero_of_lt (show 1 < i+1+1 by omega)]
  | node A B ia ib=>
    intro i;rw [augmented_join,leaves,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (leaves A).choose a * (leaves B).choose b)]
    simp only [ia,ib]
end TreeReconstruction
