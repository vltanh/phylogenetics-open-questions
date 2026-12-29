module
public import Buckets
import Mathlib.Tactic
@[expose] public section
namespace TreeReconstruction
open LeafGrowth UniversalHeight
namespace SamplingCounts

/-- Sum an observable over a finite list, retaining multiplicities. -/
def run {α : Type} (xs : List α) (f : α → ℕ) := (xs.map f).sum

theorem run_cons {α : Type} (a : α) (s : List α) (f : α → ℕ) :
    run (a::s) f = f a+run s f := rfl

theorem run_add {α : Type} (s : List α) (f g : α → ℕ) :
    run s (fun x => f x+g x)=run s f+run s g := by
  induction s <;> simp [run, *]; omega

theorem run_mul {α : Type} (s : List α) (c : ℕ) (f : α → ℕ) :
    run s (fun x => c*f x)=c*run s f := by
  induction s with
  | nil => simp [run]
  | cons x s ih => simp only [run_cons,ih,Nat.mul_add]

theorem run_const {α : Type} (s : List α) (c : ℕ) :
    run s (fun _ => c)=s.length*c := by induction s <;> simp [run, *,Nat.add_mul,Nat.add_comm]

theorem run_swap {α β : Type} (s : List α) (t : List β) (f : α → β → ℕ) :
    run s (fun a => run t (f a))=run t (fun b => run s (fun a => f a b)) := by
  induction s with
  | nil => simp [run]
  | cons x l ih => simp only [run_cons,run_add,ih]

theorem run_map {α β : Type} (s : List α) (f : α → β) (g : β → ℕ) :
    run (s.map f) g=run s (fun a => g (f a)) := by simp [run,Function.comp_def]

theorem run_flat {α β : Type} (s : List α) (f : α → List β) (g : β → ℕ) :
    run (s.flatMap f) g=run s (fun a => run (f a) g) := by
  induction s <;> simp_all [run,List.flatMap_cons]

def join : Option Tree → Option Tree → Option Tree
  | none,y => y
  | x,none => x
  | some a,some b => some (.node a b)

def order : Option Tree → ℕ
  | none => 0
  | some t => leaves t

theorem order_join (a b : Option Tree) : order (join a b)=order a+order b := by
  cases a <;> cases b <;> simp [order,join,leaves]

/-- All selections, including the empty selection. -/
def choices : Tree → List (Option Tree)
  | .leaf => [none,some .leaf]
  | .node a b => (choices a).flatMap fun s => (choices b).map (join s)

/-- Delete one chosen leaf and suppress its unary parent. -/
def deleteTree : Tree → List (Option Tree)
  | .leaf => [none]
  | .node a b => (deleteTree a).map (fun s => join s (some b)) ++
                 (deleteTree b).map (join (some a))

def del : Option Tree → List (Option Tree)
  | none => []
  | some t => deleteTree t

@[simp] theorem join_none (s : Option Tree) : join s none=s := by cases s <;> rfl

theorem run_del_join (a b : Option Tree) (f : Option Tree → ℕ) :
    run (del (join a b)) f=run (del a) (fun s => f (join s b))+
      run (del b) (fun s => f (join a s)) := by
  cases b with
  | none => simp [del,run]
  | some b => cases a <;> simp [join,del,deleteTree,run,Function.comp_def]

theorem run_choices_node (a b : Tree) (f : Option Tree → ℕ) :
    run (choices (.node a b)) f=run (choices a) (fun s => run (choices b) (fun t => f (join s t))) := by
  simp [choices,run_flat,run_map]

/-- Counting pairs of selections which differ by one tip. The order term
counts choices of a marked leaf retained by the smaller selection. -/
theorem deletion_identity (H : Tree) (f : Option Tree → ℕ) :
    run (choices H) (fun r => run (del r) f) +
      run (choices H) (fun r => order r*f r) = leaves H*run (choices H) f := by
  induction H generalizing f with
  | leaf => simp [choices,order,del,deleteTree,run,leaves]
  | node a b ha hb =>
    let A := choices a
    let B := choices b
    let F := fun s t => f (join s t)
    have left (t : Option Tree) := ha (fun s => F s t)
    have right (s : Option Tree) := hb (fun t => F s t)
    change ∀t,run A (fun r => run (del r) (fun u => F u t))+run A (fun r => order r*F r t) =
      leaves a*run A (fun u => F u t) at left
    change ∀s,run B (fun r => run (del r) (F s))+run B (fun r => order r*F s r) =
      leaves b*run B (F s) at right
    simp only [run_choices_node,run_del_join,order_join,leaves,Nat.add_mul,run_add]
    change run A (fun s => run B (fun t => run (del s) (fun u => F u t))) +
      run A (fun s => run B (fun t => run (del t) (F s))) +
      (run A (fun s => run B (fun t => order s*F s t))+
       run A (fun s => run B (fun t => order t*F s t))) =
       leaves a*run A (fun s => run B (F s))+leaves b*run A (fun s => run B (F s))
    have ll : run A (fun s => run B (fun t => run (del s) (fun u => F u t)))+
        run A (fun s => run B (fun t => order s*F s t)) = leaves a*run A (fun s => run B (F s)) := by
      rw [run_swap A B,run_swap A B,←run_add]
      simp_rw [left]
      rw [run_mul,run_swap B A]
    have rr : run A (fun s => run B (fun t => run (del t) (F s)))+
        run A (fun s => run B (fun t => order t*F s t)) = leaves b*run A (fun s => run B (F s)) := by
      rw [←run_add]
      simp_rw [right]
      rw [run_mul]
    omega


def signature (r : Option Tree) := r.map code

theorem signature_join {a b c d : Option Tree} (ac : signature a=signature c)
    (bd : signature b=signature d) : signature (join a b)=signature (join c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [signature,join,code]

theorem signature_comm (a b : Option Tree) : signature (join a b)=signature (join b a) := by
  cases a <;> cases b <;> simp [signature,join,code,fork_comm]

theorem delete_invariant {T U : Tree} (e : code T=code U)
    {f g : Option Tree → ℕ} (inv : ∀s t,signature s=signature t → f s=g t) :
    run (deleteTree T) f=run (deleteTree U) g := by
  induction T generalizing U f g with
  | leaf => cases U with
    | leaf => simpa [deleteTree,run] using inv none none rfl
    | node a b => exact ((fork_pos ..).ne' e.symm).elim
  | node a b ia ib => cases U with
    | leaf => exact ((fork_pos ..).ne' e).elim
    | node c d =>
      change run (del (join (some a) (some b))) f=run (del (join (some c) (some d))) g
      rw [run_del_join,run_del_join]
      rcases fork_inj e with ⟨ac,bd⟩|⟨ad,bc⟩
      · exact congrArg₂ Nat.add (ia ac (fun s t eq => inv _ _ (signature_join eq (congrArg some bd))))
          (ib bd (fun s t eq => inv _ _ (signature_join (congrArg some ac) eq)))
      · rw [Nat.add_comm (run (del (some c)) _) _]
        exact congrArg₂ Nat.add
          (ia ad (fun s t eq => inv _ _ ((signature_join (b:=some b) (d:=some c) eq (congrArg some bc)).trans (signature_comm t (some c)))))
          (ib bc (fun s t eq => inv _ _ ((signature_join (a:=some a) (c:=some d) (congrArg some ad) eq).trans (signature_comm (some d) t))))

theorem deletion_size {r s : Option Tree} (m : s∈del r) : order s+1=order r := by
  cases r with
  | none => simp [del] at m
  | some T =>
    induction T generalizing s with
    | leaf => simp [del,deleteTree] at m;subst s;rfl
    | node a b ia ib =>
      simp only [del,deleteTree,List.mem_append,List.mem_map] at m
      rcases m with ⟨t,tm,rfl⟩|⟨t,tm,rfl⟩
      · rw [order_join];change order t+leaves b+1=leaves a+leaves b
        have h := ia tm;change order t+1=leaves a at h;omega
      · rw [order_join];change leaves a+order t+1=leaves a+leaves b
        have h := ib tm;change order t+1=leaves b at h;omega

def hit (t : Tree) (r : Option Tree) : ℕ := if signature r=some (code t) then 1 else 0

theorem hit_order (T : Tree) (r : Option Tree) (h : hit T r≠0) : order r=leaves T := by
  cases r with
  | none => simp [hit,signature] at h
  | some s =>
    by_cases eq : code s=code T
    · exact code_size eq
    · simp [hit,signature,eq] at h

theorem run_eq_zero {α : Type} {l : List α} {f : α → ℕ} (all : ∀s∈l,f s=0) : run l f=0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at all
    rw [run_cons,all.1,ih all.2,zero_add]

theorem del_hit_zero (t : Tree) (r : Option Tree) (wrong : order r≠leaves t+1) :
    run (del r) (hit t)=0 := by
  apply run_eq_zero
  intro s mem
  by_contra nz
  exact wrong ((deletion_size mem).symm.trans (congrArg (·+1) (hit_order t s nz)))

theorem order_hit (t : Tree) (r : Option Tree) : order r*hit t r=leaves t*hit t r := by
  by_cases eq : hit t r=0
  · simp [eq]
  · rw [hit_order t r eq]


theorem choices_sampled (H : Tree) (f : Option Tree → ℕ) :
    run (choices H) f=f none+run (sampled H) (fun s => f (some s)) := by
  induction H generalizing f with
  | leaf => simp [choices,sampled,run]
  | node a b ha hb =>
    simp_rw [run_choices_node,ha,hb]
    simp only [join,run_add,sampled]
    have ra {α : Type} (l m : List α) (g : α → ℕ) : run (l++m) g=run l g+run m g := by simp [run]
    simp only [ra,joins,run_flat,run_map]
    omega

theorem run_codes_hit (xs : List Tree) (t : Tree) :
    run xs (fun s => hit t (some s))=(xs.map code).count (code t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [run_cons,List.map_cons,List.count_cons,beq_iff_eq]
    rw [ih]
    simp only [hit,signature,Option.map_some]
    by_cases h : code x=code t <;> simp [h,Nat.add_comm]

theorem choices_hit (t H : Tree) : run (choices H) (hit t)=multiplicity t H := by
  rw [choices_sampled,run_codes_hit,sampled_codes]
  simp [hit,signature,multiplicity]

theorem run_filter_support {α : Type} (xs : List α) (f : α → ℕ) (p : α → Bool)
    (supp : ∀x,p x=false → f x=0) : run xs f=run (xs.filter p) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp:p x <;> simp [hp,run_cons,ih,supp x]

def erasures (t u : Tree) := run (deleteTree u) (hit t)

theorem erasures_invariant (t s u : Tree) (eq : code s=code u) : erasures t s=erasures t u := by
  exact delete_invariant eq (fun a b h => by simp only [hit,h])

theorem cut_equation (t H : Tree) :
    run (layer H (leaves t+1)) (erasures t)=(leaves H-leaves t)*multiplicity t H := by
  have result := deletion_identity H (hit t)
  simp_rw [order_hit,run_mul,choices_hit] at result
  rw [choices_sampled] at result
  change 0+run (sampled H) (erasures t)+leaves t*multiplicity t H = leaves H*multiplicity t H at result
  have cut : run (sampled H) (erasures t)=run (layer H (leaves t+1)) (erasures t) := by
    apply run_filter_support
    intro x off
    have size : leaves x ≠ leaves t+1 := by simpa using off
    exact del_hit_zero t (some x) size
  rw [←cut,Nat.sub_mul]
  omega

end SamplingCounts
open SamplingCounts

theorem multi_step {i n : ℕ} {A B : Tree} (hk : i+1≤n) (ha : leaves A=n) (hb : leaves B=n)
    (same : SameMulti (i+1) A B) : SameMulti i A B := by
  intro t ht
  have a := cut_equation t A
  have b := cut_equation t B
  rw [ht,ha] at a
  rw [ht,hb] at b
  have e := layer_exchange same (erasures t) (erasures_invariant t)
  apply Nat.eq_of_mul_eq_mul_left (show 0<n-i by omega)
  exact a.symm.trans (e.trans b)

theorem multi_down {i k n : ℕ} {A B : Tree} (pos : 0 < i) (le : i≤k) (hk : k≤n)
    (ha : leaves A=n) (hb : leaves B=n) (same : SameMulti k A B) : SameMulti i A B := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : i=k+1
    · simpa only [eq] using same
    · exact ih (by omega) (by omega) (multi_step hk ha hb same)

end TreeReconstruction
