module

public import TripartitionFibres.Hasse

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

inductive Spot (d k : ℕ) where
  | b (i : Fin (d + k + 4))
  | a
  | h (i : Fin k)
  | z (i : Fin k)
  deriving DecidableEq, Fintype

namespace Spine
open Network Spot
variable {d k : ℕ}

abbrev Index (d k : ℕ) := Fin (d + k + 4)
abbrev Relation (d k : ℕ) := Spot d k → Spot d k → Prop

def start (d k : ℕ) : Spot d k := b ⟨0,by omega⟩
def p (d k : ℕ) : Spot d k := b ⟨d+1,by omega⟩
def g (d k : ℕ) : Spot d k := b ⟨d+2,by omega⟩
def fork (d : ℕ) (j : Fin k) : Spot d k := b ⟨d+3+j.val,by omega⟩
def c (d k : ℕ) : Spot d k := b ⟨d+k+3,by omega⟩
def send (k : ℕ) (j : Fin (d+1)) : Spot d k := b ⟨j.val,by omega⟩

def get (d : ℕ) : Option (Fin k) → Spot d k
  | none => g d k
  | some j => h j

def tip (d : ℕ) (i : Fin (k+2)) : Spot d k :=
  if h₀ : i.val = 0 then a
  else if h₁ : i.val = 1 then c d k
  else z ⟨i.val - 2,by omega⟩

def base : Relation d k
  | b i, b j => j.val = i.val + 1
  | b i, a => i.val = d+1
  | b i, h j => i.val = d+3+j.val
  | h i, z j => i = j
  | _, _ => False

def sees : Relation d k
  | b i, b j => i.val ≤ j.val
  | b i, a => i.val ≤ d+1
  | b i, h j => i.val ≤ d+3+j.val
  | b i, z j => i.val ≤ d+3+j.val
  | h i, h j => i = j
  | h i, z j => i = j
  | a, a => True
  | z i, z j => i = j
  | _, _ => False

abbrev graph (Q : Relation d k) : Network (k+2) where
  Vertex := Spot d k
  verticesFinite := inferInstance
  arc u v := decide (Q u v)
  root := start d k
  leaf := tip d

def Form (Q : Relation d k) : Prop :=
  (∀ x y, base x y → Q x y) ∧
  (∀ x y, Q x y → sees x y ∧ x ≠ y)

variable {Q : Relation d k} {x y z' : Spot d k}

@[simp] theorem edge : (graph Q).arc x y = true ↔ Q x y := by simp

theorem sees_self (v : Spot d k) : sees v v := by cases v <;> simp [sees]

theorem sees_trans (hx : sees x y) (hy : sees y z') : sees x z' := by
  cases x <;> cases y <;> cases z' <;> simp [sees] at * <;> omega

theorem sees_anti (hx : sees x y) (hy : sees y x) : x = y := by
  cases x <;> cases y <;> simp [sees] at * <;> omega

theorem base_cover (h : base x y) : sees x y ∧ x ≠ y ∧
    ∀ z, sees x z → sees z y → z = x ∨ z = y := by
  cases x <;> cases y <;> simp [base,sees] at *
  all_goals constructor <;> try omega
  all_goals try constructor
  all_goals try omega
  all_goals
    intro v
    cases v <;> simp
    omega


theorem form_base : Form (base : Relation d k) :=
  ⟨fun _ _ e => e,fun _ _ e => ⟨(base_cover e).1,(base_cover e).2.1⟩⟩

theorem path_sees (h : Form Q) {r : List (Spot d k)} (hp : (graph Q).path x y r) :
    sees x y := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hp.1
  induction t generalizing x with
  | nil => exact (Option.some.inj hp.2.1 : x = y) ▸ sees_self _
  | cons u t ih =>
    have he := List.isChain_cons_cons.mp hp.chain
    exact sees_trans (h.2 _ _ (edge.mp he.1)).1
      (ih (x := u) ⟨rfl,hp.2.1,(chain_iff _).mp he.2⟩)

theorem spine_path (h : Form Q) (i j : Index d k) (le : i.val ≤ j.val) :
    (graph Q).reaches (b i) (b j) := by
  induction j using WellFounded.induction (measure (fun x : Index d k => x.val)).wf with
  | h j ih =>
    by_cases e : i = j
    · rw [e]
      exact reaches_self _
    have hlt : i.val < j.val := lt_of_le_of_ne le (fun he => e (Fin.ext he))
    let v : Index d k := ⟨j.val - 1,by omega⟩
    have lt : v.val < j.val := by change j.val - 1 < j.val;omega
    have hi : i.val ≤ v.val := by change i.val ≤ j.val - 1;omega
    have hb : base (b v) (b j) := by simp [base,v];omega
    exact reaches_trans (ih v lt hi) (edge_reaches (edge.mpr (h.1 _ _ hb)))

theorem reach (h : Form Q) (x y : Spot d k) :
    (graph Q).reaches x y ↔ sees x y := by
  refine ⟨fun ⟨_,hp⟩ => path_sees h hp,fun e => ?_⟩
  have step : ∀ {u v}, base u v → (graph Q).reaches u v :=
    fun hh => edge_reaches (edge.mpr (h.1 _ _ hh))
  cases x <;> cases y <;> simp [sees] at e
  · exact spine_path h _ _ e
  · exact reaches_trans (spine_path h _ ⟨d+1,by omega⟩ e) (step rfl)
  · rename_i i j
    exact reaches_trans (spine_path h _ ⟨d+3+j.val,by omega⟩ e) (step rfl)
  · rename_i i j
    exact reaches_trans (spine_path h _ ⟨d+3+j.val,by omega⟩ e)
      (reaches_trans (N := graph Q) (v := Spot.h (d := d) j) (step rfl) (step rfl))
  · exact reaches_self _
  · subst_vars; exact reaches_self _
  · subst_vars; exact step rfl
  · subst_vars; exact reaches_self _

theorem valid (h : Form Q) : (graph Q).Valid := by
  constructor
  · intro v
    apply (reach h _ _).mpr
    change sees (start d k) v
    cases v <;> simp [start,sees]
  · intro v r hp
    rcases first_edge hp with hh | ⟨u,hu,hr⟩
    · exact hh.2
    have hh := h.2 _ _ (edge.mp hu)
    exact (hh.2 (sees_anti hh.1 ((reach h _ _).mp hr))).elim

theorem fixed_cover (h : Form Q) (hb : base x y) : (graph Q).cover x y := by
  obtain ⟨hs,hn,hh⟩ := base_cover hb
  exact ⟨(reach h _ _).mpr hs,hn,fun v hv hy => hh _ ((reach h _ _).mp hv) ((reach h _ _).mp hy)⟩

theorem pull_form (h : (graph Q).treeChildBinary)
    (r : ∀ x y : Spot d k, (graph Q).reaches x y ↔ sees x y) : Form Q := by
  refine ⟨fun x y hb => ?_,fun x y he => ⟨(r _ _).mp (edge_reaches (edge.mpr he)),
    fun eq => no_loop h.valid (eq ▸ edge.mpr he)⟩⟩
  obtain ⟨hs,hn,hh⟩ := base_cover hb
  have hc : (graph Q).cover x y :=
    ⟨(r _ _).mpr hs,hn,fun v hv hy => hh _ ((r _ _).mp hv) ((r _ _).mp hy)⟩
  exact edge.mp (hc.arc h.valid)

theorem cover_iff (h : Form Q) : (graph Q).cover x y ↔ base x y := by
  refine ⟨fun hc => ?_,fixed_cover h⟩
  have hr := (reach form_base _ _).mpr ((reach h _ _).mp hc.1)
  obtain ⟨r,hr⟩ := hr
  rcases first_edge hr with h₁ | ⟨w,hw,hw'⟩
  · exact (hc.2.1 h₁.1).elim
  have ha := h.1 _ _ (edge.mp hw)
  rcases hc.2.2 w (edge_reaches (edge.mpr ha))
    ((reach h _ _).mpr ((reach form_base _ _).mp hw')) with e | e
  · exact (no_loop (valid form_base) (e ▸ hw)).elim
  · exact e ▸ edge.mp hw

end Spine

end TripartitionFibresChallenge
