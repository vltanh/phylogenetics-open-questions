module

public import FixedTreeParsimony.Events
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

@[expose] public section

namespace FixedTreeParsimony

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {ι : Type} [Fintype ι]

abbrev Word (ι : Type) := ι → Bool
def row (data : Alignment) (x : ℕ) : Word (Fin data.length) := fun i => data.get i x

def ham (x y : Word ι) : ℕ := ∑ i, if x i ≠ y i then 1 else 0

@[simp] theorem ham_self (x : Word ι) : ham x x = 0 := by simp [ham]
theorem ham_symm (x y : Word ι) : ham x y = ham y x := by simp [ham, ne_comm]
theorem ham_tri (x y z : Word ι) : ham x z ≤ ham x y + ham y z := by
  unfold ham
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split <;> split <;> split <;> grind

def price {α : Type} (σ : α → Word ι) (e : α × α) := ham (σ e.1) (σ e.2)
def energy {α : Type} (a : Finset (α × α)) (σ : α → Word ι) := ∑ e ∈ a, price σ e

theorem by_site (a : Finset Arc) (σ : Vertex → Word ι) :
    energy a σ = ∑ i, changes a (fun v => σ v i) := by
  unfold energy price ham
  rw [sum_comm]
  simp only [sum_boole, changes,Nat.cast_id]

def Realizes (a : Finset Arc) (V : Finset Vertex) (lab : Vertex → Option ℕ)
    (R : ℕ → Word ι) (k : ℕ) : Prop :=
  ∃ σ : Vertex → Word ι, (∀ v ∈ V, ∀ x, lab v = some x → σ v = R x) ∧ energy a σ ≤ k

variable {a : Finset Arc} {V : Finset Vertex} {lab : Vertex → Option ℕ}
    {data : Alignment} {n k : ℕ}

theorem realizes_iff : FitsBlock a V lab data k ↔ Realizes a V lab (row data) k := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨fun v i => s i v, fun v hv x hx => funext fun i => hs i v hv x hx,
      by rwa [by_site]⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨fun i v => s v i, fun i v hv x hx => congrFun (hs v hv x hx) i,
      by rwa [by_site] at h⟩

def padRow (n : ℕ) (R : ℕ → Word ι) (x : ℕ) := if x < n then R x else R 0

theorem pad_iff : FitsBlock a V lab (pad n data) k ↔
    Realizes a V lab (padRow n (row data)) k := by
  have he : (pad n data).length = data.length := by simp [pad]
  let e := finCongr he
  have hrow (x : ℕ) (i : Fin (pad n data).length) :
      row (pad n data) x i = padRow n (row data) x (e i) := by
    unfold row padRow
    rw [List.get_eq_getElem]
    have hm := congrFun (List.getElem_map
      (fun (site : ℕ → Bool) x => if x < n then site x else site 0)
      (l := data) (i := i.val) (h := i.isLt)) x
    exact hm.trans (by split <;> rfl)
  rw [realizes_iff]
  constructor
  · rintro ⟨s,hs,h⟩
    refine ⟨fun v i => s v (e.symm i), ?_,?_⟩
    · intro v hv x hx
      funext i
      dsimp only
      rw [hs v hv x hx,hrow,e.apply_symm_apply]
    · rw [by_site] at h ⊢
      exact (Equiv.sum_comp e.symm (fun i => changes a (fun v => s v i))).le.trans h
  · rintro ⟨s,hs,h⟩
    refine ⟨fun v i => s v (e i), ?_,?_⟩
    · intro v hv x hx
      funext i
      dsimp only
      rw [hs v hv x hx,hrow]
    · rw [by_site] at h ⊢
      exact (Equiv.sum_comp e (fun i => changes a (fun v => s v i))).le.trans h

/-- A scored binary resolution with its state at the root. -/
structure Parcel (R : ℕ → Word ι) where
  shape : Tree
  σ : Address → Word ι
  known : ∀ u ∈ addresses shape, ∀ x, treeLabel shape u = some x → σ u = R x

namespace Parcel

variable {R : ℕ → Word ι}

def cost (p : Parcel R) := energy (treeArcs p.shape) p.σ
def top (p : Parcel R) := p.σ []
def labels (p : Parcel R) := leafLabels p.shape
def near (p : Parcel R) (s : Word ι) := p.cost + ham s p.top

def tip (R : ℕ → Word ι) (x : ℕ) : Parcel R where
  shape := .leaf x
  σ := fun _ => R x
  known := by
    intro u hu y h
    simp [addresses] at hu
    simp [hu,treeLabel] at h
    rw [h]

def fork (s : Word ι) (l r : Parcel R) : Parcel R where
  shape := .fork l.shape r.shape
  σ := fun u => match u with
    | [] => s
    | false :: v => l.σ v
    | true :: v => r.σ v
  known := by
    rintro (_|⟨b,u⟩) h x hx
    · simp at hx
    · cases b
      · exact l.known _ (addresses_branch.mp h) _ hx
      · exact r.known _ (addresses_branch.mp h) _ hx

@[simp] theorem tip_cost (x : ℕ) : (tip R x).cost = 0 := by simp [cost, energy,tip]

omit [Fintype ι] in
@[simp] theorem tip_top (x : ℕ) : (tip R x).top = R x := rfl
omit [Fintype ι] in
@[simp] theorem tip_labels (x : ℕ) : (tip R x).labels = [x] := rfl

omit [Fintype ι] in
@[simp] theorem fork_labels (s : Word ι) (l r : Parcel R) :
    (fork s l r).labels = l.labels ++ r.labels := rfl

omit [Fintype ι] in
@[simp] theorem fork_top (s : Word ι) (l r : Parcel R) :
    (fork s l r).top = s := rfl

theorem fork_cost (s : Word ι) (l r : Parcel R) :
    (fork s l r).cost = l.near s + r.near s := by
  change (∑ e ∈ treeArcs (.fork l.shape r.shape), price (fork s l r).σ e) = _
  rw [fork_sum]
  change ham s l.top + ham s r.top + l.cost + r.cost = _
  unfold near
  omega

theorem coded (p : Parcel (row data)) (h : p.cost ≤ k) :
    CodedTreeScoreAtMost p.shape data k := by
  unfold CodedTreeScoreAtMost
  rw [realizes_iff]
  refine ⟨Sum.elim p.σ (fun _ => p.top),?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact p.known _ hu
  · unfold energy
    rw [sum_image]
    · exact h
    · rintro ⟨u,v⟩ _ ⟨a,b⟩ _
      simp

end Parcel

end
end FixedTreeParsimony
