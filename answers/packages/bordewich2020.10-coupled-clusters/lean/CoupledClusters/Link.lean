module

public import CoupledClusters.Binary
public import CoupledClusters.Shrink

set_option autoImplicit false

@[expose] public section

namespace CoupledClustersChallenge
open CoupledClusters
noncomputable section
open Finset
open scoped Classical

variable {P : Profile} {K : Template} {t : Row}
variable {i j k c d x : ℕ} {a b z : V} {U S B D E J : Finset V} {F : Family}

structure Plan (P : Profile) (K : Template) where
  layout : Layout P K
  parts : ℕ → Family
  sound : ∀ c ≤ K.rank, Forked (symbols P K c) (parts c)

def plug (c : ℕ) : V := .inr (2*c+1)
def localV (c : ℕ) (D : Finset V) : V :=
  if h : ∃ x : ℕ, D = {Sum.inl x} then .inl h.choose
  else .inr (2 * Encodable.encode (c,D))

def port (K : Template) (j : ℕ) (s : Bool) := localV (K.donor j s) {slot j s}

def pointSet (T : Plan P K) :=
  (range (K.rank+1)).biUnion fun c => insert (plug c) ((T.parts c).image (localV c))

def Entry (T : Plan P K) (c : ℕ) (D : Finset V) := c ≤ K.rank ∧ D ∈ T.parts c

def Link (T : Plan P K) (keep : ℕ → Bool → Prop) (a b : V) : Prop :=
  (∃ c ≤ K.rank, a = plug c ∧ b = localV c (symbols P K c)) ∨
  (∃ c D E, Entry T c D ∧ E ∈ T.parts c ∧ Next (T.parts c) D E ∧
    a = localV c D ∧ b = localV c E) ∨
  (∃ j, 0 < j ∧ j ≤ K.rank ∧ ∃ s, keep j s ∧ a = port K j s ∧ b = plug j)

def wiring (T : Plan P K) (keep : ℕ → Bool → Prop) :=
  (pointSet T ×ˢ pointSet T).filter (fun e => Link T keep e.1 e.2)

def wired (T : Plan P K) : Graph := ⟨pointSet T,wiring T (fun _ _ => True),plug 0⟩

variable {T : Plan P K} {keep : ℕ → Bool → Prop} {s : Bool}

@[simp] lemma plug_eq : plug c = plug d ↔ c = d := by simp [plug]

@[simp] lemma label_local : localV c {Sum.inl x} = Sum.inl x := by
  unfold localV
  split
  next h => exact Eq.symm (singleton_inj.mp h.choose_spec)
  next h => exact (h ⟨x,rfl⟩).elim

@[simp] lemma local_label : localV c D = Sum.inl x ↔ D = {Sum.inl x} := by
  refine ⟨?_,fun e => by rw [e,label_local]⟩
  unfold localV
  split
  next h =>
    intro e
    exact h.choose_spec.trans (congrArg singleton e)
  next => exact fun e => nomatch e

@[simp] lemma local_plug : localV c D ≠ plug d := by
  unfold localV plug
  split
  next => exact fun e => nomatch e
  next => intro e; have := Sum.inr.inj e; omega

@[simp] lemma plug_local : plug d ≠ localV c D := Ne.symm local_plug

lemma Entry.inclusion (h : Entry T c D) : D ⊆ symbols P K c :=
  ((T.sound c h.1).parts D h.2).2

lemma Entry.nonempty (h : Entry T c D) : D.Nonempty :=
  ((T.sound c h.1).parts D h.2).1

lemma Entry.tip (h : Entry T c D) (e : D = {Sum.inl x}) :
    x ∈ P.taxa ∧ K.home x = c :=
  sym_tip.mp (h.inclusion (e.symm ▸ mem_singleton_self _))

lemma Entry.eq (h : Entry T c D) (g : Entry T d E) (m : localV c D = localV d E) :
    c = d ∧ D = E := by
  unfold localV at m
  split at m
  next u =>
    split at m
    next v =>
      have eq : D = E := u.choose_spec.trans ((congrArg singleton m).trans v.choose_spec.symm)
      have a := (h.tip u.choose_spec).2
      have b := (g.tip (eq.symm.trans u.choose_spec)).2
      exact ⟨a.symm.trans b,eq⟩
    next => exact nomatch m
  next =>
    split at m
    next => exact nomatch m
    next =>
      have h := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Sum.inr.inj m)
      exact Prod.mk.inj (Encodable.encode_injective h)

lemma Entry.mem (h : Entry T c D) : localV c D ∈ pointSet T :=
  mem_biUnion.mpr ⟨c,mem_range.mpr (Nat.lt_succ_of_le h.1),mem_insert_of_mem (mem_image_of_mem _ h.2)⟩

lemma root_valid (T : Plan P K) (h : c ≤ K.rank) : Entry T c (symbols P K c) :=
  ⟨h,(T.sound c h).root⟩

lemma port_valid (T : Plan P K) (p : 0 < j) (q : j ≤ K.rank) (s : Bool) :
    Entry T (K.donor j s) {slot j s} := by
  have m := (T.layout.donor j p q s).le.trans q
  exact ⟨m,(T.sound _ m).tips _ (sym_slot.mpr ⟨p,q,rfl⟩)⟩

lemma plug_mem (T : Plan P K) (h : c ≤ K.rank) : plug c ∈ pointSet T :=
  mem_biUnion.mpr ⟨c,mem_range.mpr (Nat.lt_succ_of_le h),mem_insert_self _ _⟩

lemma point_cases (h : a ∈ pointSet T) :
    (∃ c ≤ K.rank, a = plug c) ∨ ∃ c D, Entry T c D ∧ a = localV c D := by
  obtain ⟨c,m,k⟩ := mem_biUnion.mp h
  have hc := Nat.le_of_lt_succ (mem_range.mp m)
  rcases mem_insert.mp k with e|g
  · exact Or.inl ⟨c,hc,e⟩
  obtain ⟨D,hD,rfl⟩ := mem_image.mp g
  exact Or.inr ⟨c,D,⟨hc,hD⟩,rfl⟩

lemma mem_wiring : (a,b) ∈ wiring T keep ↔ Link T keep a b := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ?_,h⟩⟩
  rcases h with ⟨c,le,rfl,rfl⟩|⟨c,D,E,m,v,_,rfl,rfl⟩|⟨j,p,q,s,_,rfl,rfl⟩
  · exact ⟨plug_mem T le,(root_valid T le).mem⟩
  · exact ⟨m.mem,(show Entry T c E from ⟨m.1,v⟩).mem⟩
  exact ⟨(port_valid T p q s).mem,plug_mem T q⟩

end
end CoupledClustersChallenge
