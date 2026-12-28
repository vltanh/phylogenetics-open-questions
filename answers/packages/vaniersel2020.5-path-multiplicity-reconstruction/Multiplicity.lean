module
public import BridgePaths
public import Mathlib
@[expose] public section
namespace MultisetReconstruction
open NetworkDistances
variable {V W : Type*}

/-- Simple paths are counted separately even if their lengths coincide. -/
abbrev Paths (G : SimpleGraph V) (a b : V) := {l : List V // Route G a l b}

def lefts : List (V ⊕ W) → List V := List.filterMap (fun | .inl x => some x | .inr _ => none)
def rights : List (V ⊕ W) → List W := List.filterMap (fun | .inl _ => none | .inr y => some y)

theorem unjoin (a : List V) (b : List W) (v : W) :
    lefts (a.map Sum.inl ++ Sum.inr v :: b.map Sum.inr) = a ∧
    rights (a.map Sum.inl ++ Sum.inr v :: b.map Sum.inr) = v::b := by
  induction a with
  | nil =>
    suffices h : lefts (b.map (Sum.inr : W → V ⊕ W)) = [] ∧
        rights (b.map (Sum.inr : W → V ⊕ W)) = b by
      exact ⟨h.1,congrArg (v :: ·) h.2⟩
    induction b with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih => exact ⟨ih.1,congrArg (x :: ·) ih.2⟩
  | cons x xs ih => exact ⟨congrArg (x :: ·) ih.1,ih.2⟩

noncomputable def bridgeEquiv (G : SimpleGraph V) (H : SimpleGraph W) (s u : V) (v t : W) :
    Paths G s u × Paths H v t ≃ Paths (bridge G H u v) (.inl s) (.inr t) := by
  let join (p : Paths G s u × Paths H v t) : Paths (bridge G H u v) (.inl s) (.inr t) :=
    ⟨_,cross_join p.1.property p.2.property⟩
  apply Equiv.ofBijective join
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ eq
    have h := congrArg Subtype.val eq
    change a.map Sum.inl ++ Sum.inr v :: b.map Sum.inr =
      c.map Sum.inl ++ Sum.inr v :: d.map Sum.inr at h
    have hl := congrArg lefts h
    have hr := congrArg rights h
    rw [(unjoin a b v).1,(unjoin c d v).1] at hl
    rw [(unjoin a b v).2,(unjoin c d v).2] at hr
    cases hl
    cases List.cons.inj hr |>.2
    rfl
  · rintro ⟨l,p⟩
    obtain ⟨a,b,rfl,ha,hb⟩ := cross_split p
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩

theorem counts_multiply (G : SimpleGraph V) (H : SimpleGraph W) (s u : V) (v t : W) :
    Nat.card (Paths (bridge G H u v) (.inl s) (.inr t)) =
      Nat.card (Paths G s u) * Nat.card (Paths H v t) := by
  rw [← Nat.card_congr (bridgeEquiv G H s u v t),Nat.card_prod]

/-- Finite enumeration of literal paths for the three minimal marked blobs. -/
def enumerate [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → Finset V → V → V → Finset (List V)
  | 0,_,s,t => if s=t then {[]} else ∅
  | n+1,A,s,t => (if s=t then {[]} else ∅) ∪
      (((A.erase s).filter (G.Adj s)).biUnion fun z =>
        (enumerate G n (A.erase s) z t).image (z :: ·))

theorem enumerate_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (A : Finset V) (s t : V) (l : List V) :
    l ∈ enumerate G n A s t ↔ Route G s l t ∧ l.length ≤ n ∧ ∀ z∈l, z∈A := by
  induction n generalizing A s l with
  | zero =>
    by_cases eq : s=t
    · subst s
      cases l <;> simp [enumerate,Route.nil]
    · cases l with
      | nil => simp [enumerate,eq]; intro p;cases p;contradiction
      | cons => simp [enumerate,eq]
  | succ n ih =>
    constructor
    · intro h
      rw [enumerate] at h
      rcases Finset.mem_union.mp h with h0|hn
      · by_cases eq : s=t
        · subst s
          simp only [ite_true,Finset.mem_singleton] at h0
          subst l
          exact ⟨.nil _,by simp,by simp⟩
        · simp [eq] at h0
      · obtain ⟨z,hm,mem⟩ := Finset.mem_biUnion.mp hn
        obtain ⟨l,ml,rfl⟩ := Finset.mem_image.mp mem
        obtain ⟨allowed,edge⟩ := Finset.mem_filter.mp hm
        obtain ⟨hne,za⟩ := Finset.mem_erase.mp allowed
        obtain ⟨p,len,ok⟩ := (ih _ _ _).mp ml
        refine ⟨.step edge p ?_,by simpa using len,?_⟩
        · simp only [List.mem_cons,not_or]
          exact ⟨hne.symm,fun h => (Finset.mem_erase.mp (ok _ h)).1 rfl⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|h
          · exact za
          · exact (Finset.mem_erase.mp (ok _ h)).2
    · rintro ⟨p,len,ok⟩
      cases p with
      | nil => apply Finset.mem_union_left; simp
      | @step s z t l edge tail fresh =>
        apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        have hh : s≠z ∧ s∉l := by simpa using fresh
        refine ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hh.1.symm,ok _ (by simp)⟩,edge⟩,
          Finset.mem_image.mpr ⟨l,(ih _ _ _).mpr ⟨tail,by simpa using len,?_⟩,rfl⟩⟩
        intro w hw
        exact Finset.mem_erase.mpr ⟨fun eq => hh.2 (eq ▸ hw),ok _ (List.mem_cons_of_mem _ hw)⟩

theorem count_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (s t : V) :
    Nat.card (Paths G s t) = (enumerate G (Fintype.card V) Finset.univ s t).card := by
  let A := enumerate G (Fintype.card V) Finset.univ s t
  have same (l : List V) : l∈A ↔ Route G s l t := by
    rw [show A=_ from rfl,enumerate_iff]
    refine ⟨fun h=>h.1,fun h=>⟨h,?_,by simp⟩⟩
    have bound := h.nodup.length_le_card
    simp only [List.length_cons] at bound
    omega
  let e : Paths G s t ≃ ↥A := Equiv.subtypeEquivRight (fun l => (same l).symm)
  exact (Nat.card_congr e).trans (Nat.card_eq_finsetCard _)

end MultisetReconstruction
