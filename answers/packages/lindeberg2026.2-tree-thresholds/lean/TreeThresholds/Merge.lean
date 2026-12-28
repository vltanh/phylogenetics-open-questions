module

public import TreeThresholds.BinaryDefs
public import TreeThresholds.Canonical

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation

namespace Merge

open scoped Classical
noncomputable section

variable {X V : Type*} [Fintype V] {G : Diagram X V} {u v w : V}

def degree (G : Diagram X V) (v : V) := Fintype.card {p // G.edge p v}

lemma degree_le (G : Diagram X V) (v : V) : degree G v ≤ Fintype.card V :=
  Fintype.card_subtype_le _

def index (h : G.edge u v) : ℕ :=
  (Fintype.equivFin {p // G.edge p v} ⟨u,h⟩).val

lemma index_lt (h : G.edge u v) : index h < degree G v :=
  (Fintype.equivFin {p // G.edge p v} ⟨u,h⟩).isLt

lemma index_inj {h : G.edge u v} {g : G.edge w v} (he : index h = index g) : u = w :=
  congrArg Subtype.val ((Fintype.equivFin {p // G.edge p v}).injective (Fin.ext he))

lemma index_surj (v : V) (n : ℕ) (hn : n < degree G v) :
    ∃ u, ∃ h : G.edge u v, index h = n := by
  obtain ⟨⟨u,h⟩,e⟩ := (Fintype.equivFin {p // G.edge p v}).surjective ⟨n,hn⟩
  exact ⟨u,h,congrArg Fin.val e⟩

structure Point (G : Diagram X V) where
  node : V
  slot : ℕ
  cap : slot ≤ degree G node - 1

lemma same {a b : Point G} (h : a.node = b.node) (k : a.slot = b.slot) : a = b := by
  cases a
  cases b
  simp only [Point.mk.injEq]
  exact ⟨h,k⟩

lemma slot_limit (a : Point G) : a.slot < Fintype.card V + 1 := by
  have := a.cap
  have := degree_le G a.node
  omega

instance : Finite (Point G) :=
  Finite.of_injective (fun a : Point G =>
    (a.node,(⟨a.slot,slot_limit a⟩ : Fin (Fintype.card V + 1)))) (by
      intro a b e
      exact same (congrArg Prod.fst e) (congrArg (fun v => v.2.val) e))

def base (v : V) : Point G := ⟨v,0,Nat.zero_le _⟩

def endpoint (h : G.edge u v) : Point G :=
  ⟨v,min (index h + 1) (degree G v - 1),min_le_right _ _⟩

def arc (a b : Point G) : Prop :=
  (a.node = b.node ∧ a.slot = b.slot + 1) ∨
    (a.slot = 0 ∧ ∃ h : G.edge a.node b.node,
      b.slot = min (index h + 1) (degree G b.node - 1))

lemma external (h : G.edge u v) : arc (base u) (endpoint h) := .inr ⟨rfl,h,rfl⟩

lemma base_out {a : Point G} (e : arc (base u) a) :
    ∃ h : G.edge u a.node, a = endpoint h := by
  rcases e with ⟨_,h⟩ | ⟨_,h,k⟩
  · change 0 = a.slot + 1 at h
    omega
  exact ⟨h,same rfl k⟩

lemma no_base_iff (G : Diagram X V) (u : V) :
    (¬ ∃ a : Point G, arc (base u) a) ↔ ¬ ∃ v, G.edge u v := by
  constructor
  · rintro k ⟨v,h⟩
    exact k ⟨endpoint h,external h⟩
  rintro k ⟨a,h⟩
  obtain ⟨e,_⟩ := base_out h
  exact k ⟨_,e⟩

def order (a : Point G) := G.rank a.node * (Fintype.card V + 1) + a.slot

lemma decreases {a b : Point G} (e : arc a b) : order b < order a := by
  unfold order
  rcases e with ⟨h,k⟩|⟨_,f,_⟩
  · rw [h,k]
    omega
  have hs := slot_limit b
  have hm := Nat.mul_le_mul_right (Fintype.card V+1) (G.lower f)
  rw [Nat.succ_mul] at hm
  omega

lemma one_child (a : Point G) (h : 0 < a.slot) : Alone (arc a) := by
  have := a.cap
  refine ⟨⟨a.node,a.slot-1,by omega⟩,.inl ⟨rfl,by dsimp; omega⟩,?_⟩
  rintro b (⟨e,k⟩|⟨k,_⟩)
  · exact same e.symm (by dsimp;omega)
  omega

def graph (G : Diagram X V) : Diagram X (Point G) where
  edge := arc
  rank := order
  lower := decreases
  leaf x := base (G.leaf x)
  labels := fun _ _ e => G.labels (congrArg Point.node e)
  sinks a := by
    constructor
    · intro h
      have e : a.slot = 0 := by
        by_contra! hn
        obtain ⟨b,k,_⟩ := one_child a (Nat.pos_of_ne_zero hn)
        exact h ⟨_,k⟩
      have eq : a = base a.node := same rfl e
      rw [eq,no_base_iff] at h
      obtain ⟨x,hx⟩ := (G.sinks a.node).mp h
      exact ⟨x,same hx e.symm⟩
    rintro ⟨x,rfl⟩
    exact (no_base_iff _ _).mpr ((G.sinks _).mpr ⟨x,rfl⟩)

end
end Merge

end TreeThresholdsDraft.Proof
