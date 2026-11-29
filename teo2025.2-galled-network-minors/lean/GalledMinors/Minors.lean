import GalledMinors.Network

namespace GalledMinors

open Vertex

variable {n : ℕ}

def firstSpine (hn : 0 < n) (i : Fin n) : Fin (slots n) :=
  serial n (i, ⟨0, hn⟩, 0)

@[simp] theorem firstSpine_val (hn : 0 < n) (i : Fin n) :
    (firstSpine hn i).val = i.val * (n * 2) := by
  simp [firstSpine, Nat.mul_comm]

theorem branch_spine_iff (hn : 0 < n) (i : Fin n) (k : Fin (slots n)) :
    .spine k ∈ branch i ↔ i.val * (n * 2) ≤ k.val ∧ k.val < i.val * (n * 2) + n * 2 := by
  change ((serial n).symm k).1 = i ↔ _
  rw [Fin.ext_iff]
  change k.val / (n * 2) = i.val ↔ _
  rw [Nat.div_eq_iff (by omega : 0 < n * 2)]
  omega

@[simp] theorem firstSpine_mem (hn : 0 < n) (i : Fin n) :
    .spine (firstSpine hn i) ∈ branch i := by
  simp [branch, firstSpine]

theorem serial_spine_mem (p : Incidence n) :
    .spine (serial n p) ∈ branch p.1 := by
  simp [branch]

theorem from_first_spine (hn : 0 < n) (i : Fin n) (k : Fin (slots n))
    (hk : .spine k ∈ branch i) :
    Relation.ReflTransGen
      (fun a b => a ∈ branch i ∧ b ∈ branch i ∧ Undirected Arc a b)
      (.spine (firstSpine hn i)) (.spine k) := by
  obtain ⟨hklo, hkhi⟩ := (branch_spine_iff hn i k).mp hk
  apply spine_chain _ _ _ (by simpa using hklo)
  intro u v hau hvk huv
  have hu : .spine u ∈ branch i := (branch_spine_iff hn i u).mpr (by
    simp only [firstSpine_val] at hau
    constructor <;> omega)
  have hv : .spine v ∈ branch i := (branch_spine_iff hn i v).mpr (by
    simp only [firstSpine_val] at hau
    constructor <;> omega)
  exact ⟨hu, hv, Or.inl huv⟩

theorem from_first_to_port (hn : 0 < n) (i : Fin n) (p : Incidence n) (hp : p.1 = i) :
    Relation.ReflTransGen
      (fun a b => a ∈ branch i ∧ b ∈ branch i ∧ Undirected Arc a b)
      (.spine (firstSpine hn i)) (.port p) := by
  have hs : .spine (serial n p) ∈ branch i := by simpa [hp] using serial_spine_mem p
  exact (from_first_spine hn i _ hs).tail ⟨hs, hp, Or.inl (by simp)⟩

theorem from_first_to_member (hn : 0 < n) (i : Fin n) (v : Vertex n)
    (hv : v ∈ branch i) :
    Relation.ReflTransGen
      (fun a b => a ∈ branch i ∧ b ∈ branch i ∧ Undirected Arc a b)
      (.spine (firstSpine hn i)) v := by
  cases v with
  | spine k => exact from_first_spine hn i k hv
  | port p => exact from_first_to_port hn i p hv
  | hybrid h =>
    have hp : (leftPort h).1 = i := hv
    exact (from_first_to_port hn i _ hp).tail ⟨hp, hv, Or.inl (by simp)⟩
  | bud p => exact False.elim hv
  | tip p => exact False.elim hv
  | tail => exact False.elim hv

theorem branch_connected (hn : 0 < n) (i : Fin n) :
    ConnectedWithin (Undirected Arc) (branch i) := by
  intro u hu v hv
  have hs (a b : Vertex n)
      (h : a ∈ branch i ∧ b ∈ branch i ∧ Undirected Arc a b) :
      b ∈ branch i ∧ a ∈ branch i ∧ Undirected Arc b a :=
    ⟨h.2.1, h.1, h.2.2.symm⟩
  exact (reverse_reach hs (from_first_to_member hn i u hu)).trans
    (from_first_to_member hn i v hv)

theorem branches_disjoint (i j : Fin n) (hij : i ≠ j) : Disjoint (branch i) (branch j) := by
  apply Set.disjoint_left.mpr
  intro v hi hj
  cases v <;> simp_all [branch]

theorem branches_touch (i j : Fin n) :
    ∃ u ∈ branch i, ∃ v ∈ branch j, Undirected Arc u v := by
  refine ⟨.hybrid (i, j), rfl, .port (rightPort (i, j)), rfl, Or.inr ?_⟩
  simp

/-- Explicit branch sets certify a K_n minor before moralization. -/
def underlyingCliqueMinor (hn : 0 < n) : CliqueMinor (Undirected (@Arc n)) n where
  branch := branch
  nonempty i := ⟨.spine (firstSpine hn i), firstSpine_mem hn i⟩
  disjoint := branches_disjoint
  connected := branch_connected hn
  touching i j _ := branches_touch i j

theorem moral_of_undirected {u v : Vertex n} (h : Undirected Arc u v) : Moral Arc u v := by
  refine ⟨?_, Or.inl h⟩
  intro he
  subst v
  rcases h with h | h <;> exact (Nat.lt_irrefl _) (rank_increases h)

def CliqueMinor.mono {V : Type*} {R S : V → V → Prop} {k : ℕ}
    (C : CliqueMinor R k) (hRS : ∀ u v, R u v → S u v) : CliqueMinor S k where
  branch := C.branch
  nonempty := C.nonempty
  disjoint := C.disjoint
  connected i u hu v hv := Relation.ReflTransGen.mono
    (fun a b h => ⟨h.1, h.2.1, hRS a b h.2.2⟩) u v (C.connected i u hu v hv)
  touching i j hij := by
    obtain ⟨u, hu, v, hv, h⟩ := C.touching i j hij
    exact ⟨u, hu, v, hv, hRS _ _ h⟩

/-- The same branch sets remain a complete minor in the moral graph. -/
def moralCliqueMinor (hn : 0 < n) : CliqueMinor (Moral (@Arc n)) n :=
  (underlyingCliqueMinor hn).mono (fun _ _ h => moral_of_undirected h)

/-- Main existence theorem, with every network-class restriction explicit. -/
theorem arbitrary_clique_minors (n : ℕ) (hn : 0 < n) :
    BinaryNetwork (@Arc n) (root n hn) ∧ TreeChild (@Arc n) ∧ Temporal (@Arc n) ∧
    ContemporaneousTemporal (@Arc n) ∧ Galled (@Arc n) ∧
    (∀ r, Hybrid (@Arc n) r → ∀ v, Arc r v → Leaf Arc v) ∧
    Nonempty (CliqueMinor (Undirected (@Arc n)) n) ∧
    Nonempty (CliqueMinor (Moral (@Arc n)) n) :=
  ⟨binary_network hn, tree_child, temporal, contemporaneous_temporal, galled hn,
    hybrid_children_are_leaves, ⟨underlyingCliqueMinor hn⟩, ⟨moralCliqueMinor hn⟩⟩

end GalledMinors
