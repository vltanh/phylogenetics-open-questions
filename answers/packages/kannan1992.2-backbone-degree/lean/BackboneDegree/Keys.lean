module
public import BackboneDegree.Ports
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}

variable {o : Fin n} {H D E : Finset (Finset (Fin n))} {v : Finset (Fin n)}


theorem fold_minimum (l : List ℕ) (m : ℕ) :
    (l.foldl min m = m ∨ l.foldl min m ∈ l) ∧ l.foldl min m ≤ m ∧
    ∀ x ∈ l, l.foldl min m ≤ x := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    obtain ⟨he,hl,hm⟩ := ih (min m a)
    refine ⟨?_,le_trans hl (min_le_left _ _),?_⟩
    · rcases he with e|e
      · rw [e]
        rcases le_total m a with h|h
        · exact .inl (min_eq_left h)
        · exact .inr (by simp [min_eq_right h])
      exact .inr (List.mem_cons_of_mem _ e)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact hl.trans (min_le_right _ _)
    · exact hm _ h

theorem key_min (x : Fin n) (hx : x ∈ s) : LocalKey s ≤ x.val :=
  (fold_minimum (s.toList.map Fin.val) n).2.2 x.val
    (List.mem_map.mpr ⟨x,by simpa using hx,rfl⟩)

theorem key_witness (h : s.Nonempty) : ∃ x ∈ s, x.val = LocalKey s := by
  obtain ⟨x,hx⟩ := h
  have ne : LocalKey s ≠ n := (lt_of_le_of_lt (key_min x hx) x.isLt).ne
  obtain ⟨y,hy,he⟩ := List.mem_map.mp ((fold_minimum (s.toList.map Fin.val) n).1.resolve_left ne)
  exact ⟨y,by simpa using hy,he⟩

theorem Parts.keys (h : Parts D) : Set.InjOn LocalKey (↑D : Set (Finset (Fin n))) := by
  intro s hs u hu he
  obtain ⟨a,ha,ea⟩ := key_witness (h.ne s hs)
  obtain ⟨b,hb,eb⟩ := key_witness (h.ne u hu)
  have eq := Fin.ext (ea.trans (he.trans eb.symm))
  by_contra hn
  exact disjoint_left.mp (h.separate _ hs _ hu hn) ha (eq.symm ▸ hb)

theorem Parts.lift_order (h : Parts (D ∪ E)) (ho : leads LocalKey D E) :
    leads Fin.val (spread D) (spread E) := by
  obtain ⟨s,hs,lt⟩ := ho
  obtain ⟨x,hx,eq⟩ := key_witness (h.ne _ (mem_union_left _ hs))
  refine ⟨x,in_spread hs hx,?_⟩
  intro y hy
  obtain ⟨u,hu,yu⟩ := mem_biUnion.mp hy
  rw [eq]
  exact lt_of_lt_of_le (lt _ hu) (key_min _ yu)

theorem spread_union (D E : Finset (Finset (Fin n))) :
    spread (D ∪ E) = spread D ∪ spread E := by
  ext x
  simp only [spread,mem_biUnion,mem_union]
  grind

theorem Parts.lift_disjoint (h : Parts (D ∪ E)) (hd : Disjoint D E) :
    Disjoint (spread D) (spread E) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨s,hs,xs⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (h.across (mem_union_left _ hs) subset_union_right
    (disjoint_left.mp hd hs)) xs hy

theorem assemble (port : Shape (Finset (Fin n))) (f : Finset (Fin n) → Shape (Fin n))
    (hd : Parts D) (ht : treeOK LocalKey D (fun a => Allowed C (spread a)) port)
    (hf : ∀ s ∈ D, treeOK Fin.val s (Allowed C) (f s)) :
    treeOK Fin.val (spread D) (Allowed C) (port.replace f) := by
  induction port generalizing D with
  | tip a =>
    have he := ht.leaves
    rw [taxa_tip] at he
    subst D
    simpa [spread,Shape.replace] using hf a (mem_singleton_self _)
  | fork l b il ib =>
    obtain ⟨hl,hb,dis,he,ho,hp⟩ := tree_fork.mp ht
    subst D
    have sl := il (hd.sub subset_union_left) hl (fun a ha => hf _ (mem_union_left _ ha))
    have sb := ib (hd.sub subset_union_right) hb (fun a ha => hf _ (mem_union_right _ ha))
    exact sl.join sb (hd.lift_disjoint dis) (spread_union _ _).symm (hd.lift_order ho) hp

end BackboneDegree
