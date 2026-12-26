module
public import BackboneDegree.Restrict
@[expose] public noncomputable section
namespace BackboneDegree
open Finset
open scoped Classical
variable {n k r : ℕ} {C : Fin k → Fin n → Fin r} {c : Fin n → Fin r} {s u : Finset (Fin n)}

open Shape
variable {t l b : Shape (Fin n)} {O : Finset (Fin r)} {f : List Bool → Fin r}

variable {o : Fin n} {H D E : Finset (Finset (Fin n))} {v : Finset (Fin n)}


theorem join_components (hs : Allowed C s)
    (hc : ∀ a, component C s a → indexed C a ∧ viable C a)
    (h : aligns C s u) (sub : u ⊆ s) (ne : u.Nonempty) : viable C u := by
  induction sz : u.card using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    subst d
    obtain ⟨a,ha,comp⟩ := pick_component h sub ne
    have va := (hc a comp).2
    by_cases eq : a = u
    · exact eq ▸ va
    have diff := h.diff comp.2.2.1
    have hd : Disjoint a (u \ a) :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
    have he := union_sdiff_of_subset ha
    exact va.join (ih _ (card_lt_card (smaller_left va.ne hd he)) diff
      (Subset.trans sdiff_subset sub)
      (sdiff_nonempty.mpr fun h' => eq (Subset.antisymm ha h')) rfl) hd he (h.allowed hs)

theorem remainder_criterion {n k r : ℕ} (C : Fin k → Fin n → Fin r) (s : Finset (Fin n))
    (hn : s.Nonempty) : viable C s ↔ restOK C s := by
  unfold restOK
  split
  · exact ⟨fun h => ⟨h.allowed,h⟩,And.right⟩
  exact ⟨fun h => ⟨h.allowed,fun _ => component_good h⟩,
    fun h => join_components h.1 h.2 (aligns.refl _ _) (Subset.refl _) hn⟩

theorem proper_recurrence {n k r : ℕ} (C : Fin k → Fin n → Fin r) (s : Finset (Fin n))
    (hs : Allowed C s) (hn : 1 < s.card) :
    viable C s ↔ ∃ u ⊂ s, indexed C u ∧ viable C u ∧ restOK C (s \ u) := by
  have rest (a b) (hd : Disjoint a b) (he : a ∪ b = s)
      (i : indexed C a) (va : viable C a) (vb : viable C b) :
      ∃ u ⊂ s, indexed C u ∧ viable C u ∧ restOK C (s \ u) := by
    refine ⟨a,smaller_left vb.ne hd.symm ((union_comm _ _).trans he),i,va,?_⟩
    have eq : s \ a = b := by
      rw [← he]
      ext x
      have : x ∈ a → x ∉ b := fun z => disjoint_left.mp hd z
      simp only [mem_sdiff,mem_union]
      tauto
    rw [eq]
    exact (remainder_criterion C b vb.ne).mp vb
  constructor
  · intro hv
    obtain ⟨l,b,hd,he,vl,vb⟩ := hv.split hn
    by_cases hl : indexed C l
    · exact rest l b hd he hl vl vb
    obtain ⟨_,h2⟩ := center hd he hs vb.allowed hl
    obtain ⟨a,ha,hc⟩ := pick_component (aligns.refl C l) (Subset.refl _) vl.ne
    obtain ⟨hi,va⟩ := component_good vl hc
    have ne : (l \ a).Nonempty := sdiff_nonempty.mpr fun h => hl ((Subset.antisymm ha h) ▸ hi)
    have hrem := vl.restrict sdiff_subset ne ((aligns.refl C l).diff hc.2.2.1)
    have hb := hrem.join vb (Disjoint.mono_left sdiff_subset hd) rfl
      ((((aligns.refl C l).diff hc.2.2.1).union h2).allowed vl.allowed)
    have hd' : Disjoint a ((l \ a) ∪ b) := by
      refine disjoint_left.mpr fun x hx hy => ?_
      rcases mem_union.mp hy with h|h
      · exact (mem_sdiff.mp h).2 hx
      exact disjoint_left.mp hd (ha hx) h
    exact rest _ _ hd' (by rw [← union_assoc,union_sdiff_of_subset ha,he]) hi va hb
  rintro ⟨a,ha,_,va,hb⟩
  obtain ⟨sub,neg⟩ := ssubset_def.mp ha
  have vb := (remainder_criterion C _ (sdiff_nonempty.mpr neg)).mpr hb
  exact va.join vb (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)
    (union_sdiff_of_subset sub) hs

theorem table_root {n k r : ℕ} (C : Fin k → Fin n → Fin r) (o : Fin n) :
    viable C (univ.erase o) ↔
      ∃ t, Topology Fin.val (univ.erase o) t ∧ ∀ j, Convex (C j) o t :=
  ⟨fun ⟨t,h,h'⟩ => ⟨t,h,(all_edges h).mpr h'⟩,fun ⟨t,h,h'⟩ => ⟨t,h,(all_edges h).mp h'⟩⟩

end BackboneDegree
