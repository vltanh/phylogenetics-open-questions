module
public import QuartetApprox.MinCutMaxFlow
public import QuartetApprox.MinCutCapacities
@[expose] public section
namespace QuartetApprox.MinCut.Flow
variable {α : Type*} [Fintype α] [DecidableEq α]

def terminalCut (vertices : List α) (c : Capacity α) (s t : α) : Finset α :=
  ((unitMaxFlow vertices c s t ((∑ y,c s y)+1) (fun _ _ => 0)).map Prod.snd).getD ∅

theorem terminalCut_spec (vertices : List α) (all : ∀ x, x∈vertices)
    (c : Capacity α) (s t : α) (different : s≠t) :
    s∈terminalCut vertices c s t ∧ t∉terminalCut vertices c s t ∧
      ∀ B : Finset α, s∈B → t∉B → cutCapacity c (terminalCut vertices c s t)≤cutCapacity c B := by
  obtain ⟨g,A,hr,hs,ht,hmin⟩ := zero_flow_minimum vertices all c s t different
  simpa [terminalCut,hr] using And.intro hs (And.intro ht hmin)

/-- Select the least-capacity actual candidate by a linear scan. -/
def leastCut (c : Capacity α) : List (Finset α) → Option (Finset α)
  | [] => none
  | A::rest => match leastCut c rest with
    | none => some A
    | some B => if cutCapacity c A≤cutCapacity c B then some A else some B

theorem leastCut_none (c : Capacity α) (cuts : List (Finset α)) :
    leastCut c cuts=none ↔ cuts=[] := by
  cases cuts with
  | nil => simp [leastCut]
  | cons A rest =>
    cases h : leastCut c rest <;> simp [leastCut,h]
    split <;> simp

theorem leastCut_spec (c : Capacity α) (cuts : List (Finset α)) (A : Finset α)
    (result : leastCut c cuts=some A) : A∈cuts ∧ ∀ B∈cuts, cutCapacity c A≤cutCapacity c B := by
  induction cuts generalizing A with
  | nil => simp [leastCut] at result
  | cons C rest ih =>
    cases htail : leastCut c rest with
    | none =>
      have he : rest=[] := (leastCut_none c rest).mp htail
      subst rest
      have heA : A=C := by simpa [leastCut] using result.symm
      subst A
      simp
    | some D =>
      have hd := ih D htail
      by_cases hcmp : cutCapacity c C≤cutCapacity c D
      · have heA : A=C := by simpa [leastCut,htail,hcmp] using result.symm
        subst A
        refine ⟨by simp,?_⟩
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact le_refl _
        · exact hcmp.trans (hd.2 B hB)
      · have heA : A=D := by simpa [leastCut,htail,hcmp] using result.symm
        subst A
        refine ⟨List.mem_cons_of_mem C hd.1,?_⟩
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact le_of_not_ge hcmp
        · exact hd.2 B hB

def globalCut (vertices : List α) (c : Capacity α) (s : α) : Option (Finset α) :=
  leastCut c ((vertices.filter (fun t => t != s)).map (terminalCut vertices c s))

/-- The concrete fixed-source/all-terminals algorithm returns a nontrivial
minimum global cut in an undirected integral-capacity network. -/
theorem globalCut_spec (vertices : List α) (all : ∀ x, x∈vertices)
    (c : Capacity α) (symmetric : ∀ x y, c x y=c y x) (s : α)
    (other : ∃ t, t≠s) :
    ∃ A, globalCut vertices c s=some A ∧ A.Nonempty ∧ Aᶜ.Nonempty ∧
      ∀ B : Finset α, B.Nonempty → Bᶜ.Nonempty → cutCapacity c A≤cutCapacity c B := by
  let candidates := (vertices.filter (fun t => t != s)).map (terminalCut vertices c s)
  have existsCandidate : candidates≠[] := by
    obtain ⟨t,ht⟩ := other
    have hm : terminalCut vertices c s t∈candidates := by
      exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨all t,by simpa using ht⟩,rfl⟩
    intro he
    simp [he] at hm
  have hnone : leastCut c candidates≠none := by
    intro he
    exact existsCandidate ((leastCut_none c candidates).mp he)
  cases hr : leastCut c candidates with
  | none => exact False.elim (hnone hr)
  | some A =>
    have best := leastCut_spec c candidates A hr
    obtain ⟨t,ht,hA⟩ := List.mem_map.mp best.1
    have hts : t≠s := by simpa using (List.mem_filter.mp ht).2
    have cut := terminalCut_spec vertices all c s t (Ne.symm hts)
    have hsA : s∈A := hA ▸ cut.1
    have htA : t∉A := hA ▸ cut.2.1
    refine ⟨A,hr,⟨s,hsA⟩,⟨t,by simpa using htA⟩,?_⟩
    apply fixed_source_global c symmetric s (terminalCut vertices c s) A
    · intro u hus B hsB huB
      exact (terminalCut_spec vertices all c s u (Ne.symm hus)).2.2 B hsB huB
    · intro u hus
      apply best.2
      exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨all u,by simpa using hus⟩,rfl⟩

end QuartetApprox.MinCut.Flow
