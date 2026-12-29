module
public import PendantKernel.SharpConstruction
@[expose] public section
namespace PendantKernel

theorem two_inside (q M : Finset Nat) (a b : Nat) (aq : a ∈ q) (bq : b ∈ q)
    (aM : a ∈ M) (bM : b ∈ M) (hab : a ≠ b) : 2 ≤ (q ∩ M).card := by
  have h : 1 < (q ∩ M).card := Finset.one_lt_card.mpr
    ⟨a,Finset.mem_inter.mpr ⟨aq,aM⟩,b,Finset.mem_inter.mpr ⟨bq,bM⟩,hab⟩
  omega

theorem union_outside (M : Finset Nat) (o : Nat) (ho : o ∈ (M ∪ anchorTaxa)\M) : o ∈ anchorTaxa := by
  obtain ⟨hoV,hoM⟩ := Finset.mem_sdiff.mp ho
  exact (Finset.mem_union.mp hoV).resolve_left hoM

theorem sharpCompletion_certified (M : Finset Nat) (R A : Tree) (many : 2 ≤ M.card)
    (validR : valid M R) (validA : valid anchorTaxa A) (dis : Disjoint M anchorTaxa)
    (base : Table) (wf : wellFormed (M ∪ anchorTaxa) base)
    (display : ∀ q ∈ (M ∪ anchorTaxa).powersetCard 4, apart (.fork R A) q (base q) = true) :
    Certified (M ∪ anchorTaxa) M (sharpCompletion M base) R := by
  classical
  have validG := valid_fork M anchorTaxa R A validR validA dis
  have outside0 : 0 ∈ anchorTaxa := by decide +kernel
  have not0 : 0 ∉ M := fun h => Finset.disjoint_left.mp dis h outside0
  refine ⟨?_,many,validR,?_,?_,?_,?_⟩
  · apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_union_left,?_⟩
    intro heq
    have hm : 0 ∈ M := by rw [heq]; exact Finset.mem_union_right _ outside0
    exact not0 hm
  · intro q hq
    obtain ⟨qM,qcard⟩ := Finset.mem_powersetCard.mp hq
    have qsub : q ⊆ M ∪ anchorTaxa := qM.trans Finset.subset_union_left
    have hqV := Finset.mem_powersetCard.mpr ⟨qsub,qcard⟩
    have w := wf q hqV
    rw [sharpCompletion_many M base dis q (by rw [Finset.inter_eq_left.mpr qM,qcard]; omega)]
    rw [← apart_fork_inside M anchorTaxa R A validR validA dis q (base q) qM qcard w.1 w.2]
    exact display q hqV
  · intro a ha b hb c hc nd o ho
    have out := union_outside M o ho
    have notM := (Finset.mem_sdiff.mp ho).2
    have neq : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simpa [and_assoc] using nd
    have ao : a ≠ o := by intro h; subst o; exact notM ha
    have bo : b ≠ o := by intro h; subst o; exact notM hb
    have co : c ≠ o := by intro h; subst o; exact notM hc
    let q : Finset Nat := {a,b,c,o}
    have qcard : q.card = 4 := by simp [q,neq.1,neq.2.1,neq.2.2,ao,bo,co]
    have qsub : q ⊆ M ∪ anchorTaxa := by
      simp only [q,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Finset.mem_union_left _ ha,Finset.mem_union_left _ hb,
        Finset.mem_union_left _ hc,Finset.mem_union_right _ out⟩
    have hq := Finset.mem_powersetCard.mpr ⟨qsub,qcard⟩
    have w := wf q hq
    have aq : a ∈ q := by simp [q]
    have bq : b ∈ q := by simp [q]
    change (a ∈ sharpCompletion M base q ↔ b ∈ sharpCompletion M base q) ↔ close R a b c = true
    rw [sharpCompletion_many M base dis q (two_inside q M a b aq bq ha hb neq.1)]
    rw [same_displayed_iff (M ∪ anchorTaxa) (.fork R A) validG q (base q) qcard w.1 w.2
      (display q hq) a b aq bq neq.1]
    change (apart (.fork R A) {a,b,c,o} {a,b} = true) ↔ close R a b c = true
    rw [apart_fork_three M anchorTaxa R A validR validA dis a b c o ha hb hc out nd]
  · intro a ha b hb hab x hx y hy hxy
    have xOut := union_outside M x hx
    have yOut := union_outside M y hy
    have xM := (Finset.mem_sdiff.mp hx).2
    have yM := (Finset.mem_sdiff.mp hy).2
    have ax : a ≠ x := by intro h; subst x; exact xM ha
    have ay : a ≠ y := by intro h; subst y; exact yM ha
    have bx : b ≠ x := by intro h; subst x; exact xM hb
    have by' : b ≠ y := by intro h; subst y; exact yM hb
    let q : Finset Nat := {a,b,x,y}
    have qcard : q.card = 4 := by simp [q,hab,ax,ay,bx,by',hxy]
    have qsub : q ⊆ M ∪ anchorTaxa := by
      simp only [q,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Finset.mem_union_left _ ha,Finset.mem_union_left _ hb,
        Finset.mem_union_right _ xOut,Finset.mem_union_right _ yOut⟩
    have hq := Finset.mem_powersetCard.mpr ⟨qsub,qcard⟩
    have w := wf q hq
    have aq : a ∈ q := by simp [q]
    have bq : b ∈ q := by simp [q]
    change a ∈ sharpCompletion M base q ↔ b ∈ sharpCompletion M base q
    rw [sharpCompletion_many M base dis q (two_inside q M a b aq bq ha hb hab)]
    apply (same_displayed_iff (M ∪ anchorTaxa) (.fork R A) validG q (base q) qcard w.1 w.2
      (display q hq) a b aq bq hab).mpr
    have rootM : M ∈ clades (.fork R A) := by
      rw [← validR.2]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (root_clade R))
    have inter : q ∩ M = {a,b} := by
      ext z
      simp only [q,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      aesop
    exact (apart_iff (.fork R A) q {a,b}).mpr ⟨M,rootM,Or.inl inter⟩
  · intro a ha b hb x hx y hy z hz nd
    have xOut := union_outside M x hx
    have yOut := union_outside M y hy
    have zOut := union_outside M z hz
    have xa : x ≠ a := by intro h; subst x; exact (Finset.mem_sdiff.mp hx).2 ha
    have xb : x ≠ b := by intro h; subst x; exact (Finset.mem_sdiff.mp hx).2 hb
    unfold same
    rw [sharpCompletion_one M base dis a x y z ha xOut yOut zOut,
      sharpCompletion_one M base dis b x y z hb xOut yOut zOut]
    simp [xa,xb]

end PendantKernel
