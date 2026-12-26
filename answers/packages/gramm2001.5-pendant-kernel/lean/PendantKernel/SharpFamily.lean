module
public import PendantKernel.SharpCertificate
public import PendantKernel.SharpGroupValue
public import PendantKernel.RestrictionScore
@[expose] public section
namespace PendantKernel

theorem sharpCompletion_pattern (M : Finset Nat) (base : Table) (dis : Disjoint M anchorTaxa)
    (r : Nat) (hr : r ∈ M) : FivePattern (sharpCompletion M base) r := by
  have anchor : anchorTaxa = ({0,1,2,3} : Finset Nat) := by decide +kernel
  have p012 : sharpPartner {0,1,2} = 0 := by decide +kernel
  have p013 : sharpPartner {0,1,3} = 0 := by decide +kernel
  have p023 : sharpPartner {0,2,3} = 2 := by decide +kernel
  have p123 : sharpPartner {1,2,3} = 1 := by decide +kernel
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← anchor]
    simp only [sharpCompletion,eq_self_iff_true,ite_true]
  · rw [← quad_rotate r 0 1 2,sharpCompletion_one M base dis r 0 1 2 hr
      (by decide) (by decide) (by decide),p012]
    exact Finset.pair_comm r 0
  · rw [← quad_rotate r 0 1 3,sharpCompletion_one M base dis r 0 1 3 hr
      (by decide) (by decide) (by decide),p013]
    exact Finset.pair_comm r 0
  · rw [← quad_rotate r 0 2 3,sharpCompletion_one M base dis r 0 2 3 hr
      (by decide) (by decide) (by decide),p023]
    exact Finset.pair_comm r 2
  · rw [← quad_rotate r 1 2 3,sharpCompletion_one M base dis r 1 2 3 hr
      (by decide) (by decide) (by decide),p123]
    exact Finset.pair_comm r 1

def anchorTree : Tree := .fork (.fork (.tip 0) (.tip 1)) (.fork (.tip 2) (.tip 3))

theorem anchorTree_valid : valid anchorTaxa anchorTree := by
  unfold valid
  decide +kernel

theorem sharp_family (k : Nat) (pos : 0 < k) :
    ∃ (V M : Finset Nat) (Q : Table) (R : Tree), wellFormed V Q ∧ Certified V M Q R ∧
      M.card = k+1 ∧ optimum V Q = k+1 ∧ ∀ x ∈ M, optimum (V.erase x) Q = k := by
  classical
  let M : Finset Nat := (Finset.range (k+1)).image (fun i => i+4)
  have cardM : M.card = k+1 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega)]
    simp
  have many : 2 ≤ M.card := by omega
  have nonempty : M.Nonempty := Finset.card_pos.mp (by omega)
  have dis : Disjoint M anchorTaxa := by
    apply Finset.disjoint_left.mpr
    intro x hx hsmall
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hlt : i+4 < 4 := Finset.mem_range.mp hsmall
    omega
  obtain ⟨R,validR⟩ := valid_exists M nonempty
  let V := M ∪ anchorTaxa
  let G := Tree.fork R anchorTree
  have validG : valid V G := valid_fork M anchorTaxa R anchorTree validR anchorTree_valid dis
  let base := displayedTable V G validG
  have baseWF : wellFormed V base := by
    intro q hq
    have h := displayedTable_spec V G validG q hq
    exact ⟨h.1,h.2.1⟩
  have baseDisplay : ∀ q ∈ V.powersetCard 4, apart G q (base q) = true :=
    fun q hq => (displayedTable_spec V G validG q hq).2.2
  let Q := sharpCompletion M base
  have wf : wellFormed V Q := sharpCompletion_wellFormed M base dis baseWF
  have cert : Certified V M Q R :=
    sharpCompletion_certified M R anchorTree many validR anchorTree_valid dis base baseWF baseDisplay
  have pattern : ∀ r ∈ M, FivePattern Q r := sharpCompletion_pattern M base dis
  have value : optimum V Q = M.card :=
    sharp_module_value M Q dis nonempty wf (Or.inr ⟨R,cert⟩) pattern
  refine ⟨V,M,Q,R,wf,cert,cardM,value.trans cardM,?_⟩
  intro x hx
  let N := M.erase x
  have cardN : N.card = k := by rw [Finset.card_erase_of_mem hx,cardM]; omega
  have Nnonempty : N.Nonempty := Finset.card_pos.mp (by omega)
  have Nsub : N ⊆ M := Finset.erase_subset x M
  have disN : Disjoint N anchorTaxa := dis.mono Nsub Finset.Subset.rfl
  have notAnchor : x ∉ anchorTaxa := fun h => Finset.disjoint_left.mp dis hx h
  have eraseV : V.erase x = N ∪ anchorTaxa := by
    ext y
    simp only [V,N,Finset.mem_erase,Finset.mem_union]
    have ha : y ∈ anchorTaxa → y ≠ x := by intro h hyx; subst y; exact notAnchor h
    tauto
  have subV : N ∪ anchorTaxa ⊆ V := Finset.union_subset_union Nsub Finset.Subset.rfl
  have wfN := wellFormed_mono V (N ∪ anchorTaxa) Q wf subV
  have inter : (N ∪ anchorTaxa) ∩ M = N := by
    ext y
    simp only [Finset.mem_inter,Finset.mem_union]
    have nM : y ∈ N → y ∈ M := fun h => Nsub h
    have apart : y ∈ anchorTaxa → y ∉ M := fun ha hm => Finset.disjoint_left.mp dis hm ha
    tauto
  have groupCert : N.card = 1 ∨ ∃ R', Certified (N ∪ anchorTaxa) N Q R' := by
    by_cases one : N.card = 1
    · exact Or.inl one
    · right
      have manyN : 2 ≤ N.card := by omega
      obtain ⟨R',certN⟩ := certificate_restrict V (N ∪ anchorTaxa) M Q R wf cert subV
        ⟨0,Finset.mem_union_right _ (by decide),
          fun h => Finset.disjoint_left.mp dis h (by decide)⟩
        (by rw [inter]; exact manyN)
      rw [inter] at certN
      exact ⟨R',certN⟩
  have valueN := sharp_module_value N Q disN Nnonempty wfN groupCert
    (fun r hr => pattern r (Nsub hr))
  rw [eraseV]
  exact valueN.trans cardN

end PendantKernel
