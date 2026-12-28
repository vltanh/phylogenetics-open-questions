import PowerCone

noncomputable section
namespace WaldCone
open Filter Topology Set
variable {I : Type*} [Fintype I] [Nonempty I]
variable (M : Model I) (a : ℝ)

abbrev Height := ↥(Ico (0:ℝ) 1)

def collapse (p : Height × Link M a) : Cone M a := by
  refine ⟨(p.1.val,p.1.val • p.2.val),p.1.property,?_⟩
  by_cases eq : p.1.val=0
  · exact Or.inl ⟨eq,by simp [eq]⟩
  · exact Or.inr ⟨_,p.2.property,lt_of_le_of_ne p.1.property.1 (Ne.symm eq),rfl⟩

theorem continuous_collapse : Continuous (collapse M a) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))

def heightOf (p : Cone M a) : Height := ⟨p.val.1,p.property.1⟩
theorem continuous_heightOf : Continuous (heightOf M a) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem collapse_surjective (nonempty : (Link M a).Nonempty) : Function.Surjective (collapse M a) := by
  intro p
  rcases p.property.2 with ⟨eq,ez⟩|⟨k,hk,_,eq⟩
  · obtain ⟨k,hk⟩ := nonempty
    exact ⟨(heightOf M a p,⟨k,hk⟩),Subtype.ext (Prod.ext rfl (by simp [heightOf,eq,ez,collapse]))⟩
  · exact ⟨(heightOf M a p,⟨k,hk⟩),Subtype.ext (Prod.ext rfl eq.symm)⟩

theorem same_fibre (p q : Height × Link M a) :
    collapse M a p=collapse M a q ↔ p.1=q.1 ∧ (p.1.val=0 ∨ p.2=q.2) := by
  constructor
  · intro eq
    have s := congrArg (fun z : Cone M a => z.val.1) eq
    have u := congrArg (fun z : Cone M a => z.val.2) eq
    change p.1.val=q.1.val at s
    change p.1.val • p.2.val=q.1.val • q.2.val at u
    refine ⟨Subtype.ext s,?_⟩
    by_cases z : p.1.val=0
    · exact Or.inl z
    · rw [←s] at u
      exact Or.inr (Subtype.ext (funext fun i => mul_left_cancel₀ z (congrFun u i)))
  · rintro ⟨s,z|k⟩
    · apply Subtype.ext
      apply Prod.ext (congrArg Subtype.val s)
      change p.1.val • p.2.val=q.1.val • q.2.val
      rw [←s,z,zero_smul,zero_smul]
    · exact congrArg _ (Prod.ext s k)

/-- Compactness of the link makes the geometric cone carry the ordinary quotient topology. -/
theorem collapse_isQuotientMap (compact : IsCompact (Link M a)) (nonempty : (Link M a).Nonempty) :
    IsQuotientMap (collapse M a) := by
  haveI := isCompact_iff_compactSpace.mp compact
  apply IsClosedMap.isQuotientMap _ (continuous_collapse M a) (collapse_surjective M a nonempty)
  intro s closed
  let unwrap (p : Cone M a × Link M a) : Height × Link M a := (heightOf M a p.1,p.2)
  have cu : Continuous unwrap := ((continuous_heightOf M a).comp continuous_fst).prodMk continuous_snd
  let G := unwrap ⁻¹' s ∩ {p : Cone M a × Link M a | collapse M a (unwrap p)=p.1}
  have cg : IsClosed G := (closed.preimage cu).inter (isClosed_eq ((continuous_collapse M a).comp cu) continuous_fst)
  have eq : collapse M a '' s = Prod.fst '' G := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(collapse M a p,p.2),⟨hp,rfl⟩,rfl⟩
    · rintro ⟨⟨p,k⟩,⟨hp,eq⟩,rfl⟩
      exact ⟨_,hp,eq⟩
  rw [eq]; exact isClosedMap_fst_of_compactSpace _ cg

end WaldCone
