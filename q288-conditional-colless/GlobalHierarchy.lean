import Grafting

namespace ConditionalColless.Grafting
open Finset Subsets

/-- Build a hierarchy by successively opening one tip of a partially resolved
tree into a new child block. `K` records every clade prescribed by such a step. -/
inductive Plan : Finset ℕ → Finset (Finset ℕ) → Type
  | star (D : Finset ℕ) (nonempty:D.Nonempty) : Plan D ∅
  | grow {D K} (p : Plan D K) (s : Site) (anchor:s.anchor∈D) (fresh:s.clean D)
      (branching:2≤s.taxa.card) (proper:∃ y∈D,y≠s.anchor) :
      Plan (s.expand D) (s.extend K)

namespace Plan
variable {D : Finset ℕ} {K : Finset (Finset ℕ)}

theorem nonempty (p : Plan D K) : D.Nonempty := by
  induction p with
  | star _ h => exact h
  | grow _ s a _ _ _ => exact ⟨_,s.expand_contains _ a⟩

theorem bounded (p : Plan D K) : ∀ C∈K,C⊆D := by
  induction p with
  | star => simp
  | grow _ s a _ _ _ ih =>
    intro C h
    rcases mem_insert.mp h with rfl|h
    · rw [Site.expand,if_pos a];exact subset_union_right
    · obtain ⟨B,hB,rfl⟩:=mem_image.mp h;exact s.expand_mono (ih B hB)

/-- The child blocks at each vertex carry the total weights of the original
taxa below each surviving representative. -/
def blocks : {D : Finset ℕ} → {K : Finset (Finset ℕ)} → Plan D K → (ℕ→ℕ) → List Block
  | _,_,.star X h,w => [⟨X,w,card_pos.mpr h⟩]
  | _,_,.grow prior s _ _ _ _,w => ⟨s.taxa,w,card_pos.mpr s.nonempty⟩::prior.blocks (s.weights w)

noncomputable def equivalence : {D : Finset ℕ} → {K : Finset (Finset ℕ)} → (p : Plan D K) → (w : ℕ→ℕ) → Config (p.blocks w) ≃ Refinements K D
  | _,_,.star _ _ ,_ =>
    { toFun := fun z=>z.1
      invFun := fun z=>(z,())
      left_inv := fun ⟨_,_⟩=>rfl
      right_inv := fun _=>rfl }
  | _,_,.grow prior s a clean _ _,w =>
    (Equiv.prodCongr (Equiv.refl _) (prior.equivalence (s.weights w))).trans
      (graftEquiv s _ _ a clean prior.bounded)

theorem preserves_score (p : Plan D K) (w : ℕ→ℕ) (z : Config (p.blocks w)) :
    colless w ((p.equivalence w z).val)=configScore (p.blocks w) z := by
  induction p generalizing w with
  | star X h => exact (add_zero _).symm
  | grow p s a c _ _ ih =>
    obtain ⟨u,t⟩:=z
    let v:=p.equivalence (s.weights w) t
    have lv:=valid_labels v.property.1
    have g : Good v.val := by simpa only [Good,lv] using v.property.1
    have h:=graft_score s w (valid_labels u.property.1) g (show s.clean (labels v.val) by rwa [lv])
    change colless w (graft s.anchor u.val v.val)=colless w u.val+configScore _ t
    rw [h,lv,if_pos a,add_comm];exact congrArg (colless w u.val+·) (ih (s.weights w) t)

end Plan

noncomputable def globalFinite (K : Finset (Finset ℕ)) (D : Finset ℕ) (nonempty:D.Nonempty) :
    Fintype (Refinements K D) := Fintype.ofEquiv (Outcome (build K (fun _=>1) D.card D))
      (refinementEquiv K D (fun _=>1) (card_pos.mpr nonempty))

noncomputable def globalMean (K : Finset (Finset ℕ)) (D : Finset ℕ) (nonempty:D.Nonempty) (w : ℕ→ℕ) : ℚ :=
  letI := globalFinite K D nonempty
  average (fun t:Refinements K D=>colless w t.val)

noncomputable def globalVariance (K : Finset (Finset ℕ)) (D : Finset ℕ) (nonempty:D.Nonempty) (w : ℕ→ℕ) : ℚ :=
  letI := globalFinite K D nonempty
  var (fun t:Refinements K D=>colless w t.val)

theorem average_transport {α β : Type} [Fintype α] [Fintype β] (e:α≃β) (f:β→ℚ) :
    average f=average (fun x=>f (e x)) := by
  unfold average;rw [e.sum_comp,Fintype.card_congr e]

theorem var_transport {α β : Type} [Fintype α] [Fintype β] (e:α≃β) (f:β→ℚ) :
    var f=var (fun x=>f (e x)) := by
  unfold var;rw [average_transport e f,average_transport e (fun x=>(f x-_)^2)]

private theorem count_atom (b : Block) : (Fintype.card b.Atom:ℚ)=N b.children.card := by
  rw [←mass_state b.weight b.children b.positive]
  unfold mass
  exact_mod_cast (Fintype.card_congr (refinementEquiv ∅ b.children b.weight b.positive)).symm

theorem count_config (bs : List Block) : (Fintype.card (Config bs):ℚ)=(bs.map fun b=>N b.children.card).prod := by
  induction bs with
  | nil => simp [Config]
  | cons b bs ih =>
    change (Fintype.card (b.Atom×Config bs):ℚ)=_
    simp [Fintype.card_prod,count_atom,ih]

/-- The explicit child-subset expressions computed from the hierarchy hold for
the actual uniform sample of whole labelled binary trees displaying K. -/
theorem global_moments {D K} (p : Plan D K) (w : ℕ→ℕ) :
    globalMean K D p.nonempty w=((p.blocks w).map fun b=>subsetMean b.weight b.children).sum ∧
    globalVariance K D p.nonempty w=((p.blocks w).map fun b=>
      grouped b.children b.children (subsetNoise b.weight)/N b.children.card).sum := by
  letI := globalFinite K D p.nonempty
  have eq : (fun z:Config (p.blocks w)=>colless w (p.equivalence w z).val)=configScore (p.blocks w) :=
    funext (p.preserves_score w)
  unfold globalMean globalVariance
  change average (fun t:Refinements K D=>colless w t.val)=_ ∧ var (fun t:Refinements K D=>colless w t.val)=_
  rw [average_transport (p.equivalence w),var_transport (p.equivalence w),eq]
  exact explicit_hierarchy_moments _

theorem global_count {D K} (p : Plan D K) (w : ℕ→ℕ) :
    (@Fintype.card (Refinements K D) (globalFinite K D p.nonempty):ℚ) =
      ((p.blocks w).map fun b=>N b.children.card).prod := by
  letI:=globalFinite K D p.nonempty
  exact (congrArg (fun n:ℕ=>(n:ℚ)) (Fintype.card_congr (p.equivalence w)).symm).trans (count_config _)

end ConditionalColless.Grafting
