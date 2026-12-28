module

public import BoundaryTrees.Necessary

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {f A B L R Z : Spectrum} {s j k t : Character}

lemma Pairs.matching (p : Pairs f A B L R Z) (b : Base f A B)
    (case : localCriterion f A B) : starMatch f A B L R Z := by
  refine ⟨p.left,p.right,p.tip,?_⟩
  intro u v w a
  by_cases hu : u = 0
  · subst u
    rw [zero_add] at a
    obtain rfl := char_solve _ _ a
    simp only [threePort,b.ref.1,mul_one,p.left.1,one_mul,p.rz,rightPair]
  by_cases hv : v = 0
  · subst v
    rw [add_zero] at a
    obtain rfl := char_solve _ _ a
    simp only [threePort,b.ref.1,mul_one,p.right.1,p.lz,leftPair]
  by_cases hw : w = 0
  · subst w
    rw [add_zero] at a
    obtain rfl := char_solve _ _ a
    simp only [threePort,p.tip.1,mul_one,p.lr,← add_mul,b.share,one_mul]
  obtain ⟨uv,uw,vw⟩ := char_distinct u v w hu hv hw a
  rcases case with rfl | ⟨s,j,k,hs,hj,hk,sj,sk,jk,one,eq,lt,ratio⟩
  · rw [(p.at_one (s := u) rfl).1,(p.at_one (s := v) rfl).2.1,(p.at_one (s := w) rfl).2.2]
    simp [threePort,identity]
  have l := (p.ratio b eq lt).mpr ratio
  have r : R j = R k := by
    apply mul_left_cancel₀ (p.left.2 j).ne'
    rw [p.lr,l,p.lr,eq]
  have same (x y : Character) (nx : x ≠ 0) (ny : y ≠ 0) (xs : x ≠ s) (ys : y ≠ s) :
      f x = f y ∧ L x = L y ∧ R x = R y := by
    have hx := (char_cases s j k x hs hj hk sj sk jk nx).resolve_left xs
    have hy := (char_cases s j k y hs hj hk sj sk jk ny).resolve_left ys
    grind
  obtain ⟨ls,rs,zs⟩ := p.at_one one
  by_cases us : u = s
  · subst u
    obtain ⟨ef,_,er⟩ := same v w hv hw uv.symm uw.symm
    rw [threePort,one,ls,one_mul,mul_one,er,p.rz,ef,rightPair]
  by_cases vs : v = s
  · subst v
    obtain ⟨ef,el,_⟩ := same u w hu hw us vw.symm
    rw [threePort,one,rs,mul_one,mul_one,el,p.lz,ef,leftPair]
  have ws : w = s := by
    have cu := char_cases u v w s hu hv hw uv uw vw hs
    exact ((cu.resolve_left (Ne.symm us)).resolve_left (Ne.symm vs)).symm
  subst w
  obtain ⟨ef,el,_⟩ := same u v hu hv us vs
  rw [threePort,zs,el,p.lr,ef];ring

/-- `lem:three` A positive formal star exists exactly on the indicated spectral locus. -/
theorem Proof.three_port_boundary (f A B : Spectrum)
    (hf : positiveNormalized f) (hbound : unitBounded f)
    (hA : ∀ h : Character, 0 < A h) (hB : ∀ h : Character, 0 < B h)
    (hweight : A 0 + B 0 = 1) :
    (∃ L R Z : Spectrum, starMatch f A B L R Z) ↔ localCriterion f A B := by
  have b : Base f A B := ⟨hf,hbound,hA,hB,hweight⟩
  exact ⟨fun ⟨_,_,_,h⟩ => h.criterion b,fun h => ⟨_,_,_,b.recover.matching b h⟩⟩

/-- `lem:connectors` The square-root formulas supply the unique positive connectors. -/
theorem Proof.three_port_connectors (f A B : Spectrum)
    (hf : positiveNormalized f) (hbound : unitBounded f)
    (hA : ∀ h : Character, 0 < A h) (hB : ∀ h : Character, 0 < B h)
    (hweight : A 0 + B 0 = 1) (hcase : localCriterion f A B) :
    starMatch f A B (leftConnector f A B) (rightConnector f A B) (hybridConnector f A B) ∧
      ∀ L R Z : Spectrum, starMatch f A B L R Z →
        L = leftConnector f A B ∧ R = rightConnector f A B ∧ Z = hybridConnector f A B := by
  have b : Base f A B := ⟨hf,hbound,hA,hB,hweight⟩
  exact ⟨b.recover.matching b hcase,fun _ _ _ h => (h.pairs b).unique⟩

/-- `lem:four` Strict quartet discrepancies for a backbone with two changing segments. -/
theorem Proof.two_nonidentity_backbone_obstruction (a b A B : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hA : 0 < A) (hB : 0 < B) :
    let q := quartetTotal a b A B
    let p := quartetProducts a b A B
    q - p.1 = A*b*(1-a^2) ∧ q - p.2.1 = B*a*(1-b^2) ∧
      q - p.2.2 = A*b*(1-a^2) + B*a*(1-b^2) ∧
      p.1 < q ∧ p.2.1 < q ∧ p.2.2 < q := by
  dsimp only [quartetTotal,quartetProducts]
  have x : 0 < A*b*(1-a^2) := mul_pos (mul_pos hA hb) (by nlinarith)
  have y : 0 < B*a*(1-b^2) := mul_pos (mul_pos hB ha) (by nlinarith)
  refine ⟨by ring,by ring,by ring,?_,?_,?_⟩
  · linarith
  · linarith
  linarith

end
end BoundaryTrees
