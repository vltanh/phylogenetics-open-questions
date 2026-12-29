module
public import RecoveryData
@[expose] public section
namespace Macaron.Recovery
open Finset LevelTwo

theorem shift_of_fits {X : Type*} (s : Star X) (D : Matrix X) (t : ℤ) (h : s.Fits D t) :
    ∃ z : ℤ, (0 ≤ z ∧ z ≤ 3) ∧ s.twice D = 2*t+z := by
  obtain ⟨d,arm,off,hin,geo⟩ := h
  refine ⟨limb2 d s.incoming s.room,?_,?_⟩
  · rcases geo with zero | ⟨tri,near⟩
    · have eq : d = fun _ _ => 0 := by funext i j; exact zero i j
      rw [eq,zero_junction]; decide
    · exact limb2_bounds _ _ _ tri near
  · unfold Star.twice
    rw [limb_shift _ _ arm _ _ off,hin]

theorem count_of_fits {X : Type*} (s : Sample X) (D : Matrix X) (t : ℕ) (h : s.Fits D t) :
    s.count D = t := by
  cases s with
  | single x y => change D x y = _ at h; simp [Sample.count,h]
  | pendant q =>
    obtain ⟨z,bnd,eq⟩ := shift_of_fits _ _ _ h
    change pendantCount (q.twice D) = _
    rw [eq]; exact pendant_count bnd
  | internal l r =>
    obtain ⟨a,b,hl,hr,cross⟩ := h
    obtain ⟨z,hz,ez⟩ := shift_of_fits _ _ _ hl
    obtain ⟨w,hw,ew⟩ := shift_of_fits _ _ _ hr
    change internalCount (l.twice D) (r.twice D) _ = _
    rw [cross,ez,ew]; exact internal_count hz hw

variable {X K : Type*} [Fintype X] [DecidableEq X]
variable {family : K → Finset (Finset X)}

theorem recover_shores (r : X) (F : Finset (Finset X)) (D : Matrix X) (a : Atlas r F D) :
    shores r D = F := by
  classical
  ext e
  have iffTest := decorated_split_iff D F r a.symmetric a.top
    (fun b hb => (a.trueEdges b hb).2) a.nodes e
  simp only [shores,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h => (iffTest h.1 h.2.1).mp h.2.2, a.trueEdges e⟩

/-- The same distance-only formulas recover the hierarchy, all run counts, and
    every entry of the reduced matrix. All choices use only the observed shores. -/
theorem normalize (root : X) (base : K → Matrix X)
    (sites : Finset (Finset X) → Finset X → Sample X)
    (p : Decoration family) (atlas : Atlas root (family p.core) (distances base p))
    (geometry : ∀ e ∈ family p.core, (sites (family p.core) e).Fits (distances base p) (p.runs e)) :
    let D := distances base p
    shores root D = family p.core ∧ recoveredRuns root sites D = p.runs ∧
      ∀ x y, D x y - toll (shores root D) (recoveredRuns root sites D) x y = base p.core x y := by
  dsimp only
  have split := recover_shores _ _ _ atlas
  have runs : recoveredRuns root sites (distances base p) = p.runs := by
    funext e
    by_cases h : e ∈ family p.core
    · simp [recoveredRuns,split,h,count_of_fits _ _ _ (geometry e h)]
    · simp [recoveredRuns,split,h,p.outside e h]
  refine ⟨split,runs,fun x y => ?_⟩
  rw [runs,split]
  exact Int.add_sub_cancel _ _

variable (root : X) (base : K → Matrix X)
    (sites : Finset (Finset X) → Finset X → Sample X)
    (coreAtlas : ∀ k, Atlas root (family k) (base k))
    (atlas : ∀ p : Decoration family, Atlas root (family p.core) (distances base p))
    (geometry : ∀ p : Decoration family, ∀ e ∈ family p.core,
      (sites (family p.core) e).Fits (distances base p) (p.runs e))

include atlas geometry
theorem same_observation (p q : Decoration family) (h : distances base p = distances base q) :
    family p.core = family q.core ∧ p.runs = q.runs ∧ base p.core = base q.core := by
  obtain ⟨sp,tp,cp⟩ := normalize root base sites p (atlas p) (geometry p)
  obtain ⟨sq,tq,cq⟩ := normalize root base sites q (atlas q) (geometry q)
  rw [h] at sp tp cp
  exact ⟨sp.symm.trans sq,tp.symm.trans tq,by funext x y; exact (cp x y).symm.trans (cq x y)⟩

include coreAtlas
theorem lift_fibre (p : Decoration family) :
    ∃ f : {q : Decoration family // distances base q = distances base p} ≃ {j : K // base j = base p.core},
      (∀ q, (f q).val = q.val.core) ∧ (∀ j, (f.symm j).val.runs = p.runs) := by
  let fwd (q : {q : Decoration family // distances base q = distances base p}) :
      {j : K // base j = base p.core} :=
    ⟨q.val.core,(same_observation root base sites atlas geometry q.val p q.property).2.2⟩
  have fam (j : {j : K // base j = base p.core}) : family j.val = family p.core := by
    rw [← recover_shores _ _ _ (coreAtlas j.val),j.property,
      recover_shores _ _ _ (coreAtlas p.core)]
  let inv (j : {j : K // base j = base p.core}) :
      {q : Decoration family // distances base q = distances base p} :=
    ⟨⟨j.val,p.runs,fun e h => p.outside e (by rwa [← fam j])⟩,by
      funext x y
      change base j.val x y + toll (family j.val) p.runs x y = _
      rw [fam j,j.property]; rfl⟩
  refine ⟨⟨fwd,inv,?_,fun _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩
  intro q
  have eq := (same_observation root base sites atlas geometry q.val p q.property).2.1
  apply Subtype.ext
  change (⟨q.val.core,p.runs,_⟩ : Decoration family) = q.val
  obtain ⟨⟨k,v,hv⟩,hq⟩ := q
  change v = p.runs at eq
  subst v; rfl

/-- A reduced uniqueness characterization transfers even when the competitors'
    split families were not specified in advance. -/
theorem uniqueness_transfer (alt : K → Prop) (p : Decoration family)
    (reduced : (∀ j, base j = base p.core → j = p.core) ↔ ¬alt p.core) :
    (∀ q : Decoration family, distances base q = distances base p → q = p) ↔ ¬alt p.core := by
  obtain ⟨f,forward,inverse⟩ := lift_fibre root base sites coreAtlas atlas geometry p
  rw [← reduced]
  constructor
  · intro hu j hj
    let q := f.symm ⟨j,hj⟩
    have he := forward q
    have idq := hu q.val q.property
    simpa [q] using he.trans (congrArg Decoration.core idq)
  · intro hu q hq
    have eq : f ⟨q,hq⟩ = f ⟨p,rfl⟩ := by
      apply Subtype.ext
      exact (hu _ (f ⟨q,hq⟩).property).trans (hu _ (f ⟨p,rfl⟩).property).symm
    exact congrArg Subtype.val (f.injective eq)

end Macaron.Recovery
