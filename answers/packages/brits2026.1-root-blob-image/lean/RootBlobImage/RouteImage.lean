module

public import RootBlobImage.Series
public import RootBlobImage.Paths
public import RootBlobImage.Semidirected

@[expose] public section
namespace RootBlobImage

private theorem serial_accepted {E : Type*} {f : Family} {c : Assignment E}
    (h : legal f c) (path : List E) : accepted f (serial c.internal c.right path) := by
  induction path with
  | nil => exact h.2.1
  | cons i path ih =>
    exact ⟨mul_admissible (h.2.2 i).1 ih.1, family_mul (h.2.2 i).2 ih.2⟩

theorem combined_strict {I E : Type*} [Fintype I] (R : RouteData I E)
    (c : Assignment E) (f : Family) (h : legal f c) :
    Strict (combined R c) ∧ InFamily f (combined R c) := by
  have hs := fun i => serial_accepted h (R.path i)
  refine ⟨mean_strict R.weight R.positive R.total _ (fun i =>
    mul_strict h.1.1 (hs i).1), ?_⟩
  have hf : ∀ i, InFamily f (routeValue R c i) := fun i => family_mul h.1.2 (hs i).2
  cases f with
  | K3P => trivial
  | K2P =>
    exact Finset.sum_congr rfl (fun i _ => congrArg (R.weight i * ·) (hf i))
  | JC =>
    exact ⟨Finset.sum_congr rfl (fun i _ => congrArg (R.weight i * ·) (hf i).1),
      Finset.sum_congr rfl (fun i _ => congrArg (R.weight i * ·) (hf i).2)⟩

theorem serial_uniform {E : Type*} (t : ℝ) (p : List E) :
    serial (fun _ => jc t) (jc t) p = jc (t ^ (p.length + 1)) := by
  induction p with
  | nil => simp [serial]
  | cons e p ih =>
    rw [serial,ih,List.length_cons,pow_succ _ (p.length + 1),mul_comm]
    rfl

theorem route_image {I E : Type*} [Fintype I] (R : RouteData I E)
    (f : Family) (a : Channel) :
    (∃ c, legal f c ∧ combined R c = a) ↔ Strict a ∧ InFamily f a := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact combined_strict R c f hc
  rintro ⟨ha,hf⟩
  let len := fun i => (R.path i).length + 1
  let n := Finset.univ.sup len
  have hmax : ∀ i, len i ≤ n := fun i => Finset.le_sup (f := len) (Finset.mem_univ i)
  obtain ⟨ht,ht',hb,hb',_,hinv⟩ := path_lift R.weight len n R.positive R.total
    (fun i => Nat.succ_pos _) hmax ha f hf
  let t := pathTime a n
  let b := pathAmplifier a R.weight len n
  have htj : accepted f (jc t) := ⟨(jc_strict ht ht').adm, jc_in_family f t⟩
  refine ⟨⟨b,jc t,fun _ => jc t⟩,⟨⟨hb.adm,hb'⟩,htj,fun _ => htj⟩,?_⟩
  apply Eq.trans _ hinv
  simp only [combined,bary,routeValue,serial_uniform]
  rfl

theorem response_image {I E : Type*} [Fintype I] (R : RouteData I E)
    (f : Family) (P : (State → State → ℝ) → ℝ) :
    (∃ c, legal f c ∧ observable R c = P) ↔
    ∃ a, Strict a ∧ InFamily f a ∧ attach a = P := by
  constructor
  · rintro ⟨c,h,rfl⟩
    have ha := combined_strict R c f h
    exact ⟨_,ha.1,ha.2,(funext (collapse R c)).symm⟩
  · rintro ⟨a,h,hf,rfl⟩
    obtain ⟨c,hc,rfl⟩ := (route_image R f a).mpr ⟨h,hf⟩
    exact ⟨c,hc,funext (collapse R c)⟩

theorem jc_suppression {I E : Type*} [Fintype I] (R : RouteData I E)
    (P : (State → State → ℝ) → ℝ) :
    (∃ c, legal .JC c ∧ observable R c = P) ↔
    ∃ a, accepted .JC a ∧ attach a = P := by
  rw [response_image]
  constructor
  · rintro ⟨a,h,hf,e⟩
    exact ⟨a,⟨h.adm,hf⟩,e⟩
  · rintro ⟨a,⟨ha,hf⟩,e⟩
    have he : jc a.x = a := Channel.ext rfl hf.1 (hf.1.trans hf.2)
    have h : Strict a := he ▸ jc_strict ha.x_pos ha.x_lt
    exact ⟨a,h,hf,e⟩

end RootBlobImage
