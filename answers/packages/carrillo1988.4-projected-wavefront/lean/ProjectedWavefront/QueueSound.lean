module
public import ProjectedWavefront.Transitions
@[expose] public section
noncomputable section
namespace ProjectedWavefront

lemma submitted_mono (d : Prices α k) (w : Words α k) (c : Fin k) (U : Nat)
    {s t : Nat} (h : s ≤ t) : submitted d w c U s ⊆ submitted d w c U t := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step t h ih => exact ih.trans (by intro z hz; exact Or.inl hz)

lemma kept_sound (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (U : Nat) (Q : Queue k)
    (hQ : ∀ z ∈ Q, region d w U z.2 ∧ ∃ A, valid A («prefix» w z.2) ∧ cost d A = z.1)
    (s : Nat) (p : Pos k) (hp : kept Q w c s p) :
    region d w U p ∧ (∃ A, valid A («prefix» w p) ∧ cost d A = s) ∧
      ¬ common w c p 1 := by
  obtain ⟨x,hx,rfl,_⟩ := hp
  obtain ⟨hr,A,ha,hcost⟩ := hQ (s,x) hx
  obtain ⟨B,hb,hbCost⟩ := extend_prefix_witness d hd w c x hr.1 A ha
  exact ⟨free_region d hd w c U x _ hr (extension_common w c x hr.1),
    ⟨B,hb,hbCost.trans hcost⟩,extension_maximal w c x hr.1⟩

lemma submitted_sound (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (U : Nat) (s : Nat) (z : Nat × Pos k) (hz : z ∈ submitted d w c U s) :
    region d w U z.2 ∧ ∃ A, valid A («prefix» w z.2) ∧ cost d A = z.1 := by
  induction s generalizing z with
  | zero =>
    obtain ⟨rfl,hr⟩ := hz
    refine ⟨hr,[],?_,rfl⟩
    exact ⟨by simp,fun i => by simp [spell,«prefix»,zero]⟩
  | succ s ih =>
    rcases hz with hz | hz
    · exact ih z hz
    · obtain ⟨p,J,hp,hJ,hbound,rfl,_,_,hr⟩ := hz
      obtain ⟨_,⟨A,ha,hcost⟩,_⟩ := kept_sound d hd w c U _ ih s p hp
      refine ⟨hr,A++[stepCol w p J],prefix_advance w p J hJ hbound A ha,?_⟩
      change cost d (A++[stepCol w p J]) = s + colCost d (stepCol w p J)
      rw [cost_append,hcost]
      rfl

lemma expanded_sound (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (U s : Nat) (p : Pos k) (hp : expanded d w c U s p) :
    region d w U p ∧ (∃ A, valid A («prefix» w p) ∧ cost d A = s) ∧
      ¬ common w c p 1 :=
  kept_sound d hd w c U _ (fun z hz => submitted_sound d hd w c U s z hz) s p hp

lemma farthest_seed (w : Words α k) (c : Fin k) (Q : Queue k)
    (hQ : ∀ s x, (s,x) ∈ Q → bounded w x) (s : Nat) (x : Pos k) (hx : (s,x) ∈ Q) :
    ∃ y, (s,y) ∈ Q ∧ diag c y = diag c x ∧ x c ≤ y c ∧
      ∀ z, (s,z) ∈ Q → diag c z = diag c y → z c ≤ y c := by
  classical
  let P : Nat → Prop := fun n => ∃ y, (s,y) ∈ Q ∧ diag c y = diag c x ∧ y c = n
  have hP : P (x c) := ⟨x,hx,rfl,rfl⟩
  have hxc := hQ s x hx c
  obtain ⟨y,hy,hdiag,hyc⟩ := Nat.findGreatest_spec hxc hP
  refine ⟨y,hy,hdiag,?_,?_⟩
  · rw [hyc]
    exact Nat.le_findGreatest hxc hP
  · intro z hz hdz
    rw [hyc]
    exact Nat.le_findGreatest (hQ s z hz c) ⟨z,hz,hdz.trans hdiag,rfl⟩

lemma same_diag_shift (c : Fin k) (x y : Pos k) (hd : diag c y = diag c x)
    (hxy : x c ≤ y c) : y = shift x (y c-x c) := by
  funext i
  have hi := congrFun hd i
  unfold diag at hi
  unfold shift
  omega

lemma clipped_suffix (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (x : Pos k) (r : Nat) (B : Aln α k) (hb : valid B (suffix w x)) :
    valid (clipped (fun _ => r) B) (suffix w (shift x r)) ∧
      cost d (clipped (fun _ => r) B) ≤ cost d B := by
  have hp : ∀ i j, i < j → sides (d i j) ∧ zeroDiag (d i j) := by
    intro i j hij
    exact ⟨(hd i j hij).1,fun z => ((hd i j hij).2 z z).2 rfl⟩
  refine ⟨?_,cost_clipped d hp B r⟩
  convert valid_clipped B (suffix w x) hb (fun _ => r) using 1
  funext i
  simp [suffix,shift,List.drop_drop,Nat.add_comm]

/-- Replace a submitted seed by its actual retained farthest representative,
then clip the continuation to the end of its common run. -/
lemma promote_seed (d : Prices α k) (hd : allowedPrices d) (w : Words α k)
    (c : Fin k) (U s D : Nat) (x : Pos k) (hx : (s,x) ∈ submitted d w c U s)
    (B : Aln α k) (hb : valid B (suffix w x)) (budget : s + cost d B ≤ D) :
    ∃ p C, expanded d w c U s p ∧ valid C (suffix w p) ∧
      s + cost d C ≤ D := by
  have hQ : ∀ t y, (t,y) ∈ submitted d w c U s → bounded w y :=
    fun t y hy => (submitted_sound d hd w c U s (t,y) hy).1.1
  obtain ⟨y,hy,hdiag,hxy,hmax⟩ := farthest_seed w c _ hQ s x hx
  let r := y c-x c
  have heq : y = shift x r := same_diag_shift c x y hdiag hxy
  obtain ⟨hb',hcost⟩ := clipped_suffix d hd w x r B hb
  have hv : valid (clipped (fun _ => r) B) (suffix w y) := heq ▸ hb'
  let t := sSup {t | common w c y t}
  obtain ⟨hv',hcost'⟩ := clipped_suffix d hd w y t _ hv
  refine ⟨extend w c y,clipped (fun _ => t) (clipped (fun _ => r) B),?_,hv',?_⟩
  · exact ⟨y,hy,rfl,hmax⟩
  · exact (Nat.add_le_add_left (hcost'.trans hcost) s).trans budget

end ProjectedWavefront
