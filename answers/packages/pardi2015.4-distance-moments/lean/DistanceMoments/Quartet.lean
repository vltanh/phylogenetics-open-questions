module

public import DistanceMoments.Offsets

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H : Type} {N M : Cactus X V E H} {a b c d x y z w : V}
    {e f k : E} {h j : H} {u v : Bool} {es fs : List E} {vs : List V}
    {P T : E → Prop} {U W : V → Prop} {s : Switch H} {α β γ δ : X}


def makeQuartet (ab : α ≠ β) (ac : α ≠ γ) (ad : α ≠ δ) (bc : β ≠ γ) (bd : β ≠ δ) (cd : γ ≠ δ) :
    Quartet X :=
  ⟨⟨![α,β,γ,δ],by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]⟩⟩

structure Cactus.Frame (N : Cactus X V E H) (h : H) (Q : Quartet X) where
  a : V
  b : V
  c : V
  d : V
  aa : N.attached h a (Q.leaves 0)
  bb : N.attached h b (Q.leaves 1)
  cc : N.attached h c (Q.leaves 2)
  dd : N.attached h d (Q.leaves 3)
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

variable {Q : Quartet X}

def Cactus.Frame.translate (f : N.Frame h Q) (r : N.SameSkeleton M) : M.Frame h Q :=
  ⟨f.a,f.b,f.c,f.d,r.attach f.aa,r.attach f.bb,r.attach f.cc,r.attach f.dd,
    f.ab,f.ac,f.ad,f.bc,f.bd,f.cd⟩

lemma gap_quartet (ab : (U x ↔ U a) ∨ (U x ↔ U b)) (ac : (U x ↔ U a) ∨ (U x ↔ U c))
    (ad : (U x ↔ U a) ∨ (U x ↔ U d)) (bc : (U x ↔ U b) ∨ (U x ↔ U c))
    (bd : (U x ↔ U b) ∨ (U x ↔ U d)) (cd : (U x ↔ U c) ∨ (U x ↔ U d)) :
    gap U a b + gap U c d - (gap U a c + gap U b d) = 0 := by
  unfold gap
  by_cases i : U x ↔ U a
  · by_cases j : U x ↔ U b
    · rcases cd with k|k
      · rw [← i,← j,← k]
        simp
      rw [← i,← j,← k]
      simp
      exact sub_eq_zero.mpr (gap_symm U c x)
    rw [← i,← bc.resolve_left j,← bd.resolve_left j]
    simp
    exact sub_eq_zero.mpr (gap_symm U x b)
  rw [← ab.resolve_left i,← ac.resolve_left i,← ad.resolve_left i]
  simp

variable [Fintype E] [DecidableEq E] {L R : E → ℝ}
    {F G : Switch H → X × X → List E}
variable [Fintype H]


omit [Fintype H] in
lemma Cactus.valid.across (n : N.valid) (i : h ≠ j) (r : N.cycleAt h z)
    (s : N.attached h x α) (t : N.attached h y β) (p : x ≠ y)
    (l : ∀ e, N.crosses U e → e ∈ N.cycle j) :
    (U z ↔ U (N.leaf α)) ∨ (U z ↔ U (N.leaf β)) := by
  have a : ∀ f ∈ N.cycle h, ¬N.crosses U f := fun f m b => i (n.one m (l f b))
  exact (n.port_agree i s t p l).imp ((n.uniform r s.1 a).trans) ((n.uniform r t.1 a).trans)

omit [Fintype H] in
lemma Cactus.Frame.local_zero (f : N.Frame h Q) (n : N.valid) (i : h ≠ j) (u : Bool) (L : E → ℝ) :
    Q.eval (fun xy => N.localLen L j u (N.leaf xy.1) (N.leaf xy.2)) = 0 := by
  rw [Quartet.eval]
  simp only [localLen,← sum_add_distrib,← sum_sub_distrib]
  refine sum_eq_zero fun e m => ?_
  have l : ∀ g, N.crosses (N.side j u e) g → g ∈ N.cycle j := fun _ k => n.boundary m k
  rw [← mul_add,← mul_add,← mul_sub,
    gap_quartet (n.across i f.aa.1 f.aa f.bb f.ab l) (n.across i f.aa.1 f.aa f.cc f.ac l) (n.across i f.aa.1 f.aa f.dd f.ad l)
      (n.across i f.aa.1 f.bb f.cc f.bc l) (n.across i f.aa.1 f.bb f.dd f.bd l) (n.across i f.aa.1 f.cc f.dd f.cd l),mul_zero]

lemma Cactus.Frame.other_zero [DecidableEq H] (f : N.Frame h Q) (n : N.valid)
    (p : N.DisplayPaths F) (i : h ≠ j) (L : E → ℝ) :
    Q.eval (response (displayMetric L F) j) = 0 := by
  have a := f.local_zero n i true L
  have b := f.local_zero n i false L
  simp only [Quartet.eval,n.response p,delta] at a b ⊢
  linear_combination a - b

lemma Cactus.valid.frame [DecidableEq H] (n : N.valid) (p : N.DisplayPaths F) (h : H)
    (l : ∀ e, 0 < L e) :
    ∃ Q : Quartet X, Nonempty (N.Frame h Q) ∧ Isolates Q (DistanceMoments.response (displayMetric L F)) h := by
  obtain ⟨e,k,z,g,w⟩ := n.spare h false
  obtain ⟨a,i⟩ := n.attachment (n.hub h)
  obtain ⟨b,j⟩ := n.attachment (n.parent_at h false)
  obtain ⟨c,r⟩ := n.attachment (n.parent_at h true)
  obtain ⟨d,t⟩ := n.attachment ⟨e,(in_spine.mp k).1,g.right⟩
  have ab := n.ne (n.parent_join h false)
  have ac := n.ne (n.parent_join h true)
  have ad := (n.spine_ne k g.right).symm
  have bc := n.diff_parents h
  have bd := n.ne g
  have cd : N.parent h true ≠ z := w.symm
  let Q : Quartet X := makeQuartet (n.different i j ab) (n.different i r ac)
    (n.different i t ad) (n.different j r bc) (n.different j t bd) (n.different r t cd)
  let f : N.Frame h Q := ⟨_,_,_,_,i,j,r,t,ab,ac,ad,bc,bd,cd⟩
  refine ⟨Q,⟨f⟩,?_,fun _ m => f.other_zero n p m.symm L⟩
  rw [Quartet.eval,n.response p,n.response p,n.response p,n.response p]
  change N.delta L h (N.leaf a) (N.leaf b) + N.delta L h (N.leaf c) (N.leaf d) -
    (N.delta L h (N.leaf a) (N.leaf c) + N.delta L h (N.leaf b) (N.leaf d)) ≠ 0
  rw [n.eval_delta i j,n.eval_delta r t,n.eval_delta i r,n.eval_delta j t,
    n.delta_zero r.1 t.1 ac.symm ad.symm,n.delta_zero j.1 t.1 ab.symm ad.symm,add_zero,add_zero]
  exact sub_ne_zero.mpr (n.order h l).ne'

/-- `thm:responses` Affine path costs and an isolating quartet at every cycle. -/
theorem Proof.cactus_responses {X V E H : Type} [Fintype E] [DecidableEq E] [Fintype H]
    [DecidableEq H] (N : Cactus X V E H) (hN : N.valid) (len : E → ℝ)
    (hpos : ∀ e, 0 < len e) (path : Switch H → X × X → List E)
    (hpath : N.DisplayPaths path) :
    Affine (displayMetric len path) (response (displayMetric len path)) ∧
      ∀ h, ∃ Q : Quartet X, Isolates Q (response (displayMetric len path)) h := by
  refine ⟨hN.affine hpath len,fun h => ?_⟩
  obtain ⟨Q,_,q⟩ := hN.frame hpath h hpos
  exact ⟨Q,q⟩

end
end DistanceMoments
