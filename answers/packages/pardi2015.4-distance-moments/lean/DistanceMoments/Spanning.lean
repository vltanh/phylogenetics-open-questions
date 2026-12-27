module

public import DistanceMoments.Fiber

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X V E H : Type} {N M : Cactus X V E H} {a b c d x y z w : V}
    {e f k : E} {h j : H} {u v : Bool} {es fs : List E} {vs : List V}
    {P T : E → Prop} {U W : V → Prop} {s : Switch H} {α β γ δ : X}
variable [Fintype E] [DecidableEq E] {L R : E → ℝ}
    {F G : Switch H → X × X → List E}

lemma Cactus.valid.connected_choice (n : N.valid) (s : Switch H) (x y : V) :
    N.reach (N.retained s) x y := by
  let U := N.reach (N.retained s) x
  have same (e : E) (g : N.retained s e) : ¬N.crosses U e := by
    have j : N.joins e (N.ends e).1 (N.ends e).2 := Or.inl rfl
    exact fun q => (j.cross.mp q) ⟨fun t => t.comp (j.step g),fun t => t.comp (j.rev.step g)⟩
  have b (e : E) : ¬N.crosses U e := by
    intro v
    have p : ¬N.retained s e := fun g => same e g v
    unfold retained at p
    push Not at p
    obtain ⟨h,d⟩ := p
    obtain ⟨es,m,_,r⟩ := n.circular h
    have a (f : E) : f ∈ es ↔ f ∈ N.cycle h := by rw [← r,List.mem_toFinset]
    refine m.not_single (U := U) ((a e).mpr (d.symm ▸ (n.entrance h _).1)) (fun f k => ?_)
    refine ⟨fun l => by_contra fun i => same f ?_ l,fun t => t.symm ▸ v⟩
    exact (n.local_keep ((a f).mp k)).mpr (fun j => i (j.trans d.symm))
  obtain ⟨es,p⟩ := n.connected x y
  have l := p.reaches (P := fun _ => True) fun _ _ => trivial
  exact (l.iff_of (U := U) (fun e _ _ _ j => not_not.mp (fun v => b e (j.cross.mpr v)))).mp
    (.refl _ _ _)

/-- `lem:display` Every choice admits retained paths, with unique leaf distance matrices. -/
theorem Proof.paths {X V E H : Type} [Fintype E] [DecidableEq E]
    (N : Cactus X V E H) (n : N.valid) :
    (∃ F, N.DisplayPaths F) ∧
      ∀ F G, N.DisplayPaths F → N.DisplayPaths G → ∀ L, displayMetric L F = displayMetric L G := by
  constructor
  · have k (s : Switch H) (xy : X × X) :=
      (n.connected_choice s (N.leaf xy.1) (N.leaf xy.2)).simple
    exact ⟨fun s xy => (k s xy).choose,fun s xy => (k s xy).choose_spec⟩
  have r : N.SameSkeleton N := ⟨fun _ _ _ => Iff.rfl,rfl,rfl⟩
  exact fun _ _ u v L => funext fun _ => funext fun xy =>
    r.equal_paths n u v (fun _ => Iff.rfl) L xy

end
end DistanceMoments
