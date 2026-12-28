module
public import EditDetour.Lower
public section
namespace EditDetour

private theorem run_arm {n k} {p q : Cell n k} {z} (h : Run (ballEdge n k) p z q)
    (hq : q.1.val=0) : ∃ d, Arm z (List.replicate p.1.val false) d ∧ p.2.val = q.2.val+d := by
  induction h with
  | nil v => exact ⟨0,by simpa [hq] using (@Arm.nil Bool _),by simp⟩
  | @cons u v w z c ed _ ih =>
    obtain ⟨d,a,hd⟩ := ih hq
    cases c with
    | none =>
      obtain ⟨hi,hj⟩ := ed
      refine ⟨1+d,?_,by omega⟩
      simpa [hi,List.replicate_succ,prepend] using Arm.skip false a
    | some c =>
      rcases ed with ⟨hi,hj⟩ | ⟨hi,hj⟩
      · refine ⟨1+d,?_,?_⟩
        · simpa [hi,prepend,armCost] using Arm.emit c none a
        · omega
      · refine ⟨armCost c (some false)+d,?_,by omega⟩
        simpa [hi,List.replicate_succ,prepend] using Arm.emit c (some false) a

private theorem arm_run {n k} {z x : List Bool} {d} (h : Arm z x d) (p : Cell n k)
    (hx : x=List.replicate p.1.val false) (hd : d≤p.2.val) :
    ∃ q : Cell n k, q.1.val=0 ∧ Run (ballEdge n k) p z q := by
  induction h generalizing p with
  | nil =>
    have eq : p.1.val=0 := by simpa only [List.length_nil,List.length_replicate] using (congrArg List.length hx).symm
    exact ⟨p,eq,.nil p⟩
  | @skip z x d a _ ih =>
    have len := congrArg List.length hx
    simp only [List.length_cons,List.length_replicate] at len
    let i : Fin (n+1) := ⟨x.length,by have := p.1.isLt; omega⟩
    let j : Fin (k+1) := ⟨p.2.val-1,by have := p.2.isLt; omega⟩
    have eq : a::x = false :: List.replicate i.val false := by simpa [i,←len,List.replicate_succ] using hx
    obtain ⟨_,xt⟩ := List.cons.inj eq
    obtain ⟨q,f,r⟩ := ih (i,j) xt (by dsimp [j]; omega)
    refine ⟨q,f,.cons none ?_ r⟩
    exact ⟨len.symm,by dsimp [j]; omega⟩
  | @emit z x d c a _ ih =>
    let j : Fin (k+1) := ⟨p.2.val-armCost c a,by have := p.2.isLt; omega⟩
    cases a with
    | none =>
      obtain ⟨q,f,r⟩ := ih (p.1,j) hx (by dsimp [j]; omega)
      have e : ballEdge n k p (some c) (p.1,j) := by
        apply Or.inl
        refine ⟨rfl,?_⟩
        dsimp [j,armCost]
        simp only [armCost] at hd
        omega
      exact ⟨q,f,.cons (some c) e r⟩
    | some a =>
      have len := congrArg List.length hx
      simp only [prepend,List.length_cons,List.length_replicate] at len
      let i : Fin (n+1) := ⟨x.length,by have := p.1.isLt; omega⟩
      have eq : a::x = false :: List.replicate i.val false := by
        simpa [i,prepend,←len,List.replicate_succ] using hx
      obtain ⟨rfl,xt⟩ := List.cons.inj eq
      obtain ⟨q,f,r⟩ := ih (i,j) xt (by dsimp [j]; omega)
      refine ⟨q,f,.cons (some c) (Or.inr ⟨len.symm,?_⟩) r⟩
      dsimp [j]; omega

theorem state_upper (n k : Nat) :
    ∃ (e : Cell n k → Option Bool → Cell n k → Prop) (start final : Cell n k → Prop),
      (∀ z, accepts e start final z ↔
        edit z (List.replicate n false) + edit z (List.replicate n false) ≤ 2*k) ∧
      Fintype.card (Cell n k) = (n+1)*(k+1) := by
  let p : Cell n k := (⟨n,by omega⟩,⟨k,by omega⟩)
  refine ⟨ballEdge n k, (· = p), (fun q => q.1.val=0), ?_,by simp [Cell]⟩
  intro z
  constructor
  · rintro ⟨u,q,rfl,final,r⟩
    obtain ⟨d,a,hd⟩ := run_arm r final
    have little := (pair_optimum z (List.replicate n false)).2 _ a
    change k = _ + d at hd
    omega
  · intro ok
    obtain ⟨q,final,r⟩ := arm_run (pair_optimum z (List.replicate n false)).1 p rfl (by
      change _ ≤ k; omega)
    exact ⟨p,q,rfl,final,r⟩

end EditDetour
