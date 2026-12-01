module
public import SiteConsistency.DPAssembly
@[expose] public noncomputable section
namespace SiteConsistency.DP

theorem choice_absent (B : Finset Span) (w : Span → Nat) (ok : ∀ e∈B,valid e)
    (a b : Nat) (q : Choice) (member : q∈choices B w a b) : (a,b)∉q.2.1∪q.2.2 := by
  classical
  rcases q with ⟨tag,L,R⟩
  cases tag with
  | none =>
    obtain ⟨win,hL,rfl⟩ := (choice_none B w a b L R).mp member
    simpa only [Finset.union_empty] using skip_absent ((best_iff _ _ _ _ _).mp hL).1
  | some k =>
    obtain ⟨hk,win,hL,hR⟩ := (choice_some B w a b k L R).mp member
    have kb := ends_bounds ok hk
    exact split_absent kb.1 kb.2.1 ((best_iff _ _ _ _ _).mp hL).1 ((best_iff _ _ _ _ _).mp hR).1

theorem union_parts_eq (B : Finset Span) (ok : ∀ e∈B,valid e) (a k b : Nat)
    {L R M N : Finset Span} (left : L∈feasible B a k) (right : R∈feasible B (k+1) b)
    (left' : M∈feasible B a k) (right' : N∈feasible B (k+1) b)
    (same : L∪R=M∪N) : L=M ∧ R=N := by
  classical
  have lm : L⊆M := by
    intro e he
    have hu : e∈M∪N := same ▸ Finset.mem_union_left R he
    exact (Finset.mem_union.mp hu).resolve_right (fun hn => Finset.disjoint_left.mp (split_disjoint ok left right') he hn)
  have ml : M⊆L := by
    intro e he
    have hu : e∈L∪R := same ▸ Finset.mem_union_left N he
    exact (Finset.mem_union.mp hu).resolve_right (fun hr => Finset.disjoint_left.mp (split_disjoint ok left' right) he hr)
  have rn : R⊆N := by
    intro e he
    have hu : e∈M∪N := same ▸ Finset.mem_union_right L he
    exact (Finset.mem_union.mp hu).resolve_left (fun hm => Finset.disjoint_left.mp (split_disjoint ok left' right) hm he)
  have nr : N⊆R := by
    intro e he
    have hu : e∈L∪R := same ▸ Finset.mem_union_right M he
    exact (Finset.mem_union.mp hu).resolve_left (fun hl => Finset.disjoint_left.mp (split_disjoint ok left right') hl he)
  exact ⟨Finset.Subset.antisymm lm ml,Finset.Subset.antisymm rn nr⟩

theorem assemble_injective (B : Finset Span) (w : Span → Nat) (ok : ∀ e∈B,valid e)
    (pos : ∀ e∈B,0<w e) (a b : Nat) : Set.InjOn (assemble B a b) (choices B w a b) := by
  classical
  intro q hq p hp same
  have bare : q.2.1∪q.2.2=p.2.1∪p.2.2 :=
    restore_injective B a b (choice_absent B w ok a b q hq) (choice_absent B w ok a b p hp) same
  rcases q with ⟨tag,L,R⟩
  rcases p with ⟨tag',M,N⟩
  cases tag with
  | none =>
    obtain ⟨win,hL,rfl⟩ := (choice_none B w a b L R).mp hq
    cases tag' with
    | none =>
      obtain ⟨win',hM,rfl⟩ := (choice_none B w a b M N).mp hp
      simpa only [Finset.union_empty] using congrArg (fun H => (none,H,∅) : Finset Span → Choice) bare
    | some j =>
      obtain ⟨hj,win',hM,hN⟩ := (choice_some B w a b j M N).mp hp
      have jb := ends_bounds ok hj
      have root := forced_whole B w pos a j jb.2.2 M hM
      have bare' : L=M∪N := by simpa only [Finset.union_empty] using bare
      have present : (a,j)∈L := by rw [bare']; exact Finset.mem_union_left N root
      have bound := feasible_bounds ((best_iff _ _ _ _ _).mp hL).1 present
      omega
  | some k =>
    obtain ⟨hk,win,hL,hR⟩ := (choice_some B w a b k L R).mp hq
    have kb := ends_bounds ok hk
    have root := forced_whole B w pos a k kb.2.2 L hL
    cases tag' with
    | none =>
      obtain ⟨win',hM,rfl⟩ := (choice_none B w a b M N).mp hp
      have bare' : L∪R=M := by simpa only [Finset.union_empty] using bare
      have present : (a,k)∈M := by rw [← bare']; exact Finset.mem_union_left R root
      have bound := feasible_bounds ((best_iff _ _ _ _ _).mp hM).1 present
      omega
    | some j =>
      obtain ⟨hj,win',hM,hN⟩ := (choice_some B w a b j M N).mp hp
      have jb := ends_bounds ok hj
      have root' := forced_whole B w pos a j jb.2.2 M hM
      have left := ((best_iff _ _ _ _ _).mp hL).1
      have right := ((best_iff _ _ _ _ _).mp hR).1
      have left' := ((best_iff _ _ _ _ _).mp hM).1
      have right' := ((best_iff _ _ _ _ _).mp hN).1
      have kj := anchored_le jb.1 left' right' (bare ▸ Finset.mem_union_left R root)
      have jk := anchored_le kb.1 left right (bare.symm ▸ Finset.mem_union_left N root')
      have eq : k=j := Nat.le_antisymm kj jk
      subst j
      obtain ⟨rfl,rfl⟩ := union_parts_eq B ok a k b left right left' right' bare
      rfl

end SiteConsistency.DP
