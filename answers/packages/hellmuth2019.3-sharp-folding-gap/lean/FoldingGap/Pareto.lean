module

public import FoldingGap.ParetoDefs
public import FoldingGap.Frontier

@[expose] public section

namespace FoldingGap.Figure

variable {m : Mode} {x y : Costs}

theorem realize (h : row m x) : Feasible m input x := by
  obtain ⟨g,_,valid,folded,fc,hv,ht,hr,hc,_⟩ := figure_six
  unfold row at h
  split at h
  · obtain ⟨wv,wt,wr,wc,wx,tm,tr,tc,tx,_⟩ := display_frontier
    rcases h with rfl | rfl | ⟨parallel,term,rfl⟩
    · exact ⟨_,inferInstance,input.network,
        ⟨.inl valid,folded,fun _ => g.terminal,fun _ => display_optimum.1⟩,fc⟩
    · exact ⟨_,inferInstance,wide,⟨.inl wv,wr,fun _ => wt,fun _ => wc⟩,wx⟩
    · exact ⟨_,inferInstance,thin,
        ⟨.inr ⟨parallel,tm⟩,tr,fun h => by simp [term] at h,fun _ => tc⟩,tx⟩
  · rename_i no
    obtain ⟨pm,pr,pc,_⟩ := frontier
    rcases h with rfl | ⟨parallel,term,rfl⟩
    · exact ⟨_,inferInstance,host,⟨.inl hv,hr,fun _ => ht,fun d => (no d).elim⟩,hc⟩
    · exact ⟨_,inferInstance,parallelHost,
        ⟨.inr ⟨parallel,pm⟩,pr,fun h => by simp [term] at h,fun d => (no d).elim⟩,pc⟩

theorem dominated (h : Feasible m input x) : ∃ y, row m y ∧ y ≤ x := by
  obtain ⟨V,inst,N,⟨allowed,r,t,c⟩,rfl⟩ := h
  have ok : Multi N := allowed.elim Valid.multi And.right
  have rare (a : ¬Valid N) (b : ¬Terminal N) : m.parallel = true ∧ m.terminal = false :=
    ⟨(allowed.resolve_left a).1, Bool.eq_false_iff.mpr (fun v => b (t v))⟩
  obtain ⟨_,_,_,_,fc,_,_,_,hc,_⟩ := figure_six
  unfold row
  by_cases disp : m.display = true
  · simp only [ite_eq_left disp]
    obtain ⟨_,_,_,_,wc,_,_,_,dc,all⟩ := display_frontier
    have low := all V N ok r (c disp)
    rw [fc,wc,dc] at low
    rcases low with l|l|⟨a,b,l⟩
    · exact ⟨_,.inl rfl,l⟩
    · exact ⟨_,.inr (.inl rfl),l⟩
    · exact ⟨_,.inr (.inr ⟨(rare a b).1,(rare a b).2,rfl⟩),l⟩
  · simp only [ite_eq_right disp]
    obtain ⟨_,_,pc,all⟩ := frontier
    have low := all V N ok r
    rw [hc,pc] at low
    rcases low with l|l
    · exact ⟨_,.inl rfl,l⟩
    by_cases few : trees N ≤ 2
    · obtain ⟨a,b⟩ := small_exception ok r few
      exact ⟨_,.inr ⟨(rare a b).1,(rare a b).2,rfl⟩,l⟩
    refine ⟨_,.inl rfl,?_⟩
    obtain ⟨h,g,_,v,e,k⟩ := l
    exact ⟨le_trans (by decide : 1 ≤ 2) h,le_trans (by decide : 1 ≤ 2) g,
      Nat.lt_of_not_ge few,v,le_trans (by decide : 10 ≤ 11) e,
      le_trans (by decide : 1 ≤ 2) k⟩

theorem pareto_iff (m : Mode) (x : Costs) : Pareto m input x ↔ row m x := by
  constructor
  · rintro ⟨h,minimal⟩
    obtain ⟨y,w,l⟩ := dominated h
    exact minimal y (realize w) l ▸ w
  intro h
  refine ⟨realize h,?_⟩
  intro y yes le
  obtain ⟨z,k,p⟩ := dominated yes
  have between (u v w : Costs) (a : u ≤ v) (b : v ≤ w)
      (r : u.h < w.h → w.t < u.t) (s : w.h = u.h → u = w) : v = w := by
    obtain ⟨i,j,k,l,m,n⟩ := a
    obtain ⟨o,p,q,d,f,g⟩ := b
    have e := s (le_antisymm (le_of_not_gt (fun x => (r x).not_ge (k.trans q))) (i.trans o))
    subst u
    cases v
    cases w
    simp only [Costs.mk.injEq]
    exact ⟨le_antisymm o i,le_antisymm p j,le_antisymm q k,
      le_antisymm d l,le_antisymm f m,le_antisymm g n⟩
  refine between z y x p le ?_ ?_ <;> unfold row at h k
  all_goals
    by_cases d : m.display = true
    · rw [ite_eq_left d] at h k
      rcases h with rfl|rfl|⟨_,_,rfl⟩ <;>
        rcases k with rfl|rfl|⟨_,_,rfl⟩ <;> decide
    · rw [ite_eq_right d] at h k
      rcases h with rfl|⟨_,_,rfl⟩ <;> rcases k with rfl|⟨_,_,rfl⟩ <;> decide

theorem score_iff (m : Mode) (f : Costs → ℝ) (inc : ∀ a b, a ≤ b → f a ≤ f b) (u : ℝ) :
    IsLeast (f '' {x | Feasible m input x}) u ↔ IsLeast (f '' {x | row m x}) u := by
  constructor
  · rintro ⟨⟨x,yes,rfl⟩,best⟩
    obtain ⟨y,hy,p⟩ := dominated yes
    have eq := le_antisymm (inc y x p) (best ⟨y,realize hy,rfl⟩)
    refine ⟨⟨y,hy,eq⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact best ⟨z,realize hz,rfl⟩
  · rintro ⟨⟨x,yes,rfl⟩,best⟩
    refine ⟨⟨x,realize yes,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,p⟩ := dominated hz
    exact le_trans (best ⟨y,hy,rfl⟩) (inc y z p)

end FoldingGap.Figure
