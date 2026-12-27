module

public import ExplicitCover.PairBudget

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset
namespace Pairs

variable {U V T : Tree} {F : Family} {m : Finset ℕ → Bool} {k : ℕ}

def Visible (F : Family) (T : Tree) (r : Fin k → ℕ) :=
  ∀ x ∈ boundary F T, ∃ i, r i = x

lemma visible_size {r : Fin k → ℕ} (v : Visible F T r) :
    (boundary F T).card ≤ k := by
  have h : boundary F T ⊆ univ.image r := by
    intro x hx
    obtain ⟨i,e⟩ := v x hx
    exact mem_image.mpr ⟨i,mem_univ _,e⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp))

lemma thin_mask {x : ℕ} (h : x ∈ U.leaves) (sub : U.leaves ⊆ T.leaves) :
    thin F T (mask F U x) = mask F T x := by
  by_cases e : x ∈ boundary F U
  · simp [mask,e,thin]
  have t : x ∉ boundary F T := by
    intro p
    obtain ⟨_,A,a,b,c⟩ := mem_filter.mp p
    exact e (mem_filter.mpr ⟨h,A,a,b,fun d => c (Subset.trans d sub)⟩)
  simp [mask,e,thin,t]

lemma expose {x y : ℕ} (h : Disjoint U.leaves V.leaves)
    (a : x ∈ U.leaves) (b : y ∈ V.leaves) (p : ({x,y} : Finset ℕ) ∈ F) :
    mask F U x = some x := by
  have v : x ∈ boundary F U := by
    refine mem_filter.mpr ⟨a,{x,y},p,by simp,fun e => ?_⟩
    exact disjoint_left.mp h (e (show y ∈ ({x,y} : Finset ℕ) by simp)) b
  simp [mask,v]

lemma mask_inj {x y : ℕ} (e : mask F T x = some y) : x = y := by
  unfold mask at e
  split at e
  · exact Option.some.inj e
  contradiction

lemma visible_left {r a b : Fin k → ℕ} (d : Disjoint U.leaves V.leaves)
    (v : Visible F (fork U V) r) (choose : ∀ i, r i = a i ∨ r i = b i)
    (vb : ∀ i, b i ∈ V.leaves)
    (hit : ∀ A ∈ crossing U V F, ∃ i, A = {a i,b i}) :
    Visible F U a := by
  intro x hx
  obtain ⟨xu,A,ha,xa,out⟩ := mem_filter.mp hx
  have no (i : Fin k) : x ≠ b i := separated d xu (vb i)
  by_cases contained : A ⊆ (fork U V).leaves
  · have cr : A ∈ crossing U V F := by
      refine mem_filter.mpr ⟨ha,contained,ne_empty_iff_nonempty.mpr ⟨x,mem_inter.mpr ⟨xu,xa⟩⟩,?_⟩
      obtain ⟨y,ya,yu⟩ := not_subset.mp out
      have inside := contained ya
      rw [fork_leaves] at inside
      exact ne_empty_iff_nonempty.mpr ⟨y,mem_inter.mpr ⟨(mem_union.mp inside).resolve_left yu,ya⟩⟩
    obtain ⟨i,rfl⟩ := hit _ cr
    exact ⟨i,((mem_insert.mp xa).resolve_right (fun e => no i (mem_singleton.mp e))).symm⟩
  obtain ⟨i,hi⟩ := v x (mem_filter.mpr ⟨by rw [fork_leaves];exact mem_union_left _ xu,
    A,ha,xa,contained⟩)
  exact ⟨i,((choose i).resolve_right (fun e => no i (hi.symm.trans e))).symm.trans hi⟩

lemma crossing_bound {a b : Fin k → ℕ}
    (hit : ∀ A ∈ crossing U V F, ∃ i, A = {a i,b i}) :
    (crossing U V F).card ≤ k := by
  have h : crossing U V F ⊆ univ.image (fun i => ({a i,b i} : Finset ℕ)) := by
    intro A ha
    obtain ⟨i,e⟩ := hit A ha
    exact mem_image.mpr ⟨i,mem_univ _,e.symm⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp))

lemma pack {z r : Fin k → ℕ} {q : Marks k}
    (ht : T.labels.Nodup) (hp : OnlyPairs F) (p : table F m z T r)
    (vis : Visible F T r) (win : ∀ i, z i ∈ T.leaves → r i = z i)
    (mark : ∀ i, q i ↔ z i ∈ T.leaves) :
    compact F m T q (fun i => mask F T (r i)) := by
  induction T generalizing r q with
  | tip x =>
    refine ⟨visible_size vis,fun i => ?_⟩
    exact congrArg (mask F _) (p i)
  | fork U V l w =>
    obtain ⟨hu,hv,d⟩ := Tree.nodup.mp ht
    obtain ⟨a,b,ta,tb,choose,hit⟩ := p
    have ia := Proof.table_states U hu F hp m k z a ta
    have ib := Proof.table_states V hv F hp m k z b tb
    have plain : ∀ A ∈ crossing U V F, ∃ i, A = {a i,b i} := by
      intro A h
      obtain ⟨i,e,_⟩ := hit _ h
      exact ⟨i,e⟩
    have va := visible_left d vis choose ib plain
    have vb : Visible F V b := by
      refine visible_left d.symm (r := r) ?_ (fun i => (choose i).symm) ia ?_
      · simpa [Visible,boundary,fork_leaves,union_comm] using vis
      intro A h
      obtain ⟨f,c,t,u⟩ := mem_filter.mp h
      have cross : A ∈ crossing U V F :=
        mem_filter.mpr ⟨f,by simpa only [fork_leaves,union_comm] using c,u,t⟩
      obtain ⟨i,e⟩ := plain A cross
      exact ⟨i,e.trans (pair_comm ..)⟩
    let pick (i : Fin k) := decide (r i = a i)
    have su : U.leaves ⊆ (fork U V).leaves := by rw [fork_leaves];exact subset_union_left
    have sv : V.leaves ⊆ (fork U V).leaves := by rw [fork_leaves];exact subset_union_right
    have pa (i : Fin k) : pick i = true ↔ r i = a i := decide_eq_true_iff
    have pb (i : Fin k) : pick i = false ↔ r i = b i := by
      constructor
      · exact fun h => (choose i).resolve_left (fun e => Bool.noConfusion (h.symm.trans ((pa i).mpr e)))
      intro h
      apply decide_eq_false
      exact fun e => separated d (ia i) (ib i) (e.symm.trans h)
    have wa (i : Fin k) (h : z i ∈ U.leaves) : r i = a i :=
      (choose i).resolve_right (fun e => separated d h (ib i) ((win i (su h)).symm.trans e))
    have wb (i : Fin k) (h : z i ∈ V.leaves) : r i = b i :=
      (choose i).resolve_left (fun e => separated d (ia i) h (e.symm.trans (win i (sv h))))
    refine ⟨visible_size vis,crossing_bound plain,pick,_,_,
      l hu ta va (fun i u => (wa i u).symm.trans (win i (su u))) ?_,
      w hv tb vb (fun i u => (wb i u).symm.trans (win i (sv u))) ?_,?_,?_⟩
    · intro i
      rw [mark,pa]
      exact ⟨fun h => by rw [← win i h.1,h.2];exact ia i,fun h => ⟨su h,wa i h⟩⟩
    · intro i
      rw [mark,pb]
      exact ⟨fun h => by rw [← win i h.1,h.2];exact ib i,fun h => ⟨sv h,wb i h⟩⟩
    · intro i
      dsimp only
      split
      · next e => rw [(pa i).mp e,thin_mask (ia i) su]
      · next e => rw [(pb i).mp (by simpa using e),thin_mask (ib i) sv]
    intro A h
    obtain ⟨i,rfl,c⟩ := hit A h
    have f := (mem_filter.mp h).1
    exact ⟨i,a i,b i,expose d (ia i) (ib i) f,
      expose d.symm (ib i) (ia i) (by rw [pair_comm];exact f),rfl,
      fun t => (mark i).mpr ((mem_filter.mp h).2.1 (c t))⟩

lemma unpack {q : Marks k} {s : Names k} (ht : T.labels.Nodup) (hp : OnlyPairs F)
    (p : compact F m T q s) :
    ∃ r : Fin k → ℕ, (∀ i, s i = mask F T (r i)) ∧
      ∀ z : Fin k → ℕ, (∀ i, q i → z i = r i) → table F m z T r := by
  induction T generalizing q s with
  | tip x => exact ⟨fun _ => x,p.2,fun _ _ _ => rfl⟩
  | fork U V l w =>
    obtain ⟨hu,hv,_⟩ := Tree.nodup.mp ht
    obtain ⟨_,_,d,u,v,pu,pv,mv,hits⟩ := p
    obtain ⟨a,ca,ta⟩ := l hu pu
    obtain ⟨b,cb,tb⟩ := w hv pv
    have ia := Proof.table_states U hu F hp m k a a (ta a (fun _ _ => rfl))
    have ib := Proof.table_states V hv F hp m k b b (tb b (fun _ _ => rfl))
    let r (i : Fin k) := if d i then a i else b i
    refine ⟨r,?_,?_⟩
    · intro i
      rw [mv i,ca i,cb i]
      unfold r
      split
      · exact thin_mask (ia i) (by rw [fork_leaves];exact subset_union_left)
      exact thin_mask (ib i) (by rw [fork_leaves];exact subset_union_right)
    intro z hz
    refine ⟨a,b,ta z ?_,tb z ?_,?_,?_⟩
    · rintro i ⟨h,t⟩
      simpa [r,t] using hz i h
    · rintro i ⟨h,t⟩
      simpa [r,t] using hz i h
    · intro i
      unfold r
      split <;> simp
    intro A h
    obtain ⟨i,x,y,ex,ey,rfl,alive⟩ := hits A h
    have xa : a i = x := mask_inj ((ca i).symm.trans ex)
    have yb : b i = y := mask_inj ((cb i).symm.trans ey)
    refine ⟨i,by rw [xa,yb],fun he => ?_⟩
    rw [hz i (alive he)]
    unfold r
    split <;> simp [xa,yb]

end Pairs

/-- `thm:compact` The boundary table characterizes mixed pair requests at every budget. -/
theorem Proof.boundary_table (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A) (hp : ∀ A ∈ F, A.card = 2)
    (m : Finset ℕ → Bool) (k : ℕ) :
    Requests T F id m k ↔ ∃ s : Pairs.Names k, Pairs.compact F m T (fun _ => True) s := by
  rw [Proof.table T ht F hf hp m k]
  constructor
  · rintro ⟨z,valid,p⟩
    refine ⟨_,Pairs.pack ht hp p ?_ (fun _ _ => rfl) (fun i => iff_of_true trivial (valid i))⟩
    intro x h
    obtain ⟨_,A,ha,_,no⟩ := mem_filter.mp h
    exact (no (hf A ha).2).elim
  rintro ⟨s,h⟩
  obtain ⟨r,_,p⟩ := Pairs.unpack ht hp h
  have valid := p r (fun _ _ => rfl)
  exact ⟨r,Proof.table_states T ht F hp m k r r valid,valid⟩

/-- `lem:permute` A common permutation of names and survival flags preserves acceptance. -/
theorem Proof.permute (T : Tree) (F : Finset (Finset ℕ)) (m : Finset ℕ → Bool)
    (k : ℕ) (q : Pairs.Marks k) (s : Pairs.Names k) (e : Equiv.Perm (Fin k))
    (h : Pairs.compact F m T q s) :
    Pairs.compact F m T (fun i => q (e i)) (fun i => s (e i)) := by
  induction T generalizing q s with
  | tip x => exact ⟨h.1,fun i => h.2 (e i)⟩
  | fork U V l r =>
    obtain ⟨a,b,d,u,v,hu,hv,w,x⟩ := h
    refine ⟨a,b,fun i => d (e i),_,_,l _ _ hu,r _ _ hv,fun i => w (e i),?_⟩
    intro A ha
    obtain ⟨i,p,t,c,f,j,y⟩ := x A ha
    refine ⟨e.symm i,p,t,?_⟩
    simp only [Equiv.apply_symm_apply]
    exact ⟨c,f,j,y⟩

end ExplicitCover
