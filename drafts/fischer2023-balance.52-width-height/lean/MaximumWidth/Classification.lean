module

public import MaximumWidth.Extremum

@[expose] public section
namespace MaximumWidth

/-- The grafts give the complete leaf accounting at a cut. -/
theorem graft_profile {h : ℕ} {pruned tree : Binary} {grafts : List Binary}
    (rec : Grafted h pruned grafts tree) :
    trim h tree=pruned ∧ width tree h=grafts.length ∧ width pruned h=grafts.length ∧
      leaves tree=shallow h pruned+(grafts.map leaves).sum := by
  induction rec with
  | frontier t => simp [trim,width,shallow]
  | shallow h => simp [trim,width,shallow,leaves]
  | fork a b ha hb =>
    obtain ⟨ta,wa,pa,la⟩ := ha
    obtain ⟨tb,wb,pb,lb⟩ := hb
    simp only [trim,width,leaves,shallow,List.map_append,List.sum_append,List.length_append]
    simp only [ta,tb,wa,wb,pa,pb,la,lb,true_and]
    omega

theorem graft_decomposition (h : ℕ) (t : Binary) : ∃ grafts : List Binary,
    Grafted h (trim h t) grafts t := by
  induction h generalizing t with
  | zero => exact ⟨[t],.frontier t⟩
  | succ h ih =>
    cases t with
    | leaf => exact ⟨[],.shallow h⟩
    | fork a b =>
      obtain ⟨p,hp⟩ := ih a
      obtain ⟨q,hq⟩ := ih b
      exact ⟨p++q,.fork hp hq⟩

theorem maximum_ge_two (n : ℕ) (size : 2≤n) : 2≤maximum n := by
  have cost : levelCost 0 1≤n := by simpa [levelCost,weight_zero] using size
  obtain ⟨t, nt, ht⟩ := (level_feasible n 0 1 Nat.one_pos).mpr ⟨by decide,cost⟩
  have wt : width t 1=2 := ht
  exact wt ▸ (width_le_peak t 1).trans ((binary_maximum n (by omega)).2 t nt)

/-- Every binary maximizer is obtained by grafting at precisely one
    chosen widest level of its pruned, with the displayed leaf budget. -/
theorem maximizing_graft (t : Binary) (n : ℕ) (size : 2≤n) :
    (leaves t=n ∧ peak t=maximum n) ↔
      ∃ (h : ℕ) (pruned : Binary) (grafts : List Binary), 0<h ∧
        Grafted h pruned grafts t ∧ width pruned h=maximum n ∧
        shallow h pruned+(grafts.map leaves).sum=n := by
  constructor
  · rintro ⟨nt,m⟩
    obtain ⟨h,_,w⟩ := peak_attained t
    rw [m] at w
    obtain ⟨gs,step⟩ := graft_decomposition h t
    obtain ⟨_,truth,widthPrefix,budget⟩ := graft_profile step
    have positive : 0<h := by
      by_contra! small
      have hz : h=0 := by omega
      rw [hz,width] at w
      have := maximum_ge_two n size
      omega
    exact ⟨h,trim h t,gs,positive,step,by omega,by omega⟩
  · rintro ⟨h,p,gs,_,step,w,b⟩
    obtain ⟨_,truth,widthPrefix,budget⟩ := graft_profile step
    have nt : leaves t=n := budget.trans b
    have above := (binary_maximum n (by omega)).2 t nt
    have below := width_le_peak t h
    exact ⟨nt,by omega⟩

/-- The graft recipe restricted to one designated depth. -/
theorem maximizing_graft_at (t : Binary) (n h : ℕ) :
    (leaves t=n ∧ width t h=maximum n) ↔
      ∃ (pruned : Binary) (grafts : List Binary), Grafted h pruned grafts t ∧
        width pruned h=maximum n ∧ shallow h pruned+(grafts.map leaves).sum=n := by
  constructor
  · rintro ⟨nt,m⟩
    obtain ⟨gs,step⟩ := graft_decomposition h t
    obtain ⟨_,truth,cut,budget⟩ := graft_profile step
    exact ⟨trim h t,gs,step,by omega,by omega⟩
  · rintro ⟨p,gs,step,w,b⟩
    obtain ⟨_,truth,cut,budget⟩ := graft_profile step
    exact ⟨budget.trans b,by omega⟩

theorem maximum_depths (n j k : ℕ) (hj : 0<j) (target : maximum n=2*j) (size : 2≤n) :
    (∃ t : Binary, leaves t=n ∧ peak t=maximum n ∧ width t (k+1)=2*j) ↔
      Nat.clog 2 j≤k ∧ widthCost j+(k-Nat.clog 2 j)≤n := by
  rw [← feasible_depths n j k hj]
  constructor
  · rintro ⟨t,nt,_,hw⟩
    exact ⟨t,nt,hw⟩
  · rintro ⟨t,nt,hw⟩
    have hi := (binary_maximum n (by omega)).2 t nt
    have lo := width_le_peak t (k+1)
    exact ⟨t,nt,by omega,hw⟩

end MaximumWidth
