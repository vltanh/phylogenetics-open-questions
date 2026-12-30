import Coverage

/-! Path representatives and an attaining caterpillar for every labeled gene
tree.  An entry of length zero holds an unused tip of the gene tree. -/
namespace HeightProfile.BranchTree

abbrev Entry (α : Type) := α × Nat
structure Pack (α : Type) where
  lead : Entry α
  rest : List (Entry α)

def Pack.entries (p : Pack α) := p.lead :: p.rest

def Pack.extend (p q : Pack α) : Pack α :=
  ⟨(p.lead.1,p.lead.2+1), p.rest ++ q.entries⟩

def packing : BranchTree α → Pack α
  | .leaf x => ⟨(x,0),[]⟩
  | .fork l r => if r.height ≤ l.height then l.packing.extend r.packing
                 else r.packing.extend l.packing

theorem lead_height (g : BranchTree α) : g.packing.lead.2 = g.height := by
  induction g with
  | leaf => rfl
  | fork l r hl hr =>
    simp only [packing,height]
    split <;> simp only [Pack.extend,hl,hr] <;> omega

theorem Pack.extend_labels (p q : Pack α) :
    ((p.extend q).entries.map Prod.fst) = (p.entries.map Prod.fst) ++ (q.entries.map Prod.fst) := by
  simp [extend,entries]

theorem pack_labels (g : BranchTree α) : (g.packing.entries.map Prod.fst).Perm g.labels := by
  induction g with
  | leaf => exact .refl _
  | fork l r hl hr =>
    rw [packing, labels]
    split
    · rw [Pack.extend_labels]; exact hl.append hr
    · rw [Pack.extend_labels]; exact (hr.append hl).trans List.perm_append_comm

private theorem lead_mem (g : BranchTree α) : g.packing.lead.1 ∈ g.labels := by
  apply (pack_labels g).mem_iff.mp
  simp [Pack.entries]

private theorem all_kept (g : BranchTree α) (p : α → Bool) (h : omitted p g=0) :
    ∀ a ∈ g.labels, p a = true := by
  induction g with
  | leaf x =>
    intro a ha
    simp [labels] at ha
    subst a; cases h' : p x <;> simp_all [omitted]
  | fork l r hl hr =>
    simp only [omitted] at h
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hl (by omega) a ha
    · exact hr (by omega) a ha

def qualifies (p : α → Bool) (h : Nat) (e : Entry α) := decide (h ≤ e.2) && p e.1

private theorem count_extend (p q : Pack α) (keep : α → Bool) (h : Nat) :
    (p.extend q).entries.countP (qualifies keep h) =
    p.entries.countP (qualifies keep h) + q.entries.countP (qualifies keep h) +
    (if h=p.lead.2+1 ∧ keep p.lead.1 = true then 1 else 0) := by
  simp only [Pack.entries,Pack.extend,List.countP_cons,List.countP_append,qualifies,
    Bool.and_eq_true,decide_eq_true_eq]
  cases hh : keep p.lead.1 <;> simp only [hh, Bool.false_eq_true, and_false, and_true, if_false] <;> (repeat' split) <;> omega

theorem intact_tracks (g : BranchTree α) (p : α → Bool) (h : Nat) :
    intactAt p g h ≤ g.packing.entries.countP (qualifies p h) := by
  induction g with
  | leaf => simp [intactAt]
  | fork l r hl hr =>
    have al := all_kept (fork l r) p
    have ml : l.packing.lead.1 ∈ (fork l r).labels := List.mem_append_left _ (lead_mem l)
    have mr : r.packing.lead.1 ∈ (fork l r).labels := List.mem_append_right _ (lead_mem r)
    rw [packing,intactAt]
    by_cases e : r.height ≤ l.height
    · rw [if_pos e,count_extend,lead_height]
      have eq : (fork l r).height = l.height+1 := by simp [height,Nat.max_eq_left e]
      rw [eq]
      by_cases z : omitted p (fork l r)=0
      · have lbl := al z _ ml
        simp only [z,lbl,and_true]
        split <;> split <;> omega
      · simp only [z,and_false,if_false]; split <;> omega
    · rw [if_neg e,count_extend,lead_height]
      have eq : (fork l r).height = r.height+1 := by simp [height,Nat.max_eq_right (by omega : l.height ≤ r.height)]
      rw [eq]
      by_cases z : omitted p (fork l r)=0
      · have lbl := al z _ mr
        simp only [z,lbl,and_true]
        split <;> split <;> omega
      · simp only [z,and_false,if_false]; split <;> omega

def reaches (h : Nat) (e : Entry α) := decide (h ≤ e.2)

theorem track_width (g : BranchTree α) (h : Nat) (hp : 0<h) :
    g.packing.entries.countP (reaches h) = g.width h := by
  have same : qualifies (fun _ : α => true) h = reaches h := by funext e; simp [qualifies,reaches]
  induction g with
  | leaf => simp [packing,Pack.entries,reaches,width,Nat.not_le.mpr hp]
  | fork l r hl hr =>
    rw [packing,width,← same]
    split
    · rename_i e
      rw [count_extend,same,hl,hr,lead_height]
      have eq : (fork l r).height = l.height+1 := by simp [height,Nat.max_eq_left e]
      rw [eq]; simp only [and_true]; split <;> split <;> omega
    · rename_i e
      rw [count_extend,same,hl,hr,lead_height]
      have eq : (fork l r).height = r.height+1 := by simp [height,Nat.max_eq_right (by omega : l.height ≤ r.height)]
      rw [eq]; simp only [and_true]; split <;> split <;> omega

def before (x y : Entry α) := decide (y.2 ≤ x.2)
def ordered (g : BranchTree α) := g.packing.entries.mergeSort before

theorem ordered_perm (g : BranchTree α) : g.ordered.Perm g.packing.entries := List.mergeSort_perm .. 

theorem ordered_sorted (g : BranchTree α) : g.ordered.Pairwise (fun a b => b.2 ≤ a.2) := by
  have h := List.sorted_mergeSort (le := @before α)
      (by intro a b c hab hbc; simp [before] at *; omega)
      (by intro a b; simp [before]; omega) g.packing.entries
  simpa [ordered,before] using h

private theorem tail_count (pre post : List (Entry α)) (h : Nat)
    (sorted : (pre++post).Pairwise (fun a b => b.2 ≤ a.2)) :
    post.countP (reaches h) = (pre++post).countP (reaches h) - pre.length := by
  induction pre with
  | nil => simp
  | cons x pre ih =>
    have sd := List.pairwise_cons.mp sorted
    have eq := ih sd.2
    by_cases e : h ≤ x.2
    · simp [List.countP_cons,reaches,e] at *; omega
    · have zero : (pre++post).countP (reaches h) = 0 := by
        apply List.countP_eq_zero.mpr
        intro a mem
        have := sd.1 a mem
        simp [reaches]; omega
      simp only [List.cons_append,List.countP_cons,List.length_cons]
      have nx : reaches h x = false := by simp [reaches,e]
      rw [nx,if_neg (by decide)]
      rw [zero] at eq ⊢
      omega

private theorem kept_count [DecidableEq α] (pre post : List (Entry α)) (h : Nat)
    (valid : ((pre++post).map Prod.fst).Nodup) :
    (pre++post).countP (qualifies (post.map Prod.fst).contains h) = post.countP (reaches h) := by
  let keep := (post.map Prod.fst).contains
  rw [List.map_append] at valid
  have hd := List.pairwise_append.mp valid
  have zero : pre.countP (qualifies keep h) = 0 := by
    apply List.countP_eq_zero.mpr
    intro e mem hm
    have ke : keep e.1 = true := by
      cases h : keep e.1 <;> simp_all [qualifies]
    have inp := List.contains_iff_mem.mp ke
    exact hd.2.2 e.1 (List.mem_map.mpr ⟨e,mem,rfl⟩) e.1 inp rfl
  have self : post.countP (qualifies keep h) = post.countP (reaches h) := by
    apply List.countP_congr
    intro e he
    have hmem : keep e.1=true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)
    simp [qualifies,reaches,hmem]
  change (pre++post).countP (qualifies keep h) = _
  rw [List.countP_append,zero,self,Nat.zero_add]

theorem suffix_intact [DecidableEq α] (g : BranchTree α) (pre post : List (Entry α))
    (eq : g.ordered = pre++post) (valid : g.labels.Nodup) :
    intact (post.map Prod.fst).contains g ≤ loss g.widths pre.length := by
  have perm := ordered_perm g
  rw [eq] at perm
  have nd := ((perm.map Prod.fst).trans (pack_labels g)).symm.nodup valid
  have sorted := ordered_sorted g
  rw [eq] at sorted
  rw [← intact_sum g _ g.height (by omega)]
  unfold loss widths
  rw [List.map_map,sum_ofFn]
  apply total_le
  intro i _
  change intactAt _ g (i+1) ≤ g.width (i+1)-pre.length
  have hi := intact_tracks g (post.map Prod.fst).contains (i+1)
  rw [← perm.countP_eq, kept_count pre post _ nd, tail_count pre post _ sorted,
      perm.countP_eq, track_width g _ (by omega)] at hi
  exact hi

/-- Caterpillar with the given sequence of tips, starting at the root. -/
def caterpillar (x : α) : List α → BranchTree α
  | [] => .leaf x
  | y :: ys => .fork (.leaf x) (caterpillar y ys)

theorem cat_labels (x : α) (xs : List α) : (caterpillar x xs).labels = x::xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp [caterpillar,labels,ih]

private theorem suffix_score [DecidableEq α] (g : BranchTree α) (valid : g.labels.Nodup)
    (pre : List (Entry α)) (x : Entry α) (xs : List (Entry α)) (eq : g.ordered = pre++(x::xs)) :
    dc g (caterpillar x.1 (xs.map Prod.fst)) ≥
      capSum (envelope g.widths g.size) (xs.length+1) := by
  induction xs generalizing pre x with
  | nil =>
    simp only [List.map_nil,List.length_nil,Nat.zero_add,caterpillar,dc,score,capSum,total,envelope,
      Nat.sub_self,Nat.zero_sub]
    exact Nat.le_refl _
  | cons y ys ih =>
    have e' : g.ordered = (pre++[x])++(y::ys) := by simpa [List.append_assoc] using eq
    have htail := ih (pre++[x]) y e'
    let species := caterpillar x.1 ((y::ys).map Prod.fst)
    have labs : species.labels = ((x::y::ys).map Prod.fst) := cat_labels ..
    have sz := species.labels_size
    rw [labs,List.length_map] at sz
    have all := ((ordered_perm g).map Prod.fst).trans (pack_labels g)
    have lens := all.length_eq
    rw [eq,List.length_map,List.length_append,labels_size] at lens
    have bound := suffix_intact g pre (x::y::ys) eq valid
    have he : extra g species ≥ envelope g.widths g.size species.size := by
      unfold extra envelope
      rw [labs]
      have h : g.size-species.size=pre.length := by omega
      rw [h]; omega
    have cardEq : species.size = (y::ys).length+1 := by simpa [Nat.add_comm] using sz.symm
    rw [cardEq] at he
    change capSum (envelope g.widths g.size) (ys.length+1) +
        envelope g.widths g.size (ys.length+1+1) ≤
        0 + dc g (caterpillar y.1 (ys.map Prod.fst)) + extra g species
    exact Nat.le_trans (Nat.add_le_add htail he) (by simp)

theorem diameter_attained [DecidableEq α] (g : BranchTree α) (valid : g.labels.Nodup) :
    ∃ s : BranchTree α, g.labels.Perm s.labels ∧
      dc g s + penalty g.widths = triangle (g.size-1) := by
  have orderlabels := ((ordered_perm g).map Prod.fst).trans (pack_labels g)
  cases eq : g.ordered with
  | nil =>
    have hz := orderlabels.length_eq
    rw [eq, List.map_nil,List.length_nil,labels_size] at hz
    have := g.size_pos; omega
  | cons x xs =>
    let s := caterpillar x.1 (xs.map Prod.fst)
    have hperm : g.labels.Perm s.labels := by
      simpa [s,cat_labels,eq] using orderlabels.symm
    have sz := orderlabels.length_eq
    rw [eq,List.length_map,List.length_cons,labels_size] at sz
    have lower := suffix_score g valid [] x xs (by simpa using eq)
    have upper := dc_add_penalty_le g s valid hperm
    have mass := budget_identity g.widths g.size g.size_pos g.widths_mass (by
      intro k hk; have := g.widths_capped k hk; have := g.cherries_disjoint; have := g.size_pos; omega)
    change capSum _ (xs.length+1) ≤ dc g s at lower
    rw [sz] at lower
    exact ⟨s,hperm,by omega⟩

/-- Both directions of the unrestricted diameter formula, quantified over every
species topology and bijection on the gene tree's leaves. -/
theorem diameter_formula [DecidableEq α] (g : BranchTree α) (valid : g.labels.Nodup) :
    (∀ s, g.labels.Perm s.labels → dc g s + penalty g.widths ≤ triangle (g.size-1)) ∧
    (∃ s, g.labels.Perm s.labels ∧ dc g s + penalty g.widths = triangle (g.size-1)) :=
  ⟨fun s hp => dc_add_penalty_le g s valid hp, diameter_attained g valid⟩

end HeightProfile.BranchTree
