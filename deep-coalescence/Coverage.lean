import Envelope

namespace HeightProfile.BranchTree

def height : BranchTree α → Nat
  | .leaf _ => 0
  | .fork l r => max l.height r.height + 1

def labels : BranchTree α → List α
  | .leaf x => [x]
  | .fork l r => l.labels ++ r.labels

theorem labels_size (t : BranchTree α) : t.labels.length = t.size := by
  induction t <;> simp_all [labels,size]

/-- Counting internal vertices of one exact height. -/
def width (t : BranchTree α) (h : Nat) : Nat :=
  match t with
  | .leaf _ => 0
  | .fork l r => (if t.height = h then 1 else 0) + l.width h + r.width h

def omitted (p : α → Bool) : BranchTree α → Nat
  | .leaf x => if p x then 0 else 1
  | .fork l r => omitted p l + omitted p r

def intact (p : α → Bool) (t : BranchTree α) : Nat :=
  match t with
  | .leaf _ => 0
  | .fork l r => (if omitted p t = 0 then 1 else 0) + intact p l + intact p r

def intactAt (p : α → Bool) (t : BranchTree α) (h : Nat) : Nat :=
  match t with
  | .leaf _ => 0
  | .fork l r => (if t.height = h ∧ omitted p t = 0 then 1 else 0) +
                    intactAt p l h + intactAt p r h

theorem width_above (t : BranchTree α) (h : Nat) (hh : t.height < h) :
    t.width h = 0 := by
  induction t with
  | leaf => rfl
  | fork l r hl hr =>
    have hh' := hh
    simp only [height] at hh'
    rw [width, if_neg (by omega), hl (by omega), hr (by omega)]

theorem width_root (t : BranchTree α) (h : 0 < t.height) : 1 ≤ t.width t.height := by
  cases t with
  | leaf => simp [height] at h
  | fork l r => simp only [width,if_true]; omega

theorem width_positive (t : BranchTree α) (h : Nat) (lo : 0<h) (hi : h ≤ t.height) :
    0 < t.width h := by
  induction t with
  | leaf => simp [height] at hi; omega
  | fork l r hl hr =>
    have hh := hi
    simp only [height] at hh
    rw [width]
    split
    · omega
    · rename_i e
      simp only [height] at e
      by_cases a : h ≤ l.height
      · have := hl a; omega
      · have := hr (by omega); omega

theorem width_down (t : BranchTree α) (h : Nat) (hh : 0<h) :
    t.width (h+1) ≤ t.width h := by
  induction t with
  | leaf => exact Nat.le_refl _
  | fork l r hl hr =>
    by_cases e : (fork l r).height = h+1
    · have e' := e
      simp only [height] at e'
      have wl := l.width_above (h+1) (by omega)
      have wr := r.width_above (h+1) (by omega)
      have wp := (fork l r).width_positive h hh (by omega)
      rw [width,if_pos e,wl,wr]; omega
    · rw [width,if_neg e,width]; split <;> omega

theorem width_at_most_cherries (t : BranchTree α) (i : Nat) :
    t.width (i+1) ≤ t.width 1 := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans (t.width_down (i+1) (by omega)) ih

theorem cherries_disjoint (t : BranchTree α) : 2*t.width 1 ≤ t.size := by
  induction t with
  | leaf => simp [width,size]
  | fork l r hl hr =>
    by_cases e : (fork l r).height = 1
    · have eq := e
      simp only [height] at eq
      have hL := l.width_above 1 (by omega)
      have hR := r.width_above 1 (by omega)
      have pl := l.size_pos
      have pr := r.size_pos
      rw [width, if_pos e, hL,hR,size]; omega
    · rw [width,if_neg e,size]; omega

/-- At each height, an omitted leaf can break at most one gene clade. -/
theorem layer_loss (t : BranchTree α) (p : α → Bool) (h : Nat) :
    t.width h ≤ intactAt p t h + omitted p t := by
  induction t with
  | leaf x => simp [width,intactAt]
  | fork l r hl hr =>
    by_cases e : (fork l r).height = h
    · have e' := e
      simp only [height] at e'
      have a := l.width_above h (by omega)
      have b := r.width_above h (by omega)
      rw [width, if_pos e, a, b, intactAt]
      split <;> omega
    · simp only [width,intactAt,if_neg e,e,false_and,if_false,omitted] at *; omega

private theorem count_height (a H : Nat) (ha : 0<a) (hH : a ≤ H):
    total (fun i => if a=i+1 then 1 else 0) H = 1 := by
  have before : ∀ j, j<a → total (fun i => if a=i+1 then 1 else 0) j = 0 := by
    intro j
    induction j with
    | zero => simp [total]
    | succ j ih =>
      intro hj
      have hp := ih (by omega)
      change total _ j + (if a=j+1 then 1 else 0) = 0
      rw [hp,if_neg (by omega)]
  induction H with
  | zero => omega
  | succ H ih =>
    by_cases e : a=H+1
    · have hp := before H (by omega)
      simp only [total,if_pos e,hp]
    · have hp := ih (by omega)
      simp only [total,if_neg e,hp]

private theorem zero_total (H : Nat) : total (fun _ => 0) H = 0 := by
  induction H <;> simp_all [total]

theorem intact_sum (t : BranchTree α) (p : α → Bool) (H : Nat) (hH : t.height ≤ H) :
    total (fun i => intactAt p t (i+1)) H = intact p t := by
  induction t with
  | leaf => exact zero_total H
  | fork l r hl hr =>
    have hh := hH
    simp only [height] at hh
    have a := hl (by omega)
    have b := hr (by omega)
    rw [intact]
    simp only [intactAt,total_add,a,b]
    by_cases yes : omitted p (fork l r) = 0
    · simp only [yes,and_true,if_true]
      rw [count_height _ H (by simp [height]) hH]
    · simp only [yes,and_false,if_false,zero_total]

theorem width_sum (t : BranchTree α) (H : Nat) (hH : t.height ≤ H) :
    total (fun i => t.width (i+1)) H + 1 = t.size := by
  induction t with
  | leaf => simp only [width,size,zero_total]
  | fork l r hl hr =>
    have hh := hH
    simp only [height] at hh
    have a := hl (by omega)
    have b := hr (by omega)
    simp only [width,total_add,size]
    rw [count_height _ H (by simp [height]) hH]; omega

private theorem sum_append_one (xs : List Nat) (k : Nat) : (xs ++ [k]).sum = xs.sum+k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem sum_ofFn (f : Nat → Nat) (H : Nat) :
    ((List.range H).map f).sum = total f H := by
  induction H with
  | zero => rfl
  | succ H ih => simp [List.range_succ, sum_append_one, ih,total]

def widths (t : BranchTree α) := (List.range t.height).map (fun i => t.width (i+1))

theorem widths_mass (t : BranchTree α) : t.widths.sum + 1 = t.size := by
  rw [widths,sum_ofFn]; exact t.width_sum _ (by omega)

theorem loss_le_intact (t : BranchTree α) (p : α → Bool) :
    loss t.widths (omitted p t) ≤ intact p t := by
  unfold loss widths
  rw [List.map_map,sum_ofFn, ← intact_sum t p t.height (by omega)]
  apply total_le
  intro i _
  have h := layer_loss t p (i+1)
  change t.width (i+1) - omitted p t ≤ intactAt p t (i+1)
  omega

theorem widths_capped (g : BranchTree α) : ∀ k ∈ g.widths, k ≤ g.width 1 := by
  intro k hk
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
  exact g.width_at_most_cherries i

theorem gene_tent (g : BranchTree α) (s : Nat) (hs : s ≤ g.size) :
    min (s-1) (g.size-s) ≤ envelope g.widths g.size s := by
  cases eq : g.height with
  | zero => simp [widths,eq,envelope,loss]; exact Nat.min_le_left _ _
  | succ h =>
    let tail := (List.range h).map (fun i => g.width (i+1+1))
    have e : g.widths = g.width 1 :: tail := by
      simp [widths,eq,List.range_succ_eq_map,tail,List.map_map,Function.comp_def]
    rw [e]
    have hm := g.widths_mass
    rw [e,List.sum_cons] at hm
    apply envelope_tent hm g.cherries_disjoint _ hs
    intro k hk
    apply widths_capped g k
    rw [e]; exact List.mem_cons_of_mem _ hk

private theorem countKept (g : BranchTree α) (p : α → Bool) :
    omitted p g + (g.labels.filter p).length = g.size := by
  induction g with
  | leaf a => cases h : p a <;> simp [omitted,labels,size,h]
  | fork l r hl hr => simp only [omitted,labels,List.filter_append,List.length_append,size]; omega

private theorem isolate [DecidableEq α] (a b c : List α) (hn : (a++(b++c)).Nodup) :
    ((a++(b++c)).filter b.contains) = b := by
  have h1 := List.pairwise_append.mp hn
  have h2 := List.pairwise_append.mp h1.2.1
  have left : a.filter b.contains = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx present
    have mem := List.contains_iff_mem.mp present
    exact h1.2.2 x hx x (by simp [mem]) rfl
  have mid : b.filter b.contains = b := List.filter_eq_self.mpr (fun _ h => List.contains_iff_mem.mpr h)
  have right : c.filter b.contains = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx present
    exact h2.2.2 x (List.contains_iff_mem.mp present) x hx rfl
  simp [List.filter_append,left,mid,right]

def extra [DecidableEq α] (g s : BranchTree α) := s.size-1-intact s.labels.contains g

def dc [DecidableEq α] (g s : BranchTree α) := s.score (extra g)

private theorem clade_bound [DecidableEq α] (g s : BranchTree α) (pre post : List α)
    (perm : g.labels.Perm (pre++(s.labels++post))) (valid : g.labels.Nodup) :
    CladeBound (extra g) (envelope g.widths g.size) s := by
  induction s generalizing pre post with
  | leaf => trivial
  | fork l r hl hr =>
    let z := fork l r
    have iso := isolate pre z.labels post (perm.nodup valid)
    have lens := (perm.filter z.labels.contains).length_eq
    rw [iso,z.labels_size] at lens
    have sum := countKept g z.labels.contains
    have om : omitted z.labels.contains g = g.size - z.size := by omega
    have hloss := g.loss_le_intact z.labels.contains
    refine ⟨?_, ?_, ?_⟩
    · change z.size-1-intact z.labels.contains g ≤ z.size-1-loss g.widths (g.size-z.size)
      rw [← om]; exact Nat.sub_le_sub_left hloss _
    · apply hl pre (r.labels++post)
      simpa [labels,List.append_assoc] using perm
    · apply hr (pre++l.labels) post
      simpa [labels,List.append_assoc] using perm

/-- Upper half of the unequal-height-pair formula, for every pair of rooted
binary leaf-labeled trees with a bijective match of taxa. -/
theorem dc_add_penalty_le [DecidableEq α] (g s : BranchTree α) (valid : g.labels.Nodup)
    (perm : g.labels.Perm s.labels) :
    dc g s + penalty g.widths ≤ triangle (g.size-1) := by
  have sizes := perm.length_eq
  rw [labels_size,labels_size] at sizes
  have hb := clade_bound g s [] [] (by simpa using perm) valid
  have hs := score_le (extra g) (envelope g.widths g.size) g.size
      (fun i => Nat.sub_le _ _) (gene_tent g) s (by omega) hb
  rw [← sizes] at hs
  have positive := g.size_pos
  have ch := g.cherries_disjoint
  have eq := budget_identity g.widths g.size positive g.widths_mass (by
    intro k hk; have := g.widths_capped k hk; omega)
  unfold dc
  omega

end HeightProfile.BranchTree
