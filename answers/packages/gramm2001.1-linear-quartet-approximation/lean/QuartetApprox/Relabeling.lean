module
public import QuartetApprox.AnchorInput
@[expose] public section
namespace QuartetApprox

def expandAnchor (a i : Nat) : Nat := if i<a then i else i+1
def compressAnchor (a x : Nat) : Nat := if x<a then x else x-1

theorem expandAnchor_strictMono (a : Nat) : StrictMono (expandAnchor a) := by
  intro i j hij
  unfold expandAnchor
  split_ifs <;> omega

theorem compress_expand (a i : Nat) : compressAnchor a (expandAnchor a i)=i := by
  unfold expandAnchor compressAnchor
  split_ifs <;> omega

theorem expand_compress (a x : Nat) (hne : x≠a) : expandAnchor a (compressAnchor a x)=x := by
  unfold expandAnchor compressAnchor
  split_ifs <;> omega

theorem expandAnchor_ne (a i : Nat) : expandAnchor a i≠a := by
  unfold expandAnchor
  split_ifs <;> omega

theorem expandAnchor_range (n a i : Nat) (hi : i<n-1) : expandAnchor a i<n := by
  unfold expandAnchor
  split_ifs <;> omega

theorem compressAnchor_range (n a x : Nat) (ha : a<n) (hx : x<n) (hne : x≠a) :
    compressAnchor a x<n-1 := by
  unfold compressAnchor
  split_ifs <;> omega

theorem expand_range (n a : Nat) (ha : a<n) :
    (List.range (n-1)).map (expandAnchor a)=(List.range n).erase a := by
  have hinj := (expandAnchor_strictMono a).injective
  have hnd : ((List.range (n-1)).map (expandAnchor a)).Nodup := List.nodup_range.map hinj
  have hperm : ((List.range (n-1)).map (expandAnchor a)).Perm ((List.range n).erase a) := by
    apply (List.perm_ext_iff_of_nodup hnd (List.nodup_range.erase a)).mpr
    intro x
    rw [List.mem_map,List.Nodup.mem_erase_iff List.nodup_range]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨expandAnchor_ne a i,List.mem_range.mpr (expandAnchor_range n a i (List.mem_range.mp hi))⟩
    · rintro ⟨hne,hxn⟩
      exact ⟨compressAnchor a x,List.mem_range.mpr (compressAnchor_range n a x ha (List.mem_range.mp hxn) hne),
        expand_compress a x hne⟩
  exact hperm.eq_of_pairwise'
    (List.pairwise_lt_range.map (expandAnchor a) (fun _ _ h => (expandAnchor_strictMono a h).le))
    ((List.pairwise_lt_range.sublist (List.erase_sublist)).imp (fun h => Nat.le_of_lt h))

theorem choose_map (k : Nat) (g : Nat → Nat) (xs : List Nat) :
    choose k (xs.map g)=(choose k xs).map (List.map g) := by
  induction k generalizing xs with
  | zero => simp [choose]
  | succ k ih =>
    induction xs with
    | nil => simp [choose]
    | cons x xs ihxs => simp [choose,ih,ihxs,List.map_map,Function.comp_def]

theorem tag_relabel (g : Nat → Nat) (injective : Function.Injective g) (t : Tree Nat) (tri : List Nat) :
    tag (substitute (fun y => .tip (g y)) t) (tri.map g)=tag t tri := by
  have hroot (a b c : Nat) :
      rootTag (substitute (fun y => .tip (g y)) t) (g a) (g b) (g c)=rootTag t a b c := by
    apply rootTag_relabel
    intro y _ z _
    exact injective.eq_iff
  cases tri with
  | nil => rfl
  | cons a tri =>
    cases tri with
    | nil => rfl
    | cons b tri =>
      cases tri with
      | nil => rfl
      | cons c tri =>
        cases tri with
        | nil => exact hroot a b c
        | cons d tri =>
          cases tri with
          | nil => simp only [List.map_cons,List.map_nil,tag,quartetTag,hroot]
          | cons e tri => rfl

def scoreOn (arity : Nat) (xs : List Nat) (data : Profile) (t : Tree Nat) : Nat :=
  ((choose arity xs).filter (fun q => tag t q != data q)).length

theorem scoreOn_relabel (arity : Nat) (xs : List Nat) (g : Nat → Nat)
    (injective : Function.Injective g) (data : Profile) (t : Tree Nat) :
    scoreOn arity (xs.map g) data (substitute (fun y => .tip (g y)) t)=
      scoreOn arity xs (fun q => data (q.map g)) t := by
  simp only [scoreOn,choose_map,List.filter_map,List.length_map,Function.comp_def,tag_relabel g injective]

theorem erase_sorted_insert (a : Nat) (tri : List Nat) (sorted : tri.Pairwise (·≤·)) :
    ((a::tri).mergeSort (·≤·)).erase a=tri := by
  have hp : (((a::tri).mergeSort (·≤·)).erase a).Perm tri := by
    simpa using (List.mergeSort_perm (a::tri) (·≤·)).erase a
  exact hp.eq_of_pairwise'
    ((List.pairwise_mergeSort' (·≤·) _).sublist List.erase_sublist) sorted

theorem substitute_congr_on_labels {α β} (t : Tree α) (f g : α → Tree β)
    (h : ∀ x∈labels t, f x=g x) : substitute f t=substitute g t := by
  induction t with
  | tip x => exact h x (by simp [labels])
  | fork l r hl hr =>
    simp only [substitute]
    rw [hl (fun x hx => h x (List.mem_append_left _ hx)),
      hr (fun x hx => h x (List.mem_append_right _ hx))]

theorem expand_compress_tree (a : Nat) (T : Tree Nat) (fresh : a∉labels T) :
    substitute (fun x => .tip (expandAnchor a x))
      (substitute (fun x => .tip (compressAnchor a x)) T)=T := by
  rw [substitute_assoc]
  calc
    _ = substitute Tree.tip T := by
      apply substitute_congr_on_labels
      intro x hx
      simp only [substitute]
      rw [expand_compress a x (fun h => fresh (h ▸ hx))]
    _ = _ := substitute_tip T

theorem remaining_labels (n a : Nat) (ha : a<n) (T : Tree Nat)
    (valid : onLabels n (.fork (.tip a) T)) :
    (labels T).Perm ((List.range n).erase a) := by
  have hp : (a::labels T).Perm (List.range n) := valid
  exact (hp.trans (List.perm_cons_erase (List.mem_range.mpr ha))).cons_inv

theorem expanded_tree_valid (n a : Nat) (ha : a<n) (T : Tree Nat) (valid : onLabels (n-1) T) :
    onLabels n (.fork (.tip a) (substitute (fun x => .tip (expandAnchor a x)) T)) := by
  have hp : (labels (substitute (fun x => .tip (expandAnchor a x)) T)).Perm ((List.range n).erase a) := by
    simpa only [labels_substitute,labels,← List.map_eq_flatMap,expand_range n a ha] using valid.map (expandAnchor a)
  exact (hp.cons a).trans (List.perm_cons_erase (List.mem_range.mpr ha)).symm

theorem compressed_tree_valid (n a : Nat) (ha : a<n) (T : Tree Nat)
    (valid : onLabels n (.fork (.tip a) T)) :
    onLabels (n-1) (substitute (fun x => .tip (compressAnchor a x)) T) := by
  have hp := (remaining_labels n a ha T valid).map (compressAnchor a)
  simpa [onLabels,labels_substitute,labels,← List.map_eq_flatMap,← expand_range n a ha,
    List.map_map,Function.comp_def,compress_expand] using hp

theorem scoreOn_compress (arity n a : Nat) (ha : a<n) (T : Tree Nat)
    (valid : onLabels n (.fork (.tip a) T)) (data : Profile) :
    scoreOn arity ((List.range n).erase a) data T=
      score arity (n-1) (fun tri => data (tri.map (expandAnchor a)))
        (substitute (fun x => .tip (compressAnchor a x)) T) := by
  have fresh : a∉labels T := (List.nodup_cons.mp (nodup_onLabels n (.fork (.tip a) T) valid)).1
  have hs := scoreOn_relabel arity (List.range (n-1)) (expandAnchor a)
    (expandAnchor_strictMono a).injective data (substitute (fun x => .tip (compressAnchor a x)) T)
  rw [expand_range n a ha,expand_compress_tree a T fresh] at hs
  exact hs

theorem tag_expand_compress (a : Nat) (T : Tree Nat) (fresh : a∉labels T) (tri : List Nat) :
    tag T (tri.map (expandAnchor a))=tag (substitute (fun x => .tip (compressAnchor a x)) T) tri := by
  have h := tag_relabel (expandAnchor a) (expandAnchor_strictMono a).injective
    (substitute (fun x => .tip (compressAnchor a x)) T) tri
  rwa [expand_compress_tree a T fresh] at h

end QuartetApprox
