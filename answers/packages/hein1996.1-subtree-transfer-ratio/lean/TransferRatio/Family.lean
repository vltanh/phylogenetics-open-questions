module
public import TransferRatio.Marks
@[expose] public noncomputable section
namespace TransferRatio
open Finset
open scoped Classical
variable {n x y : ℕ} {t u : Tree} {p q : Forest} {a b c v w : Block}


def Apart (t : Tree) (b c : Block) := ∀ v, InSpan t b v → ¬InSpan t c v
def Clear (t : Tree) (b c : Block) := ∀ v, InSpan t c v → ¬b ⊆ v
def Pair (t u : Tree) (b c : Block) := Disjoint b c ∧ Apart t b c ∧ Apart u b c

def Good (t u : Tree) (p : Forest) :=
  (∀ b ∈ p, b.Nonempty ∧ t.restriction b = u.restriction b) ∧
  ∀ b ∈ p, ∀ c ∈ p, b ≠ c → Pair t u b c

theorem Pair.symm (h : Pair t u b c) : Pair t u c b :=
  ⟨h.1.symm,fun v i j => h.2.1 v j i,fun v i j => h.2.2 v j i⟩

theorem good_insert (h : b ∉ p) :
    Good t u (insert b p) ↔ Good t u p ∧ (b.Nonempty ∧ t.restriction b = u.restriction b) ∧
      ∀ c ∈ p, Pair t u b c := by
  constructor
  · rintro ⟨l,r⟩
    refine ⟨⟨fun _ i => l _ (mem_insert_of_mem i),fun _ i _ j =>
        r _ (mem_insert_of_mem i) _ (mem_insert_of_mem j)⟩,l _ (mem_insert_self _ _),?_⟩
    exact fun c i => r b (mem_insert_self _ _) c (mem_insert_of_mem i) (fun e => h (e ▸ i))
  rintro ⟨⟨l,r⟩,e,g⟩
  constructor
  · intro c j
    rcases mem_insert.mp j with rfl|j
    · exact e
    exact l _ j
  intro c j d k z
  rcases mem_insert.mp j with rfl|o <;> rcases mem_insert.mp k with rfl|w
  · exact (z rfl).elim
  · exact g _ w
  · exact (g _ o).symm
  exact r _ o _ w z

theorem old_good (f : n ∉ t.labels) (s : t.labels = u.labels)
    (h : ∀ c ∈ p, c ⊆ t.labels) :
    Good (t.mark n) (u.mark n) p ↔ Good t u p := by
  have g : n ∉ u.labels := s ▸ f
  have k (c) (i : c ∈ p) : c ⊆ u.labels := s ▸ h _ i
  unfold Good Pair Apart
  apply and_congr
  · apply forall_congr'
    intro b
    apply forall_congr'
    intro i
    rw [restrict_old f (h b i),restrict_old g (k b i)]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro i
  apply forall_congr'
  intro c
  apply forall_congr'
  intro j
  simp only [span_old f (h b i),span_old f (h c j),span_old g (k b i),span_old g (k c j)]

theorem apart_mark (f : n ∉ t.labels) (h : t.leaves.Nodup) (i : b.Nonempty)
    (a : b ⊆ t.labels) (j : c ⊆ t.labels) :
    Apart (t.mark n) (insert n b) c ↔ Apart t b c ∧ Clear t b c := by
  constructor
  · intro z
    have d (v) (x : InSpan t c v) (m : (v ∩ b).Nonempty) : False :=
      z v ((span_new f i a x.1).mpr m) ((span_old f j).mpr x)
    exact ⟨fun v y x => d v x y.2.1,fun v x k => d v x (by rwa [inter_eq_right.mpr k])⟩
  rintro ⟨l,r⟩ v y z
  have x := (span_old f j).mp z
  exact (span_or_cover h x.1 ((span_new f i a x.1).mp y)).elim (fun g => l v g x) (r v x)

theorem pair_mark (f : n ∉ t.labels) (s : t.labels = u.labels)
    (h : t.leaves.Nodup) (k : u.leaves.Nodup) (i : b.Nonempty)
    (a : b ⊆ t.labels) (j : c ⊆ t.labels) :
    Pair (t.mark n) (u.mark n) (insert n b) c ↔ Pair t u b c ∧ Clear t b c ∧ Clear u b c := by
  have z : n ∉ c := fun w => f (j w)
  unfold Pair
  rw [apart_mark f h i a j,apart_mark (s ▸ f) k i (s ▸ a) (s ▸ j),disjoint_insert_left]
  exact ⟨fun v => ⟨⟨v.1.2,v.2.1.1,v.2.2.1⟩,v.2.1.2,v.2.2.2⟩,
         fun v => ⟨⟨z,v.1.1⟩,⟨v.1.2.1,v.2.1⟩,v.1.2.2,v.2.2⟩⟩

theorem family (h : t.onTaxa n) (g : u.onTaxa n) (i : b.Nonempty) (m : b ∉ p)
    (s : (insert b p).biUnion id = t.labels) :
    IsAF (t.mark n) (u.mark n) (insert (insert n b) p) ↔
    IsAF t u (insert b p) ∧ (∀ c ∈ p, Clear t b c) ∧ ∀ c ∈ p, Clear u b c := by
  have d := h.2.trans g.2.symm
  have a : b ⊆ t.labels := by rw [← s];exact fun _ v => mem_biUnion.mpr ⟨_,mem_insert_self _ _,v⟩
  have j (c) (l : c ∈ p) : c ⊆ t.labels := by
    rw [← s]
    exact fun _ v => mem_biUnion.mpr ⟨_,mem_insert_of_mem l,v⟩
  have z : insert n b ∉ p := fun l => h.fresh (j _ l (mem_insert_self _ _))
  have e : (t.mark n).labels = (u.mark n).labels := by simp [d]
  have y : (insert (insert n b) p).biUnion id = (t.mark n).labels := by
    rw [mark_labels,← s,biUnion_insert,biUnion_insert,id_eq,id_eq,insert_union]
  change (_ ∧ _ ∧ Good _ _ _) ↔ (_ ∧ _ ∧ Good _ _ _) ∧ _
  rw [good_insert z,good_insert m,old_good h.fresh d j,agree_new h.fresh d a]
  have o (c) (l : c ∈ p) := pair_mark h.fresh d h.1 g.1 i a (j _ l)
  constructor
  · rintro ⟨_,_,v,⟨_,x⟩,r⟩
    have w (c) (l : c ∈ p) := (o _ l).mp (r c l)
    exact ⟨⟨d,s,v,⟨i,x⟩,fun c l => (w c l).1⟩,fun c l => (w c l).2.1,fun c l => (w c l).2.2⟩
  rintro ⟨⟨_,_,v,⟨_,x⟩,r⟩,l,k⟩
  exact ⟨e,y,v,⟨insert_nonempty _ _,x⟩,fun c w => (o c w).mpr ⟨r c w,l c w,k c w⟩⟩

end TransferRatio
