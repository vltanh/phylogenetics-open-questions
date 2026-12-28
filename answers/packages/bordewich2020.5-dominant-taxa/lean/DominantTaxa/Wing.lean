module
public import DominantTaxa.Outgroups
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

structure Wing (V W : Nodes) (E : Arcs) (r v : ℕ) : Prop where
  point : v ∈ V
  part : W ⊆ V
  low : W.Nonempty
  high : ∃ a ∈ V, a ≠ v ∧ a ∉ W
  left : r ∉ W
  right : v ∉ W
  pair : ∀ a ∈ V, ∀ b ∈ V, a ≠ v → b ≠ v → (a,b) ∈ E → (a ∈ W ↔ b ∈ W)

theorem get_wing (_m : r ∈ V) (u : v ∈ V) (z : ¬connectedOn E (V.erase v)) :
    ∃ W, Wing V W E r v := by
  rw [connected_iff] at z
  unfold constantOn at z
  push Not at z
  obtain ⟨H,t,a,i,b,j,d⟩ := z
  let W := (V.erase v).filter (fun x => ¬(H x ↔ H r))
  have e (x) : x ∈ W ↔ x ∈ V.erase v ∧ ¬(H x ↔ H r) := mem_filter
  have f : ∃ x ∈ V.erase v, ¬(H x ↔ H r) := by
    by_cases a1 : H a ↔ H r
    · exact ⟨b,j,fun b1 => by rw [a1,b1] at d;simp at d⟩
    exact ⟨a,i,a1⟩
  obtain ⟨x,l,w⟩ := f
  refine ⟨W,u,(filter_subset _ _).trans (erase_subset _ _),⟨x,(e x).mpr ⟨l,w⟩⟩,?_,
    by simp [W],by simp [W],?_⟩
  · by_cases a1 : H a ↔ H r
    · exact ⟨a,(mem_erase.mp i).2,(mem_erase.mp i).1,fun q => ((e a).mp q).2 a1⟩
    have b1 : H b ↔ H r := by
      rcases d with ⟨c,d⟩|⟨c,d⟩ <;> simp [c,d] at a1 ⊢ <;> exact a1
    exact ⟨b,(mem_erase.mp j).2,(mem_erase.mp j).1,fun q => ((e b).mp q).2 b1⟩
  intro a i b j y z m
  have a' := mem_erase.mpr ⟨y,i⟩
  have b' := mem_erase.mpr ⟨z,j⟩
  simp only [e,a',b',true_and,t _ a' _ b' m]

namespace Wing
variable (w : Wing V W E r v)
include w

theorem down (l : a ∈ V) (j : b ∈ W) (e : (a,b) ∈ E) :
    a ∈ insert v W := by
  by_cases u : a = v
  · simp [u]
  exact mem_insert_of_mem ((w.pair _ l _ (w.part j) u (fun z => w.right (z ▸ j)) e).mpr j)

theorem order (p : source V E r) (d : directed E) (j : b ∈ W) : v < b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    obtain ⟨a,l,e,_⟩ := p.2 _ (w.part j) trivial (fun z => w.left (z ▸ j))
    rcases mem_insert.mp (w.down l j e) with rfl|g
    · exact d _ _ e
    exact (ih a (d _ _ e) g).trans (d _ _ e)

theorem up (p : source V E r) (d : directed E) (l : a ∈ V) (j : b ∈ V \ W)
    (e : (a,b) ∈ E) : a ∈ V \ W := by
  refine mem_sdiff.mpr ⟨l,?_⟩
  intro h
  have a1 := w.order p d h
  have b1 := a1.trans (d _ _ e)
  obtain ⟨i,z⟩ := mem_sdiff.mp j
  exact z ((w.pair _ l _ i a1.ne' b1.ne' e).mp h)

theorem upFlow (p : source V E r) (d : directed E) (h : runTo V E s H) :
    runTo (V \ W) E s H := by
  intro b i k m
  obtain ⟨a,l,e,g⟩ := h b (mem_sdiff.mp i).1 k m
  exact ⟨a,w.up p d l i e,e,g⟩

theorem belowFlow (h : runTo V E r H) : runTo (insert v W) E v H := by
  intro b i k m
  have j := (mem_insert.mp i).resolve_left m
  obtain ⟨a,l,e,g⟩ := h b (w.part j) k (fun f => w.left (f ▸ j))
  exact ⟨a,w.down l j e,e,g⟩

theorem outside (d : directed E) (p : runTo V E s H) (l : s ∉ W)
    (j : a ∈ insert v W) (g : H a) : H v := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rcases mem_insert.mp j with rfl|m
    · exact g
    obtain ⟨b,i,e,f⟩ := p _ (w.part m) g (fun f => l (f ▸ m))
    exact ih b (d _ _ e) (w.down i m e) f

theorem smaller : V \ W ⊂ V ∧ insert v W ⊂ V := by
  obtain ⟨x,j⟩ := w.low
  obtain ⟨a,i,e,m⟩ := w.high
  exact ⟨⟨sdiff_subset,fun z => (mem_sdiff.mp (z (w.part j))).2 j⟩,
    insert_subset w.point w.part,fun z => m ((mem_insert.mp (z i)).resolve_left e)⟩

end Wing
end DominantTaxa
