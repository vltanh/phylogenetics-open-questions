module

public import CassThreeTrees.Blocks

@[expose] public section
namespace CassThreeTrees

section

open Finset

variable {G : Digraph} {S : Finset Nat} {r b : Nat} {L : Taxon → Nat}
  {f g : Nat → Nat}

def retics (G : Digraph) (S : Finset Nat) (r : Nat) : Finset Nat :=
  (S.erase r).filter fun v => 1 < (incoming G S v).card

theorem Switching.different (hf : Switching G S r f) (hg : Switching G S r g)
    {v : Nat} (hv : v ∈ S) (ne : v ≠ r) (eq : f v ≠ g v) : v ∈ retics G S r :=
  mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hv⟩,
    one_lt_card.mpr ⟨_,hf.choose v hv ne,_,hg.choose v hv ne,eq⟩⟩

theorem Represents.has_retic (hs : Represents G S r L) : (retics G S r).Nonempty := by
  obtain ⟨f,a,hf,ha,ta⟩ := hs.showCluster 3 (by decide +kernel)
  obtain ⟨g,b,hg,hb,tb⟩ := hs.showCluster 5 (by decide +kernel)
  by_contra hn
  have h (i : Taxon) : Anc g b (L i) ↔ Anc f b (L i) := by
    constructor
    · intro h
      apply h.agree hs hg hb (hs.labels i)
      intro v hv _ lt
      by_contra ne
      exact hn ⟨v,hg.different hf hv ((hs.least b hb).trans_lt lt).ne' ne⟩
    · intro h
      apply h.agree hs hf hb (hs.labels i)
      intro v hv _ lt
      by_contra ne
      exact hn ⟨v,hf.different hg hv ((hs.least b hb).trans_lt lt).ne' ne⟩
  apply not_nested (a := 3) (b := 5) (by decide) (by decide) (by decide)
  rw [show holds 3 = (fun i => Anc f a (L i)) from funext fun i => propext (ta i),
    show holds 5 = (fun i => Anc f b (L i)) from funext fun i => propext ((tb i).trans (h i))]
  simpa only [true_and] using Anc.nested hf a b L (fun _ => True)

theorem fixed_descendants (hs : Represents G S r L) (hb : b ∈ S)
    (last : ∀ v ∈ retics G S r, v ≤ b) (hf : Switching G S r f) (hg : Switching G S r g)
    (i : Taxon) : Anc f b (L i) ↔ Anc g b (L i) := by
  constructor
  · intro h
    apply h.agree hs hf hb (hs.labels i)
    intro v hv _ lt
    by_contra ne
    exact lt.not_ge (last v (hf.different hg hv ((hs.least b hb).trans_lt lt).ne' ne))
  · intro h
    apply h.agree hs hg hb (hs.labels i)
    intro v hv _ lt
    by_contra ne
    exact lt.not_ge (last v (hg.different hf hv ((hs.least b hb).trans_lt lt).ne' ne))

theorem bottom_side (hs : Represents G S r L) (hb : b ∈ S)
    (last : ∀ v ∈ retics G S r, v ≤ b) :
    ∃ x : Taxon, ∀ f, Switching G S r f →
      (∀ i, Anc f b (L i) → i = x) ∨ (∀ i, Anc f b (L i)) := by
  obtain ⟨w,hw⟩ := hs.switch
  have ht : TrivialSide (fun i => Anc w b (L i)) := by
    apply small_side
    intro a ha
    obtain ⟨f,v,hf,_,h⟩ := hs.showCluster a ha
    rw [show (fun i => Anc w b (L i)) = (fun i => Anc f b (L i)) from
          funext fun i => propext (fixed_descendants hs hb last hw hf i),
        show holds a = (fun i => Anc f v (L i)) from funext fun i => propext (h i)]
    simpa only [true_and] using Anc.nested hf b v L (fun _ => True)
  rcases ht with ⟨x,hx⟩|ht
  · exact ⟨x,fun _ hf => .inl fun i hi => hx i ((fixed_descendants hs hb last hf hw i).mp hi)⟩
  · exact ⟨0,fun _ hf => .inr fun i => (fixed_descendants hs hb last hw hf i).mp (ht i)⟩

def DiffersAway (S : Finset Nat) (r b : Nat) (f g : Nat → Nat) : Prop :=
  ∃ v ∈ S, v ≠ r ∧ v ≠ b ∧ f v ≠ g v

theorem preserve (hs : Represents G S r L) {x : Taxon}
    (hp : ∀ f, Switching G S r f →
      (∀ i, Anc f b (L i) → i = x) ∨ (∀ i, Anc f b (L i)))
    (hf : Switching G S r f) (hg : Switching G S r g)
    (eq : ¬DiffersAway S r b f g)
    (hb : b ∈ S) {a : Nat} (ha : a ∈ S)
    (nontrivial : ∃ i j, Anc f a (L i) ∧ ¬ Anc f a (L j)) (i : Taxon) (hi : i ≠ x) :
    Anc f a (L i) ↔ Anc g a (L i) := by
  have same : ∀ v ∈ S, a < v → v ≠ b → f v = g v := by
    intro v hv lt ne
    by_contra hn
    exact eq ⟨v,hv,((hs.least a ha).trans_lt lt).ne',ne,hn⟩
  by_cases h : b ≤ a
  · exact ⟨fun h' => h'.agree hs hf ha (hs.labels i)
      (fun v hv _ lt => same v hv lt (h.trans_lt lt).ne'),
      fun h' => h'.agree hs hg ha (hs.labels i)
        (fun v hv _ lt => (same v hv lt (h.trans_lt lt).ne').symm)⟩
  rcases hp f hf with t|t
  · have nof : ¬ Anc f b (L i) := fun h => hi (t i h)
    have nog : ¬ Anc g b (L i) := by
      intro anc
      apply nof
      apply anc.agree hs hg hb (hs.labels i)
      · intro v hv _ lt
        exact (same v hv (by omega) lt.ne').symm
    exact ⟨fun h' => h'.agree hs hf ha (hs.labels i)
      (fun v hv hv' lt => same v hv lt (fun e => nof (e ▸ hv'))),
      fun h' => h'.agree hs hg ha (hs.labels i)
        (fun v hv hv' lt => (same v hv lt (fun e => nog (e ▸ hv'))).symm)⟩
  · obtain ⟨j,k,hj,hk⟩ := nontrivial
    exact False.elim (hk ((hj.order (t j) hf (by omega)).trans (t k)))

structure Visible (G : Digraph) (S : Finset Nat) (r : Nat) (L : Taxon → Nat)
    (x : Taxon) (a : Cluster) (f : Nat → Nat) : Prop where
  bound : a < 256
  switched : Switching G S r f
  vertex : ∃ v ∈ S, (∃ i j, Anc f v (L i) ∧ ¬ Anc f v (L j)) ∧
    ∀ i, holds a i ↔ i ≠ x ∧ Anc f v (L i)

theorem visible (hs : Represents G S r L) {x : Taxon} {a : Cluster}
    (ha : a ∈ restrict wanted (taxa - 2 ^ x.val)) :
    ∃ f, Visible G S r L x a f := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp
    (List.mem_filter.mp (List.mem_eraseDups.mp ha)).1
  obtain ⟨f,v,hf,hv,h⟩ := hs.showCluster m hm
  obtain ⟨lt,⟨i,_,_,hi,_⟩,j,hj⟩ := proper_inputs m hm
  refine ⟨f,lt_of_le_of_lt Nat.and_le_left lt,hf,v,hv,
    ⟨i,j,(h i).mp hi,fun p => hj ((h j).mpr p)⟩,?_⟩
  have guard : ∀ x i : Fin 8,
      (taxa - 2 ^ x.val).testBit i.val = decide (i ≠ x) := by decide +kernel
  intro t
  rw [← h]
  simp [holds,Nat.testBit_and,guard,and_comm]

theorem Visible.disagree {x : Taxon} {a c : Cluster}
    (pa : Visible G S r L x a f) (pc : Visible G S r L x c g)
    (hs : Represents G S r L) (hb : b ∈ S)
    (hp : ∀ f, Switching G S r f →
      (∀ i, Anc f b (L i) → i = x) ∨ (∀ i, Anc f b (L i)))
    (hne : compatible a c = false) : DiffersAway S r b f g := by
  by_contra h
  obtain ⟨u,hu,nontrivial,ta⟩ := pa.vertex
  obtain ⟨v,_,_,tc⟩ := pc.vertex
  have ht : holds a = (fun i => i ≠ x ∧ Anc g u (L i)) := by
    funext i
    rw [ta]
    by_cases hi : i = x
    · simp [hi]
    exact propext (and_congr_right fun _ =>
      preserve hs hp pa.switched pc.switched h hb hu nontrivial i hi)
  apply not_nested pa.bound pc.bound hne
  rw [ht,show holds c = (fun i => i ≠ x ∧ Anc g v (L i)) from funext fun i => propext (tc i)]
  exact Anc.nested pc.switched u v L (fun i => i ≠ x)

theorem distinct_switchings (hs : Represents G S r L) (hb : b ∈ S)
    (last : ∀ v ∈ retics G S r, v ≤ b) :
    ∃ f g h, Switching G S r f ∧ Switching G S r g ∧ Switching G S r h ∧
    DiffersAway S r b f g ∧ DiffersAway S r b f h ∧ DiffersAway S r b g h := by
  obtain ⟨x,hx⟩ := bottom_side hs hb last
  have t := leaf_deletion_triple x
  dsimp only at t
  generalize deletionTriple x = v at t
  obtain ⟨a,c,d⟩ := v
  obtain ⟨ha,hc,hd,hac,had,hcd⟩ := t
  obtain ⟨f,fa⟩ := visible hs ha
  obtain ⟨g,gc⟩ := visible hs hc
  obtain ⟨h,hd⟩ := visible hs hd
  exact ⟨f,g,h,fa.switched,gc.switched,hd.switched,fa.disagree gc hs hb hx hac,
    fa.disagree hd hs hb hx had,gc.disagree hd hs hb hx hcd⟩

end

end CassThreeTrees
