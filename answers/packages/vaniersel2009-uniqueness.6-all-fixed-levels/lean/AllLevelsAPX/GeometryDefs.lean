module

public import AllLevelsAPX.PacketDefs
public import AllLevelsAPX.TraceDefs

@[expose] public section

noncomputable section
namespace AllLevelsAPX
open Finset
open scoped Classical BigOperators

def inside (g : Graph) (B : Finset ℕ) :=
  g.arcs.toFinset.filter fun e => e.1 ∈ B ∧ e.2 ∈ B

/-- A segment of a subdivision from an internal vertex to the next vertex. -/
def onward (E : Arcs) (p q : ℕ) : Prop :=
  (p,q) ∈ E ∧ (∃ a, (a,p) ∈ E) ∧ ∀ a, (p,a) ∈ E → a = q

def line (E : Arcs) := Relation.ReflTransGen
  (fun p q => onward E p q ∧ ∀ a, (a,q) ∈ E → a = p)

def terminalSegments (E : Arcs) (a b s : ℕ) : Prop :=
  ∃ u v, line E a u ∧ line E b v ∧ onward E u s ∧ onward E v s ∧ u ≠ v

def Subdivides (k : ℕ) (N : Network) (n : ℕ) : Prop :=
  ∀ f, restrictedInjection k n f → realizesFrame k N f →
    ∃ c : Subdivision k N f, terminalSegments (segments k c.seg).toFinset
      (c.p (slotZ k)) (c.p (slotH k)) (c.p (slotX k))

structure Core (N : Network) (B : Finset ℕ) : Prop where
  blob : block N.toGraph B
  outside : ∀ v ∈ N.V, v ∉ B → N.toGraph.indeg v = 1
  upstream : ∀ u v, N.toGraph.rel u v → v ∈ B → u ∈ B

def ClusterMap (k n : ℕ) (f : ℕ → ℕ) (N : Network) :=
  ∀ S, Switching (frame k) S → ∃ R, Switching N R ∧
    ∀ w ∈ (frame k).V, (∃ a < (markerSides k).length, ∃ b < (markerSides k).length, a ≠ b ∧
      reaches S w ((frame k).leaf a) ∧ reaches S w ((frame k).leaf b)) →
      ∃ v ∈ N.V, ∀ i < n, reaches R v (N.leaf i) ↔ reaches S w ((frame k).leaf (f i))

def Rail (N : Network) :=
  Relation.ReflTransGen (fun u v => N.toGraph.rel u v ∧ N.toGraph.indeg v = 1)

def Assignment (k n : ℕ) (f : ℕ → ℕ) :=
  (∀ i < n, f i < (markerSides k).length) ∧
  ∀ j < (markerSides k).length, ∃ i < n, f i = j

/-- A subdivision of the rail with a nonempty fibre over each frame label.
    Switching clusters with at least two frame labels lift to unions of fibres. -/
structure Arrangement (k n : ℕ) (f prio : ℕ → ℕ) (N : Network) where
  port : ℕ → ℕ
  exit : ∀ i < n, ∀ x < n, f i = slotZ k → f x = slotX k → Nonempty (Region N (port i) i x)
  serial : ∀ i < n, ∀ j < n, ∀ x < n, f i = slotZ k → f j = slotZ k → f x = slotX k →
    prio i < prio j → Rail N (port i) (port j) ∧ port i ≠ port j
  enters : ∃ S, Switching N S ∧ ∀ i < n, ∀ x < n, f i = slotZ k → f x = slotX k →
    reaches S (port i) (N.leaf x)
  projects : ClusterMap k n f N

def Expands (k : ℕ) :=
  ∀ n f prio, Assignment k n f →
    ∃ N, Valid N n k ∧ oneBlob N ∧ Nonempty (Arrangement k n f prio N)

def Projects (k : ℕ) :=
  ∀ n N, Valid N n k → Subdivides k N n

/-- A condition on the single, fixed marked graph at level k. -/
def FrameShape (k : ℕ) : Prop :=
  let F := frame k
  Valid F (markerSides k).length k ∧
  ∃ B, Core F B ∧ ∃ p ∈ B, F.toGraph.indeg p = 1 ∧ F.toGraph.rel p (F.leaf (slotZ k)) ∧
    ∃ S, Switching F S ∧ reaches S p (F.leaf (slotX k))

/-- A network on its labelled tips, allowing unary vertices and small blobs. -/
def Pruned (W : Network) (m k : ℕ) :=
  let g := W.toGraph
  g.root ∈ g.V ∧ g.indeg g.root = 0 ∧ (g.outdeg g.root = 1 ∨ g.outdeg g.root = 2) ∧
    (∀ e ∈ g.arcs, e.1 ∈ g.V ∧ e.2 ∈ g.V) ∧
    (∀ v ∈ g.V, g.anc g.root v) ∧
    (∀ v ∈ g.V, ¬Relation.TransGen g.rel v v) ∧ g.arcs.Nodup ∧ levelAtMost g k ∧
    Set.InjOn W.leaf (↑(range m) : Set ℕ) ∧
    (range m).image W.leaf = g.V.filter (fun v => g.outdeg v = 0) ∧
    ∀ v ∈ g.V, v ≠ g.root →
      (g.indeg v = 1 ∧ g.outdeg v ≤ 2) ∨ (g.indeg v = 2 ∧ g.outdeg v = 1)

/-- Positive containment on precisely the frame taxa, before unary suppression. -/
def FrameRigidity (k : ℕ) :=
  ∀ W, Pruned W (markerSides k).length k → realizesFrame k W id →
    ∃ c : Subdivision k W id, terminalSegments (segments k c.seg).toFinset
      (c.p (slotZ k)) (c.p (slotH k)) (c.p (slotX k))

def ancestors (N : Network) (m : ℕ) (f : ℕ → ℕ) :=
  N.V.filter (fun v => ∃ i < m, N.toGraph.anc v (N.leaf (f i)))

def trim (N : Network) (m : ℕ) (f : ℕ → ℕ) : Network :=
  ⟨⟨ancestors N m f,N.root,
    N.arcs.filter (fun e => decide (e.2 ∈ ancestors N m f))⟩,N.leaf ∘ f⟩

def Simple (N : Network) :=
  ∃ B, block N.toGraph B ∧ (∀ C, block N.toGraph C → C ⊆ B) ∧
    ∀ p ∈ B, ∀ q ∉ B, N.toGraph.rel p q → N.toGraph.outdeg q = 0

end AllLevelsAPX
