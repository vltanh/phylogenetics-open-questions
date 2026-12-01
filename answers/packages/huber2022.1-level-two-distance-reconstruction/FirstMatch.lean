module
public import SocketExchange
@[expose] public section
namespace LevelTwo
open NetworkDistances
variable {X Y V W I : Type*}

private theorem spectrum_maps {S : SimpleGraph V} {T : SimpleGraph W} (f : S ≃g T)
    (v w : V) : spectrum S v w ⊆ spectrum T (f v) (f w) := by
  intro k hk
  obtain ⟨p,h,rfl⟩ := mem_spectrum.mp hk
  exact mem_spectrum.mpr ⟨p.map f.toHom,h.map f.injective,by simp⟩

theorem spectrum_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (x y : V) :
    spectrum G x y = spectrum H (e x) (e y) := by
  exact Set.Subset.antisymm (spectrum_maps e x y) (by simpa using spectrum_maps e.symm (e x) (e y))

structure Survey (X Y : Type*) where
  inner : End → X → X → ℕ
  cross : End → X → Y → ℕ

def residual (S : Survey X Y) (base : X) (P : Gadget X V) (d : End) (z : Y) :=
  S.cross d base z - P.arm d base

def Matches (S : Survey X Y) (base : X) (P : Gadget X V) : Prop :=
  (∀ d x y, S.inner d x y = P.inner d x y) ∧
  ∀ d x z, S.cross d x z = P.arm d x + residual S base P d z

instance [Fintype X] [Fintype Y] (S : Survey X Y) (base : X) (P : Gadget X V) :
    Decidable (Matches S base P) := by unfold Matches; infer_instance

theorem fits_of_matches (S : Survey X Y) (base : X) (z : Y)
    (P : Gadget X V) (Q : Gadget X W) (hp : Matches S base P) (hq : Matches S base Q) :
    FitsTogether P Q := by
  refine ⟨fun d x y => (hp.1 d x y).symm.trans (hq.1 d x y),fun d => ?_⟩
  exact ⟨_,_,fun x => (hp.2 d x z).symm.trans (hq.2 d x z)⟩

def firstMatch [Fintype X] [Fintype Y] (S : Survey X Y) (base : X)
    {T : I → Type*} (pool : (i : I) → Gadget X (T i)) (rows : List I) :=
  rows.find? (fun i => decide (Matches S base (pool i)))

/-- The first accepted row is a marked copy of the true graph and produces
its exact reduced distances, even when candidates use different vertex types. -/
theorem firstMatch_correct [Fintype X] [Fintype Y] (S : Survey X Y) (base : X) (external : Y)
    (P : Gadget X V) (hp : Matches S base P)
    {T : I → Type*} (pool : (i : I) → Gadget X (T i)) (rows : List I)
    (listed : ∃ i ∈ rows, Matches S base (pool i))
    (unique : ∀ i ∈ rows, UniqueConnector (doubled (pool i) P) (doubledTips (pool i) P)
      (.inl (pool i).socket) (.inr P.socket))
    (encoded : ∀ i ∈ rows, (∀ d x y k,
      Extreme d (spectrum (doubled P (pool i)) (doubledTips P (pool i) x)
        (doubledTips P (pool i) y)) k ↔
      Extreme d (spectrum (doubled (pool i) P) (doubledTips (pool i) P x)
        (doubledTips (pool i) P y)) k) →
      ∃ e : doubled P (pool i) ≃g doubled (pool i) P,
        ∀ x, e (doubledTips P (pool i) x) = doubledTips (pool i) P x) :
    ∃ i, firstMatch S base pool rows = some i ∧
      (∃ f : P.graph ≃g (pool i).graph, f P.socket = (pool i).socket ∧
        ∀ x, f (P.tip x) = (pool i).tip x) ∧
      ∀ d z, residual S base (pool i) d z = residual S base P d z := by
  have someRow : (firstMatch S base pool rows).isSome := by
    simpa [firstMatch,List.find?_isSome] using listed
  cases h : firstMatch S base pool rows with
  | none => simp [h] at someRow
  | some i =>
    have hi := List.mem_of_find?_eq_some (show rows.find? _ = some i from h)
    have ok : Matches S base (pool i) := of_decide_eq_true (List.find?_some (p := fun j => decide (Matches S base (pool j))) h)
    obtain ⟨f,fs,fp⟩ := socket_exchange P (pool i) base (fits_of_matches S base external P _ hp ok)
      (unique i hi) (encoded i hi)
    refine ⟨i,rfl,⟨f,fs,fp⟩,?_⟩
    intro d z
    have same := spectrum_iso f (P.tip base) P.socket
    rw [fp,fs] at same
    have p := P.arm_spec d base
    rw [same] at p
    have arm := extreme_unique p ((pool i).arm_spec d base)
    simp [residual,arm]

end LevelTwo
