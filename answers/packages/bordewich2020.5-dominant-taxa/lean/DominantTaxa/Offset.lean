module
public import DominantTaxa.Normalize
@[expose] public noncomputable section
namespace DominantTaxa
open Finset Relation
open scoped Classical
variable {X Y V W B C D : Nodes} {a b c u v w x y z r s k : ℕ} {E F G : Arcs}
  {L : ℕ → ℕ} {P : Table} {H : ℕ → Prop}

variable {q : ℕ}

def shift (q : ℕ) (E : Arcs) : Arcs := E.image (fun e => (q+e.1,q+e.2))
def raiseBy (q : ℕ) (V : Nodes) := V.image (q+·)

@[simp] theorem raised (q : ℕ) : q+x ∈ raiseBy q V ↔ x ∈ V := by simp [raiseBy]
@[simp] theorem raised_card (q : ℕ) (V : Nodes) : (raiseBy q V).card = V.card :=
  card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)
@[simp] theorem shifted (q : ℕ) : (q+x,q+y) ∈ shift q E ↔ (x,y) ∈ E := by simp [shift]
@[simp] theorem raised_parents (E : Arcs) (q y : ℕ) :
    parents (shift q E) (q+y) = raiseBy q (parents E y) := by
  ext a
  simp [shift,raiseBy]
@[simp] theorem raised_kids (E : Arcs) (q y : ℕ) :
    kids (shift q E) (q+y) = raiseBy q (kids E y) := by
  ext a
  simp [shift,raiseBy]

theorem Loose.lift (m : Loose V E r X L) (q : ℕ) :
    Loose (raiseBy q V) (shift q E) (q+r) X (fun x => q+L x) := by
  refine ⟨rooted_of_incoming ((raised q).mpr m.root) ?_ ?_,?_,?_,?_⟩
  · intro a b h
    obtain ⟨⟨u,v⟩,i,e⟩ := mem_image.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    simpa using m.top i
  · intro y i n
    obtain ⟨v,u,rfl⟩ := mem_image.mp i
    obtain ⟨a,p⟩ := m.toRooted.prev u (fun w => n (congrArg (q+·) w))
    exact ⟨q+a,by simpa using p⟩
  · intro y i
    obtain ⟨v,u,rfl⟩ := mem_image.mp i
    simpa using m.deg _ u
  · intro a i b j e
    exact m.inject i j (Nat.add_left_cancel e)
  intro x i
  obtain ⟨l,h,a⟩ := m.sinks _ i
  simp [l,h,a,show raiseBy q ∅ = ∅ by simp [raiseBy]]

theorem flows.lift (m : flows V E s H) (q : ℕ) :
    flows (raiseBy q V) (shift q E) (q+s) (fun y => H (y-q)) := by
  intro y i h n
  obtain ⟨a,j,rfl⟩ := mem_image.mp i
  obtain ⟨b,l,k⟩ := m _ j (by simpa using h) (fun w => n (congrArg (q+·) w))
  exact ⟨q+b,by simpa using l,by simpa using k⟩

theorem seen.lift (m : seen V E r a b c) (q : ℕ) :
    seen (raiseBy q V) (shift q E) (q+r) (q+a) (q+b) (q+c) := by
  obtain ⟨s,H,t,i,j,k⟩ := m
  exact ⟨q+s,(fun y => H (y-q)),⟨t.1.lift _,t.2.lift _⟩,
    by simpa using i,by simpa using j,by simpa using k⟩

theorem unshift_conn (h : connectedOn (shift q E) (raiseBy q B)) : connectedOn E B := by
  apply connected_iff.mpr
  intro H t a i b j
  have l : flat (shift q E) (raiseBy q B) (fun x => H (x-q)) := by
    intro x v y w e
    obtain ⟨d,m,rfl⟩ := mem_image.mp v
    obtain ⟨c,n,rfl⟩ := mem_image.mp w
    simpa using t d m c n ((shifted q).mp e)
  simpa using connected_iff.mp h _ l (q+a) ((raised q).mpr i) (q+b) ((raised q).mpr j)

theorem cap.shift (p : cap V E k) (q : ℕ) : cap (raiseBy q V) (DominantTaxa.shift q E) k := by
  intro B i u v w
  let T := V.filter (fun a => q+a ∈ B)
  have h : B = raiseBy q T := by
    ext x
    constructor
    · intro y
      obtain ⟨a,b,rfl⟩ := mem_image.mp (i y)
      exact (raised q).mpr (mem_filter.mpr ⟨b,y⟩)
    intro y
    obtain ⟨a,b,rfl⟩ := mem_image.mp y
    exact (mem_filter.mp b).2
  rw [h] at u v w ⊢
  rw [raised_card] at u
  have d : Block E T := by
    refine ⟨u,unshift_conn v,?_⟩
    intro x y
    have e : (raiseBy q T).erase (q+x) = raiseBy q (T.erase x) := by
      ext a
      simp only [raiseBy,mem_erase,mem_image]
      constructor
      · rintro ⟨l,b,t,rfl⟩
        exact ⟨b,⟨fun z => l (congrArg _ z),t⟩,rfl⟩
      rintro ⟨b,⟨l,t⟩,rfl⟩
      exact ⟨fun z => l (Nat.add_left_cancel z),b,t,rfl⟩
    apply unshift_conn (q := q)
    rw [← e]
    exact w _ ((raised _).mpr y)
  have a := p.on (filter_subset _ _) d
  unfold raiseBy
  rw [filter_image,card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)]
  simpa only [raised_parents,raised_card] using a

theorem model.above (m : model k P X) (q : ℕ) :
    ∃ V E r L, Loose V E r X L ∧ cap V E k ∧ realizes V E r X L P ∧ ∀ i ∈ V, q ≤ i := by
  obtain ⟨V,E,r,L,t,p,g⟩ := m
  refine ⟨_,_,_,_,t.lift q,p.shift q,
    fun a i b j c l e => (g _ i _ j _ l e).lift q,?_⟩
  intro y i
  obtain ⟨x,_,rfl⟩ := mem_image.mp i
  omega

end DominantTaxa
