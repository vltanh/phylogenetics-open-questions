module
public import BackboneSplits.SourceDefs
public import BackboneSplits.Rotation
public import BackboneSplits.Enumeration

@[expose] public section
namespace BackboneSplitsProof
open BackboneSplits Finset
variable {α : Type*} [DecidableEq α]
variable {T B X : SplitFamily α} {V C s t e f : Finset α} {x a : α}
variable {A : α → SplitFamily α} {P : Finset (Source α)}

lemma screen_iff (hT : Binary V a T) (hp : ValidProfile V P) :
    T ⊆ screen V P X ↔ T ⊆ X ∧ Displays V P T := by
  constructor
  · intro hs
    refine ⟨fun _ ht => (mem_filter.mp (hs ht)).1, ?_⟩
    intro q hq
    obtain ⟨hv,hb⟩ := hp q hq
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨he',he⟩ := mem_erase.mp he
      obtain ⟨s,hs',rfl⟩ := mem_image.mp he
      exact ((mem_filter.mp (hs hs')).2 q hq).resolve_left he'
    rw [binary_size hb,binary_size (rotated_binary hT hv hb.1 hb.2.1)]
  rintro ⟨hsub,hd⟩ s hs
  refine mem_filter.mpr ⟨hsub hs, ?_⟩
  intro q hq
  refine or_iff_not_imp_left.mpr fun hn => ?_
  rw [← hd q hq]
  exact mem_erase.mpr ⟨hn,mem_image_of_mem _ hs⟩

lemma binary_maximal (hT : Binary V a T) (hn : s.Nonempty) (hv : s ⊆ V) (ha : a ∉ s)
    (hh : ∀ t ∈ T, agrees s t) : s ∈ T := by
  by_contra h
  have hnested : Nested (insert s T) := by
    intro u hu v hv
    rcases mem_insert.mp hu with rfl|uu <;> rcases mem_insert.mp hv with rfl|vv
    · exact .inl Subset.rfl
    · exact hh _ vv
    · rcases hh _ uu with h|h|h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h.symm)
    · exact binary_nested hT _ uu _ vv
  have hmem (u : Finset α) (hu : u ∈ insert s T) : u.Nonempty ∧ u ⊆ V ∧ a ∉ u := by
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨hn,hv,ha⟩
    exact hT.2.2.1 _ hu
  have hsub (u : Finset α) (hu : u ∈ insert s T) : u ⊆ V.erase a := fun _ hz =>
    mem_erase.mpr ⟨fun he => (hmem _ hu).2.2 (he ▸ hz), (hmem _ hu).2.1 hz⟩
  have hsize := nested_bound hnested hsub (fun _ hu => (hmem _ hu).1)
  rw [card_insert_of_notMem h, binary_size hT, card_erase_of_mem hT.1] at hsize
  omega

lemma placement_in_hull (hB : Binary C a B) (hA : ValidChoices V C B A)
    (hT : Binary V a T) (hX : T ⊆ candidates V C B A)
    (hx : x ∈ V \ C) (hf : Attaches T C x f) :
    f ∈ B ∧ Hull (A x) f :=
  ⟨(restricted_equal hB hA hT hX) ▸ attach_trace hf,in_hull hX hx hf⟩

lemma intersects {ι : Type*} (I : Finset ι) (F : ι → SplitFamily α)
    (hh : ∀ i ∈ I, EdgeConnected B (F i)) :
    EdgeConnected B (B.filter fun e => ∀ i ∈ I, e ∈ F i) := by
  intro e he h
  rcases h with h|⟨f,hf,g,hg,hf',hg'⟩
  · exact h
  exact mem_filter.mpr ⟨he,fun i hi => hh _ hi _ he (.inr
    ⟨_,(mem_filter.mp hf).2 _ hi,_,(mem_filter.mp hg).2 _ hi,hf',hg'⟩)⟩

lemma pick_bad (hA : ValidChoices V C B A) (hdisc : ¬ EdgeConnected B (A x)) :
    ∃ F : α → Finset α, (∀ y ∈ V \ C, F y ∈ B ∧ Hull (A y) (F y)) ∧ F x ∉ A x := by
  unfold EdgeConnected at hdisc
  push Not at hdisc
  obtain ⟨f,hf,hh,hbad⟩ := hdisc
  choose! G hG using fun y hy => (hA.2 y hy).1
  refine ⟨fun y => if y = x then f else G y,?_,by simpa using hbad⟩
  intro y hy
  by_cases h : y = x
  · simpa [h] using And.intro hf hh
  simp only [ite_eq_right h]
  exact ⟨(hA.2 y hy).2 (hG y hy),.inl (hG y hy)⟩

end BackboneSplitsProof
