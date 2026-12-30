module

public import LocusQuartets.Frames
public import LocusQuartets.Expansion

@[expose] public noncomputable section

namespace LocusQuartets

open LocusQuartets.Geometry LocusQuartets.Frame Root
open scoped Classical

variable {α ι : Type*}

namespace Pairs

variable (e : Pairs ι α)

variable {e} {T U : Topology α} {f : Frame α}

theorem Keeps.edge (h : e.Keeps T) {a b : α} (hp : e.Together a b) :
    T.Edge {a,b} := by
  obtain ⟨i, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := hp
  · exact (h i).2
  · rw [Set.pair_comm]
    exact (h i).2

theorem Keeps.shows (h : e.Keeps T) (hw : e.Whole f) : f.Shows T := by
  rcases hw with hp | hp
  · exact ⟨{f.x,f.y},h.edge hp,by simp,by simp,by simp [f.xz.symm,f.yz.symm],
      by simp [f.xw.symm,f.yw.symm]⟩
  · apply Topology.Displays.symm
    exact ⟨{f.z,f.w},h.edge hp,by simp,by simp,by simp [f.xz,f.xw],
      by simp [f.yz,f.yw]⟩

theorem Keeps.faces (h : e.Keeps T) (hf : f.Shows T) : e.Faces f :=
  ⟨fun hw => no_cross hf (h.shows hw),fun hw => no_other hf (h.shows hw)⟩

theorem whole_flip (e : Pairs ι α) (f : Frame α) : e.Whole (flip f) ↔ e.Whole f := by
  have hs (a b : α) : e.Together b a ↔ e.Together a b := by
    simp only [Together]
    apply exists_congr
    intro i
    tauto
  exact or_congr_right (hs f.z f.w)

theorem Keeps.missing {e : Pairs ι α} (h : e.Keeps T) (hu : ¬e.Keeps U)
    (hs : (Set.range e)ᶜ.Nonempty) :
    ∃ f : Frame α, f.Shows T ∧ (cross f).Shows U ∧ e.Whole f := by
  unfold Keeps at hu
  push Not at hu
  obtain ⟨i,hi⟩ := hu
  obtain ⟨a,ha⟩ := hs
  have h₀ : ({e (i,false),e (i,true)} : Set α)ᶜ.Nonempty := by
    refine ⟨a,fun he => ha ?_⟩
    rcases Set.mem_insert_iff.mp he with rfl | he
    · exact Set.mem_range_self _
    · rw [Set.mem_singleton_iff.mp he]
      exact Set.mem_range_self _
  rw [U.cherry_iff (h i).1 h₀] at hi
  push Not at hi
  obtain ⟨c,hc,d,hd,hcd,hno⟩ := hi
  let f : Frame α :=
    ⟨e (i,false),e (i,true),c,d,(h i).1,hcd,
     fun eq => hc (by simp [eq]),fun eq => hd (by simp [eq]),
     fun eq => hc (by simp [eq]),fun eq => hd (by simp [eq])⟩
  have hw : e.Whole f := .inl ⟨i,.inl ⟨rfl,rfl⟩⟩
  rcases (f.one_of U).resolve_left hno with h₁ | h₂
  · exact ⟨f,h.shows hw,h₁,hw⟩
  · exact ⟨flip f,(flip_iff f T).mpr (h.shows hw),h₂,(e.whole_flip f).mpr hw⟩

theorem Groups.separate (h : e.Groups T) (hu : ¬U.Edge (Set.range e))
    (ha : (Set.range e).Nonempty) (hb : (Set.range e)ᶜ.Nonempty) :
    ∃ f : Frame α, f.Shows T ∧ (cross f).Shows U ∧ (e.profile f).preference = 1 := by
  rw [U.edge_iff _ ha hb] at hu
  push Not at hu
  obtain ⟨x,hx,y,hy,hxy,z,hz,w,hw,hzw,hno⟩ := hu
  let f : Frame α := ⟨x,y,z,w,hxy,hzw,fun eq => hz (eq ▸ hx),fun eq => hw (eq ▸ hx),
    fun eq => hz (eq ▸ hy),fun eq => hw (eq ▸ hy)⟩
  have hs : f.Shows T := ⟨Set.range e,h.2,hx,hy,hz,hw⟩
  have hp : e.profile f = ⟨true,true,false,false⟩ := by simp [profile,f,hx,hy,hz,hw]
  have hp' : e.profile (flip f) = ⟨true,true,false,false⟩ := by
    simp [profile,f,Frame.flip,hx,hy,hz,hw]
  rcases (f.one_of U).resolve_left hno with h₁ | h₂
  · exact ⟨f,hs,h₁,by rw [hp]; norm_num [Profile.preference]⟩
  · exact ⟨flip f,(flip_iff f T).mpr hs,h₂,by rw [hp']; norm_num [Profile.preference]⟩

theorem Groups.nonneg (h : e.Groups T) (hf : f.Shows T) : 0 ≤ (e.profile f).preference := by
  have hxz : f.x ∈ Set.range e → f.z ∈ Set.range e → f.y ∉ Set.range e →
      f.w ∉ Set.range e → False :=
    fun hx hz hy hw => no_cross hf ⟨_,h.2,hx,hz,hy,hw⟩
  have hyw : f.x ∉ Set.range e → f.z ∉ Set.range e → f.y ∈ Set.range e →
      f.w ∈ Set.range e → False :=
    fun hx hz hy hw => no_cross hf (Topology.Displays.symm ⟨_,h.2,hy,hw,hx,hz⟩)
  by_cases hx : f.x ∈ Set.range e <;> by_cases hy : f.y ∈ Set.range e <;>
    by_cases hz : f.z ∈ Set.range e <;> by_cases hw : f.w ∈ Set.range e <;>
    norm_num [profile,Profile.preference,hx,hy,hz,hw] <;> tauto

end Pairs

end LocusQuartets
