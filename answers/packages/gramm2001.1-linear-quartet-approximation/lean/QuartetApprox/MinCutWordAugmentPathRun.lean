module
public import QuartetApprox.MinCutWordAugmentPathBody
@[expose] public section
namespace QuartetApprox.MinCut.Word.AugmentPath
open WordProgram

/-- The literal path-consuming loop computes exactly the original signed
pathFlow augmentation. Its bound counts actual edges of the saved simple
path, rather than assuming a path-update primitive. -/
theorem loop_runs {n : Nat} (c : Flow.Capacity (Fin n)) (W S : Nat)
    (capBound : ∀ u v,c u v≤W) (storage : storageBound n W≤S) (s t : Fin n)
    (p : List (Fin n)) (f : Flow.Assignment (Fin n))
    (skew : ∀ u v,f u v= -f v u) (bound : ∀ u v,f u v≤(c u v : Int))
    (path : Flow.ResidualPath c f s t p) (r : RegisterFile 11) (small : WordBound S r)
    (matrix : r 0=flowArray W f) (current : r 2=nodeWord t) (source : r 11=pathWord p.tail) :
    loopProgram.Runs (600*(S+1)*p.length+2) r (fun final =>
      final 0=flowArray W (Flow.augment f p) ∧ final 11=[] ∧ WordBound S final) := by
  induction p generalizing f t r with
  | nil =>
    have head := (Flow.residualPath_endpoint c f s t [] path).1
    simp at head
  | cons y tail ih =>
    have ht : y=t := by simpa using (Flow.residualPath_endpoint c f s t (y::tail) path).1
    subst t
    cases tail with
    | nil =>
      have empty : r 11=[] := by simpa [pathWord] using source
      have augment : Flow.augment f [y]=f := by funext u v; simp [Flow.augment,Flow.pathFlow]
      have hr : loopProgram.Runs 2 r (fun final =>
          final 0=flowArray W (Flow.augment f [y]) ∧ final 11=[] ∧ WordBound S final) :=
        ⟨⟨.halt,r⟩,loop_empty r empty,by simpa only [augment] using matrix,empty,small⟩
      exact hr.mono (by simp only [List.length_singleton]; omega)
    | cons x rest =>
      have tailPath : Flow.ResidualPath c f s x (x::rest) ∧ y∉x::rest ∧ 0<Flow.residual c f x y := by
        cases path with
        | @extend z _ _ hp fresh positive =>
          have hz : x=z := by simpa using (Flow.residualPath_endpoint c f s z (x::rest) hp).1
          subst z
          exact ⟨hp,fresh,positive⟩
      have hne : x≠y := by intro h; subst x; exact tailPath.2.1 (by simp)
      obtain ⟨first,hfirst,hp⟩ := body_runs c f W S capBound skew bound x y rest hne tailPath.2.2 storage
        r small matrix current source
      have nextPath := Flow.residualPath_tail_update c f s x y (x::rest) tailPath.1 tailPath.2.1
      obtain ⟨last,hlast,hq⟩ := ih x (Flow.edgeUpdate f x y) (Flow.edgeUpdate_skew f x y skew)
        (Flow.edgeUpdate_bound c f x y hne bound tailPath.2.2) nextPath first.registers hp.2.2.2 hp.1 hp.2.1 hp.2.2.1
      obtain ⟨cost,hcost,htrace⟩ := loop_body (520*(S+1)) r first hfirst
      have nonempty : r 11≠[] := by
        rw [source]
        change pathWord (x::rest)≠[]
        intro he
        have hl := congrArg List.length he
        simp only [pathWord,List.map_cons,encodeWords_cons,List.length_append,encodeWord_length,List.length_nil] at hl
        omega
      have he := (loop_nonempty r nonempty (cost+(600*(S+1)*(x::rest).length+2))).trans
        ((htrace (600*(S+1)*(x::rest).length+2)).trans hlast)
      have hr : loopProgram.Runs (cost+(600*(S+1)*(x::rest).length+2)+2) r (fun final =>
          final 0=flowArray W (Flow.augment f (y::x::rest)) ∧ final 11=[] ∧ WordBound S final) := by
        refine ⟨last,he,?_,hq.2.1,hq.2.2⟩
        simpa only [Flow.augment_tail_first] using hq.1
      exact hr.mono (by simp only [List.length_cons]; nlinarith)

end QuartetApprox.MinCut.Word.AugmentPath
