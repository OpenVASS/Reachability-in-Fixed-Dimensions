import Proofs.Upper.StoredPeaks.Crossing
import Proofs.Upper.StoredPeaks.Transfer
import Proofs.Upper.MixedProjection.Extension

/-! The mixed product may retain unused edges of a component. The
projection of a crossing uses the floors on these components and
does not require support by the actual word. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}
variable {C : Chunk d} {Q : List (Arc d)}
variable {E : ℕ} {R : ℕ → ℕ} {js : List (Journey d)} {bs : List (Arc d)}

theorem ExactMap.good (h : ExactMap G K f D) (hf : C.forget f = A)
    (ha : A.Good G s b U) (hw : Run K C.start C.word C.finish) : C.Good K s b U := by
  rw [← hf] at ha
  have limit {i : Fin d} {B : ℕ}
      (he : Limited G (C.forget f).start (C.forget f).word i B) :
      Limited K C.start C.word i B := by
    intro u v y e hu
    exact he (u.map (Travel.relabel f)) (v.map (Travel.relabel f)) (Placement.project f y)
      (by change C.word.map _ = _; rw [e,List.map_append]) (Placement.projectRun hu h.edge)
  refine ⟨hw,?_,ha.progress,ha.entry,fun _ hi => relabel_hit.mp (ha.hits _ hi),
    fun _ hi => limit (ha.ceiling _ hi),fun _ hi => limit (ha.small _ hi)⟩
  intro he
  exact ha.nonempty (by change C.word.map _ = []; rw [he]; rfl)

theorem ExactMap.peaks (h : ExactMap G K f D) (ht : AtPeaks K C M T a b t) :
    AtPeaks G (C.forget f) M T a b (t.map (Site.forget f)) := by
  induction ht with
  | nil h => exact .nil h
  | cons h₁ h₂ hy _ ih => exact .cons h₁ h₂ (StoredChunk.permitted hy h.edge) ih

theorem Matched.restore (hm : Matched w E t) (I : Finset (Fin d)) (f : ℕ → ℕ) :
    Matched (w.map (Travel.relabel f)) E
      ((t.map (Site.guardRows I)).map (Site.forget f)) := by
  constructor
  · simpa only [effect_relabel,billSum,Site.forget_moves,Site.guardRows_moves] using hm.close
  intro a b he
  obtain ⟨u,v,ht,rfl,rfl⟩ := List.map_eq_append_iff.mp he
  obtain ⟨u,v,ht',rfl,rfl⟩ := List.map_eq_append_iff.mp ht
  obtain ⟨p,q,hp,hq⟩ := hm.cuts u v ht'
  refine ⟨p.map (Travel.relabel f),q.map (Travel.relabel f),by rw [hp,List.map_append],?_⟩
  simpa only [effect_relabel,billSum,Site.forget_moves,Site.guardRows_moves] using hq

theorem ExactMap.cross_part (he : ExactMap G K f D) (hf : C.forget f = A)
    (hw : W ⊆ C.waiting) (hi : InactiveRows K C.start (C.waiting \ W))
    (ha : A.Good G s h U) (hh : T ≤ h)
    (hp : AtPeaks K (C.keep W) M T 0 C.word.length t) (hn : t.length ≤ M)
    (hm : Matched C.word E t) :
    Scales.Part G J A E M T := by
  have ht := he.peaks (hi.peaks hw hp)
  have hx := hm.restore (C.waiting \ W) f
  rw [← hf] at ha ⊢
  have hlen : (C.forget f).word.length = C.word.length := List.length_map _
  rw [← hlen] at ht
  obtain ⟨hd,hz⟩ := Matched.pay (A := C.forget f) hx ha.run
  exact ⟨_,shared_peaks _ _ _ _ _ _ _ _ ha hh ht,by simpa using hn,fun i _ => hd i,hz⟩

end VASS.Ordinary.Raw.Terminal
