import Statements.FirstPanel
import Proofs.Upper.Box.Capacity
import Proofs.Upper.Unscanned.Floor
import Proofs.Upper.Unscanned.Setup

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d n b s L M B D X : ℕ} {G w u v T : List (Arc d)} {x y : Config d}
  {J U V : Finset (Fin d)} {F : Journey d} {C : Fin n → List (Arc d)}
  {A : Spine d 1 n} {c : ℕ → Row d}


namespace Blocked

variable {f : Fin d → ℕ} {z : Stock d}

theorem test (hu : U ⊆ J) (hz : Available J z) : Available U z :=
  ⟨hz.1,fun i hi => hz.2 i (hu hi)⟩

theorem forward (h : Blocked F.graph F.start F.word U f b X) (hb : b ≤ B)
    (hu : U ⊆ J) (hz : z ∈ cycleSpace F.graph) (hv : Available J z) :
    OnePrice F B ((X+1)*B) := by
  refine ⟨signed true f,⟨z,hz,(h.detects z (test hu hv)).ne⟩,
    fun i => ?_,h.weak.2.2,fun u v y he hr => ?_⟩
  · rw [signed_abs]
    exact (h.size i).trans hb
  · exact (h.readings u v y he hr).trans (Nat.mul_le_mul_left _ hb)

theorem backward (h : Blocked (back F.graph) F.finish (back F.word) V f b X) (hb : b ≤ B)
    (hw : Run F.graph F.start F.word F.finish)
    (hu : V ⊆ J) (hz : z ∈ cycleSpace F.graph) (hv : Available J z) :
    OnePrice F B ((X+1)*B) := by
  have hh : CycleNonnegative (back F.graph) (signed true f) := h.weak.2.2
  refine ⟨signed false f,⟨z,hz,?_⟩,fun i => ?_,?_,?_⟩
  · have he : evaluate (signed true f) z = -evaluate (signed false f) z := by
      simp [evaluate,signed,Finset.sum_neg_distrib]
    have he' := h.detects z (test hu hv)
    rw [he] at he'
    exact (neg_neg_iff_pos.mp he').ne'
  · rw [signed_abs]
    exact (h.size i).trans hb
  · rintro w ⟨⟨p,hp⟩,_⟩
    simpa [cost,pairing,signed] using hh.closed hp.reverse
  · intro u v y he hr
    have h' : Run F.graph y v F.finish := (he ▸ hw : Run F.graph F.start (u ++ v) F.finish).cut_unique hr
    have hk := h.readings _ _ _ ((congrArg back he).trans (back_append u v)) h'.reverse
    rw [signed_read] at hk ⊢
    exact hk.trans (Nat.mul_le_mul_left _ hb)

end Blocked
end VASS.Ordinary.Raw.Terminal
