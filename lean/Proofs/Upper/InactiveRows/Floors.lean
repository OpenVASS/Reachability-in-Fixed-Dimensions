import Statements.InactiveRows
import Proofs.Upper.LineBound.Support
import Proofs.Upper.ScanTickets.Closed
import Proofs.Upper.LocalPrivate.Theorem
import Proofs.Upper.OuterPorts.Active

/-! Floors for omitted rows follow from the supported run. They apply
to every return and every prefix of every detour at a visited control. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}

theorem mem_working : i ∈ working H W ↔ i ∈ W ∧ ∃ v ∈ H, v i ≠ 0 := by
  classical
  exact Finset.mem_filter

theorem working_sub (H : Space d) (W : Finset (Fin d)) : working H W ⊆ W :=
  fun _ hi => (mem_working.mp hi).1

theorem working_responsive (H : Space d) (W : Finset (Fin d)) : Responsive (working H W) H :=
  fun _ hi => Outer.active_responsive H _ (Outer.mem_active.mpr (mem_working.mp hi).2)

theorem inactive_rows (hg : cycleSpace G ≤ H) (hw : Run G x w y) (hs : G ⊆ w) :
    InactiveRows G x (W \ working H W) := by
  have h (i) (hi : i ∈ W \ working H W) : ∀ v ∈ cycleSpace G, v i = 0 := by
    obtain ⟨hW,hn⟩ := Finset.mem_sdiff.mp hi
    intro v hv
    exact of_not_not fun he => hn (mem_working.mpr ⟨hW,v,hg hv,he⟩)
  refine ⟨?_,h⟩
  intro i hi
  apply Line.supported_floor hw hs
  intro c hc
  obtain ⟨p,hp⟩ := hc.1
  have he := h i hi _ (closed_space hp)
  simpa [liftRow] using he

namespace InactiveRows

theorem next (h : InactiveRows G x I) (hw : Run G x w y) : InactiveRows G y I :=
  ⟨fun i hi => (h.floor i hi).next hw,h.zero⟩

theorem closed (h : InactiveRows G x I) (hw : Walk G p w p) :
    Restores I w := by
  intro i hi
  simpa [liftRow] using h.zero i hi _ (closed_space hw)

theorem legal (h : InactiveRows G x I) (hw : Walk G x.pc w p) :
    Legal I (marking x) w := by
  rintro u v rfl i hi
  obtain ⟨q,hq,_⟩ := hw.cut
  exact h.floor i hi q u hq

theorem detour (h : InactiveRows G x I) (hu : Walk G x.pc u p) (hw : Walk G p w q) :
    Legal I (marking x + effect u) w := by
  rintro v t rfl i hi
  have he := h.legal (hu.append hw) (u++v) t (List.append_assoc ..).symm i hi
  rwa [effect_append,← add_assoc] at he

theorem block (h : InactiveRows G x I) (hs : K ⊆ G) (hb : Block K W L w) :
    Block K (W ∪ I) L w := by
  have hc : CoversClosed G (cycleSpace G) := fun _ _ h => closed_space h
  have he := hc.balanced (List.Subset.trans hb.sub hs) hb.balanced
  refine ⟨hb.sub,hb.balanced,hb.length,?_⟩
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact hb.zero i hi
  simpa [liftRow] using h.zero i hi _ he

theorem restore (h : InactiveRows G x I) (hs : K ⊆ G)
    (hw : Return K F F (marking x) x.pc w) :
    Return K (F ∪ I) (F ∪ I) (marking x) x.pc w := by
  refine ⟨hw.trace,?_,?_⟩
  · intro a b he i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hw.legal a b he i hi
    exact h.legal (hw.trace.mono hs) a b he i hi
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact hw.zero i hi
  exact h.closed (hw.trace.mono hs) i hi

theorem offers (h : InactiveRows G x I) (hs : K ⊆ G)
    (ho : Offers K W x.pc (marking x) β) :
    Offers K (W ∪ I) x.pc (marking x) β := by
  apply Conic.mono ho
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,h.restore hs hw,rfl⟩

theorem committed (h : InactiveRows G x I) (hs : K ⊆ G)
    (ho : Committed K W F x.pc (marking x) L β) :
    Committed K (W ∪ I) (F ∪ I) x.pc (marking x) L β := by
  apply Conic.mono ho
  rintro _ ⟨w,hw,rfl,hb⟩
  refine ⟨w,h.block hs hw,rfl,?_⟩
  intro k
  obtain ⟨u,v,hu,hv,hl⟩ := hb k
  exact ⟨u,v,h.restore hs hu,hv,hl⟩

end InactiveRows
end VASS.Ordinary.Raw.Terminal
