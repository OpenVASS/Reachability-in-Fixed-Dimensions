import Proofs.Upper.RankDefect.Subgraph

/-! Exact losses on every supporting graph. At residual projected rank
r+1 a single component realizes the whole remaining image. The small
case with three silent dimensions is the paid final-chunk problem. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z : ℕ}

namespace HardPiece

variable (hs : HardPiece G H J C n L r s h U)
include hs

theorem residual (hg : cycleSpace G ≤ H) :
    r + rankOn H C.after < rankOn H C.waiting := by
  obtain ⟨Z,hZ,he⟩ := hs.excess G (Reads.self hs.good)
  exact lt_of_not_ge fun h => (not_le_of_gt he)
    (LocalProjection.of_global hg hs.good.progress.1 h Z hZ)

theorem projected (hg : cycleSpace G ≤ H) :
    r+1 ≤ rankOn H C.waiting ∧ rankOn H C.waiting + 3 ≤ dimension H := by
  have := hs.residual hg
  have := hs.silent
  have := rank_sum H C.waiting
  omega

theorem tight_residual (hg : cycleSpace G ≤ H)
    (hp : rankOn H C.waiting ≤ r + rankOn H C.after + 1) (hK : Reads G C K) :
    ∃ Z, Slot K Z ∧
      (silentSpace (cycleSpace Z.graph) C.after).map (mask C.waiting) =
        (silentSpace H C.after).map (mask C.waiting) := by
  obtain ⟨Z,hZ,he⟩ := hs.excess K hK
  have hz : cycleSpace Z.graph ≤ H :=
    ((cycleSpace_mono hZ.sub).trans (cycleSpace_mono hK.1)).trans hg
  have hm : silentSpace (cycleSpace Z.graph) C.after ≤ silentSpace H C.after :=
    fun _ h => ⟨hz h.1,h.2⟩
  refine ⟨Z,hZ,equal_space (Submodule.map_mono hm) ?_⟩
  change rankOn (silentSpace H C.after) C.waiting ≤
    rankOn (silentSpace (cycleSpace Z.graph) C.after) C.waiting
  have := rankOn_silent H hs.good.progress.1
  have := rankOn_silent (cycleSpace Z.graph) hs.good.progress.1
  omega

theorem narrow (hg : cycleSpace G ≤ H) (hw : Responsive J H)
    (hp : rankOn H C.waiting ≤ r+1) :
    C.after = ∅ ∧ n < G.length ∧ rankOn (cycleSpace G) C.waiting = r+1 ∧
    rankOn H C.waiting = r+1 ∧ FullRoute G H C C.word.length := by
  have hev := hs.residual hg
  have he : C.after = ∅ := by
    by_contra hn
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have := hw.rank (hs.waiting (hs.good.progress.1 hi)) hi
    omega
  have hle := rankOn_le hg C.waiting
  have hh : n < G.length := by
    by_contra! h
    have := hs.large G (Reads.self hs.good) h
    omega
  obtain ⟨Z,hZ,h₀⟩ := hs.excess G (Reads.self hs.good)
  have hlow := rankOn_le (cycleSpace_mono hZ.sub) C.waiting
  refine ⟨he,hh,by omega,by omega,?_⟩
  intro K hK
  rw [List.take_length] at hK
  obtain ⟨Z,hZ,ht⟩ := hs.excess K ⟨hK.graph,hK.word,hK.size⟩
  have hz : cycleSpace Z.graph ≤ H :=
    ((cycleSpace_mono hZ.sub).trans (cycleSpace_mono hK.graph)).trans hg
  refine ⟨Z,hZ,equal_space (Submodule.map_mono hz) ?_⟩
  change rankOn H C.waiting ≤ rankOn (cycleSpace Z.graph) C.waiting
  omega

theorem short (hg : cycleSpace G ≤ H) (hl : G.length ≤ n) :
    r+2 ≤ rankOn (cycleSpace G) C.waiting ∧ r+5 ≤ dimension H := by
  have hh := hs.large G (Reads.self hs.good) hl
  have := rankOn_le hg C.waiting
  have := hs.projected hg
  omega

theorem eight (hg : cycleSpace G ≤ H) (hj : Supported J H) (hw : Responsive J H)
    (ho : Origin G H J C n L r B) (hr : r = 3) :
    d = 8 ∧ ∃ P, P ≤ n ∧ P ≤ L ∧ Late G H J C P B r (d+P+1) L s h U ∧
      FullRoute G H C C.word.length := by
  have hh := hs.projected hg
  cases ho with
  | ordinary _ hu hl =>
    have := hs.short hg hl
    omega
  | unknown => omega
  | prescribed P hH hd _ hn hl ha he ht =>
    obtain ⟨hf,hg',hc,hp,hF⟩ := hs.narrow hg hw (by omega)
    have := rank_sum H C.waiting
    exact ⟨by omega,P,hn,hl,⟨hs.good,hf,hs.waiting,he,hc,hs.uncompressed,hp,by omega,by omega,
      silent_support hj _,ht,ha,hs.noCut⟩,hF⟩

end HardPiece
end VASS.Ordinary.Raw.Terminal.Outer
