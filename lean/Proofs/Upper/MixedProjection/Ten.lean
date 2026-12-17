import Proofs.Upper.MixedProjection.Extension
import Proofs.Upper.MixedProjection.Visits
import Proofs.Upper.KernelSupport.Rank

/-! In the ten-dimensional mixed case the one stored coordinate
controls every remaining small row. The full product of the conflicting
visit has projected waiting rank at most five. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F I D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {i j : Fin d} {A' J Z : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

namespace Outer

theorem ten_mixed :
    ∃ c, ∀ (G : List (Arc 10)) (H : Space 10) (I : Finset (Fin 10))
        (A : Chunk 10) (n L s h U b : ℕ),
      10 ≤ n → cycleSpace G ≤ H → Responsive I H →
      Origin G H I A n L 4 (elementary b (L+s)) → HardPiece G H I A n L 4 s h U →
      n < G.length → Cancels A.word A.after →
      ∃ J i Z f u v, Slot A.word J ∧ J.graph ⊆ J.word ∧
        A.word = (u++J.word)++v ∧ Run G A.start u J.start ∧ Run G J.finish v A.finish ∧
        i ∈ A.after ∧ BothSigns J.graph i ∧
        MixedProduct J Z A.waiting i f n s (elementary c n) ∧
        ExactRun G Z.graph f A.after J.start J.finish J.word Z.start Z.finish Z.word ∧
        rankOn (cycleSpace Z.graph) A.waiting ≤ 5 ∧
        InactiveRows Z.graph Z.start (A.waiting \ working (silentSpace H A.after) A.waiting) := by
  obtain ⟨c,hc⟩ := mixed_visit
  refine ⟨c,?_⟩
  intro G H I A n L s h U b hd hg hw ho ha hn hm
  have hne : A.after.Nonempty := by
    obtain ⟨i,hi,_⟩ := hm.both
    exact ⟨i,hi⟩
  obtain ⟨_,h₆,h₁,P,hp,_,hf⟩ := ha.ten_kernel hg hw ho hn rfl hne
  obtain ⟨J,i,Z,f,u,v,hs,ht,he,hu,hv,hi,hsign,hZ⟩ := hc G A n P s h U hd hp hf.letters ha.good hm
  have hJ := hs.sub.trans ha.good.run.subset
  obtain ⟨hr,hact⟩ := hZ.one_row hJ hg hi hsign h₁.le
  have h := hr.toExactMap.rank hg ha.good.progress.1
  exact ⟨J,i,Z,f,u,v,hs,ht,he,hu,hv,hi,hsign,hZ,hr,by omega,hact⟩

end Outer
end VASS.Ordinary.Raw.Terminal
