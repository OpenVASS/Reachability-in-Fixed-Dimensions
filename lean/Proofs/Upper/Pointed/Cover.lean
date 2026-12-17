import Proofs.Upper.Pointed.Price
import Proofs.Upper.Pointed.Strip
import Proofs.Upper.Pointed.Group

namespace VASS.Ordinary.Raw.Plane

open Linear.Ordered Linear.Grouping

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

theorem no_break (hd : d ≤ L) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hg : cycleRank G ≤ 2) (hw : Run G x w y) (hr : ReachControl G y.pc x.pc)
    (hs : Shallow G B x w) (hh : ¬Break G (B+L) x w)
    (hN : 0 < N) (hn : d ≤ N)
    (hb : Line.dataSize (Line.lineSize (graphSize (L+B))) ≤ 2^N) :
    Compact G x y N R := by
  by_cases hw' : w = []
  · subst w
    exact Compact.word hw hn hN hv (by simp)
  obtain ⟨i,hi,hx⟩ := hs.initial hw'
  exact strip_compact hd hl hv hg hw hr hi hx.le
    ((alternative hv hw hs hi hx).resolve_right hh) hN hn hb

theorem group {S : Finset (Fin d × Fin d)} (hd : d ≤ L) (hl : G.length ≤ L)
    (hv : BoundUpdates G L) (hg : cycleRank G ≤ 2) (hp : Pointed G L)
    (hw : Run G x w y) (hr : ReachControl G y.pc x.pc)
    (hs : Shallow G B x w) (hh : Interior G (B+L) x w S)
    (hN : 0 < N) (hn : d ≤ N)
    (hb : Line.dataSize (Line.lineSize (graphSize (L+B))) ≤ 2^N)
    (hc : cornerCost L (B+L) ≤ 2^N) :
    Compact G x y ((2*S.card+1)*N) R := by
  induction S using Finset.strongInductionOn generalizing x w with
  | _ S ih =>
    by_cases he : Break G (B+L) x w
    · obtain ⟨u,v,z,i,j,rfl,hu,hv',hz,hz'⟩ := earliest_break he
      obtain ⟨hz',h₀⟩ := hz'
      have hmem := hh _ _ _ rfl hu hv' hz i j hz'
      have htail := hw.cut_unique hz
      have h₁ : Compact G x z N R := no_break hd hl hv hg hz
        (ReachControl.trans ⟨_,htail.walk⟩ hr) hs.left h₀ hN hn hb
      obtain ⟨c,a,t,rfl,hct,ht,h'⟩ := last_pair hh rfl hu hv' hz hz'
      have ha := htail.cut_unique hct
      have hr' := hr.trans ⟨_,hz.walk⟩
      obtain ⟨hi,_,hij,hz₁,hz₂⟩ := hz'
      obtain ⟨_,_,_,ht₁,ht₂⟩ := ht
      have h₂ : Compact G z t N R := corners hd hl hv hg hp hct
        (ReachControl.trans ⟨_,ha.walk⟩ hr') hi hij hz₁ hz₂ ht₁ ht₂ hN hn hc
      have h₃ := ih _ (Finset.erase_ssubset hmem) ha (hr'.trans ⟨_,hct.walk⟩)
        ((hs.right hz).right hct) h'
      apply ((h₁.join h₂).join h₃).enlarge
      have he' := Finset.card_erase_add_one hmem
      rw [← he']
      exact le_of_eq (by ring)
    · exact (no_break hd hl hv hg hw hr hs he hN hn hb).enlarge
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end VASS.Ordinary.Raw.Plane
