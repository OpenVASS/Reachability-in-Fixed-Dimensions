import Proofs.Upper.LineBound.Local
import Proofs.Upper.LineBound.Theorem
import Proofs.Upper.Base.Plain

namespace VASS.Ordinary.Raw

open Chain Rounding Journey
variable {d L M N B D E F K T X R H p q r b n : ℕ} {J U : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {σ : ℤ}

theorem Compact.plain {P : Sheet d} (hd : d ≤ N)
    (h : P.Plain J (2^N)) (hc : P.count ≤ N) :
    Compact J.graph J.start J.finish N R := by
  obtain ⟨_,hf,ho,hx,hy⟩ := h.size
  obtain ⟨k,hk⟩ := h.holds
  have he := Gap.exp_mono (Nat.le_add_left N R)
  refine ⟨_,Reward.Range.flexible hd hc hf (fun i => (ho i).trans he)
    (fun i => (hx i).trans he) (fun i => (hy i).trans he) hk,?_⟩
  intro v hv hv'
  have hh := Local.extract hk hv
  obtain ⟨w,hw,_⟩ := h.restore _ _ _ (portLimit R) (Nat.pow_pos (by decide))
    hh (fun i => hv' (.inr (.inr i)))
  exact ⟨_,hw⟩

theorem Compact.shape (hN : 0 < N) (hd : d ≤ N) (hv : BoundUpdates G b)
    (hs : Line.shape G x.pc y.pc b u c v) (hb : Line.dataSize b ≤ 2^N)
    (hw : Run G x (u ++ copies c n ++ v) y) :
    Compact G x y N R := by
  cases n with
  | zero =>
    obtain ⟨hl,p,hu,_,hv'⟩ := hs
    have hs' : Line.shape G x.pc y.pc b u [] v :=
      ⟨by simp only [List.length_nil];omega,p,hu,.nil _,hv'⟩
    exact Compact.plain (J := ⟨G,[],x,y⟩) hd
      (Line.plain_of (n := 0) hs' hv hb (by simpa [copies_succ] using hw)) hN
  | succ n =>
    exact Compact.plain (J := ⟨G,[],x,y⟩) hd (Line.plain_of hs hv hb hw) hN

theorem compact_line : CompactLine := by
  intro d G w x y L N R hd hl hv hk hw hN hd' M hb
  obtain ⟨u,c,v,n,hs,hw'⟩ := Line.polynomial_line G w x y L hd hl hv hk hw
  have hL : L ≤ Line.lineSize L := by unfold Line.lineSize Line.middleSize;dsimp;omega
  exact Compact.shape hN hd' (fun _ h i => (hv _ h i).trans hL) hs hb hw'

end VASS.Ordinary.Raw
