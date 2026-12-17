import Statements.LastSupply
import Proofs.Upper.ThinBranches.Theorem
import Proofs.Upper.OuterGroups.Theorem
import Proofs.Upper.MixedRoute.Cost
import Proofs.Upper.RankStep.Change

/-! Keep the information on each visit through joins and cost
increases. At full rank a frame on a containing hyperplane is a
frame on the actual cycle space. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping

variable {d P r K N : ℕ} {H : Space d} {Z : Journey d} {s : Chain d}

theorem LastData.enlarge (h : LastData Z H P K) (he : K ≤ N) : LastData Z H P N :=
  h.imp_left (fun hf => hf.enlarge he)

theorem LastReady.enlarge (hs : LastReady r P K s) (he : K ≤ N) :
    LastReady r P N s := by
  induction s with
  | visit Z => exact ⟨hs.1.enlarge he,hs.2.1,fun h => (hs.2.2 h).enlarge he⟩
  | bridge => exact fun i => (hs i).trans he
  | join _ _ ih jh => exact ⟨hs.1,ih hs.2.1,jh hs.2.2⟩

theorem Ready.lastReady (hs : Ready H K s) (hh : dimension H = r+1) :
    LastReady r P K s := by
  induction s with
  | visit Z =>
    obtain ⟨hu,_,hr | ⟨V,_,hv,hf⟩⟩ := hs
    · exact ⟨hu,by omega,fun h => by omega⟩
    have hd : dimension V = r := by omega
    refine ⟨hu,(dim_le hf.space).trans_eq hd,fun e => .inl ?_⟩
    rw [equal_space hf.space (hd.trans e.symm).le]
    exact hf
  | bridge => exact hs
  | join _ _ ih jh => exact ⟨hs.1,ih hs.2.1,jh hs.2.2⟩

end VASS.Ordinary.Raw.Terminal.Outer

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Linear Linear.Ordered Linear.Grouping Bounds Outer

variable {d r b L K N P M R E U l n m q : ℕ} {F Z : Journey d} {H : Space d} {s t : Chain d}
  {G w : List (Arc d)} {x y z : Config d} {A : Middle d} {T : Track d l} {I : Panel d l q}
  {f : Fin l → Row d} {a : Fin l → Fin q → ℕ}

def Piece (r P K n : ℕ) (G : List (Arc d)) (x y : Config d) :=
  ∃ s : Chain d, LastReady r P K s ∧ s.Represents G x y ∧ s.size ≤ n

theorem Piece.join (hs : Piece r P K n G x y) (ht : Piece r P K m G y z) :
    Piece r P K (n+m) G x z := by
  obtain ⟨s,hs,hp,hn⟩ := hs
  obtain ⟨t,ht,hq,hm⟩ := ht
  exact ⟨s.join t,⟨hp.last.trans hq.first.symm,hs,ht⟩,Chain.bind hp hq,Nat.add_le_add hn hm⟩

theorem Piece.enlarge (h : Piece r P K n G x y) (hk : K ≤ N) (hn : n ≤ m) :
    Piece r P N m G x y := by
  obtain ⟨s,hs,hp,hl⟩ := h
  exact ⟨s,hs.enlarge hk,hp,hl.trans hn⟩

theorem Piece.trim (ht : Piece r P K n F.graph F.start F.finish)
    (hc : n ≤ 2*(P+1)+2) (hn : n ≤ N) (hk : K ≤ N) : TrimAt r F P N := by
  obtain ⟨s,hs,hp,hl⟩ := ht
  exact ⟨s,hs.enlarge hk,hp,(Chain.above_le _ _).trans
    (hl.trans (hc.trans (Nat.le_add_right ..))),hl.trans hn⟩

theorem TrimAt.mono (ht : TrimAt r F P K) (he : K ≤ N) : TrimAt r F P N := by
  obtain ⟨t,hv,hr,hc,hl⟩ := ht
  exact ⟨t,hv.enlarge he,hr,hc,hl.trans he⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
