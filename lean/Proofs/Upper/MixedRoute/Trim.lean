import Statements.FiveInterval
import Proofs.Upper.MixedRoute.Cost
import Proofs.Upper.OuterNative.Theorem

/-! Compare the two formats for next-rank visits. A framed
replacement already has everything needed for a final scan. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear Linear.Ordered Linear.Grouping

variable {d N K L P B l n : ℕ} {F : Journey d} {s : Chain d} {H : Space d}

theorem increase_native (h : Outer.NativeReady 4 K s) (he : K ≤ N) :
    Outer.NativeReady 4 N s := by
  induction s with
  | visit => exact ⟨h.1.enlarge he,h.2⟩
  | bridge => exact fun i => (h i).trans he
  | join _ _ ih jh => exact ⟨h.1,ih h.2.1,jh h.2.2⟩

theorem forget_frame (h : Outer.Ready H K s) (hh : dimension H = 5) (he : K ≤ N) :
    Outer.NativeReady 4 N s := by
  induction s with
  | visit Z =>
    obtain ⟨hu,_,hr⟩ := h
    refine ⟨hu.enlarge he,?_⟩
    rcases hr with hr | ⟨V,_,hv,hz⟩
    · omega
    exact (dim_le hz.space).trans (by omega)
  | bridge => exact fun i => (h i).trans he
  | join _ _ ih jh => exact ⟨h.1,ih h.2.1,jh h.2.2⟩

theorem Trim.mono (ht : Trim F P K) (he : K ≤ N) : Trim F P N := by
  obtain ⟨t,hv,hr,hc,hl⟩ := ht
  exact ⟨t,increase_native hv he,hr,hc,hl.trans he⟩

theorem trim_native (ht : Outer.NativeReplacement F.graph F.start F.finish 4 K n s)
    (hc : n ≤ 2*(P+1)+2) (hn : n ≤ N) (hk : K ≤ N) : Trim F P N :=
  ⟨s,increase_native ht.ready hk,ht.represents,
    ht.high.trans (hc.trans (Nat.le_add_right ..)),ht.leaves.trans hn⟩

theorem trim_framed {C : Finset (Stock d)} {D : ℕ → Finset (Space d)}
    (hC : SpanCatalogue d P C D) (hh : dimension H = 5)
    (ht : Outer.Replacement F.graph F.start F.finish H K n
      (C.card.choose (dimension H - 1) + 4) s)
    (hn : n ≤ N) (hk : K ≤ N) : Trim F P N := by
  have hc := ht.high.trans (Outer.count_le hC H)
  rw [hh] at hc
  exact ⟨s,forget_frame ht.ready hh hk,ht.represents,
    hc.trans (Nat.le_add_left ..),ht.leaves.trans hn⟩

theorem raise_track {T : Track d l} {G : List (Arc d)} {x y : Config d} {w : List (Arc d)}
    (ht : T.Realizes G x w y H B) (hb : B ≤ P) : T.Realizes G x w y H P :=
  { ht with
    length := fun i => (ht.length i).trans hb
    updates := fun i e he j => (ht.updates i e he j).trans hb }

end VASS.Ordinary.Raw.Terminal.Mixed
