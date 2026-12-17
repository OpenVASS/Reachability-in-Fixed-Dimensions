import Statements.Scheme
import Proofs.Upper.Base.Theorem

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}

theorem Scheme.mono (h : Scheme H x y m) (he : H ⊆ G) : Scheme G x y m := by
  induction h with
  | power hs hw =>
    obtain ⟨hl,r,hu,hc,hv⟩ := hs
    exact .power ⟨hl,r,hu.mono he,hc.mono he,hv.mono he⟩ (hw.mono he)
  | join _ _ ih jh => exact ih.join jh

theorem Scheme.positive (h : Scheme G x y m) : 0 < m := by
  induction h with
  | power => omega
  | join _ _ ih _ => omega

theorem Flat.mono (h : Flat H x y B) (he : H ⊆ G) : Flat G x y B := by
  obtain ⟨m,hl,hs⟩ := h
  exact ⟨m,hl,hs.mono he⟩

theorem Flat.weaken (h : Flat G x y B) (he : B ≤ M) : Flat G x y M := by
  obtain ⟨m,hl,hs⟩ := h
  exact ⟨m,hl.trans he,hs⟩

theorem Flat.append (h : Flat G x y B) (g : Flat G y z M) : Flat G x z (B+M) := by
  obtain ⟨m,hl,hs⟩ := h
  obtain ⟨n,hm,ht⟩ := g
  exact ⟨m+n,Nat.add_le_add hl hm,hs.join ht⟩

theorem Flat.of_power (hs : Line.shape G x.pc y.pc b u c v)
    (hw : Run G x (u ++ copies c n ++ v) y) : Flat G x y (b+1) :=
  ⟨_,le_rfl,.power hs hw⟩

theorem Flat.fixed (h : Run G x w y) : Flat G x y (w.length+1) := by
  have hs : Line.shape G x.pc y.pc w.length w [] [] :=
    ⟨by simp,y.pc,h.walk,.nil _,.nil _⟩
  exact Flat.of_power (n := 0) hs (by simpa using h)

theorem Flat.edge {a : Arc d} (ha : a ∈ G) (hf : a.Fires x y) :
    Flat G x y 2 := Flat.fixed (.single ha hf)

theorem Flat.nil (G : List (Arc d)) (x : Config d) : Flat G x x 1 :=
  Flat.fixed (.nil _)

end VASS.Ordinary.Raw
