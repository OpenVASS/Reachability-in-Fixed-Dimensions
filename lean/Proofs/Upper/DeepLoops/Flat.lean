import Proofs.Upper.DeepLoops.Reverse

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}
variable {bs : List (List (List (Arc d)))} {e : Arc d}

open Travel

namespace Schedule


theorem endpoint (h : Walk G p w q) (g : Walk G p w r) : q = r := by
  induction h with
  | nil => cases g;rfl
  | cons _ _ ih => exact ih (Walk.cons_iff.mp g).2.2

theorem power (h : Walk G x.pc c x.pc) (hw : Run G x (copies c n) y) :
    Flat G x y (c.length+1) := by
  have hp := endpoint (h.copies n) hw.walk
  have hs : Line.shape G x.pc y.pc c.length [] c [] :=
    ⟨by simp,x.pc,.nil _,h,by rw [← hp];exact .nil _⟩
  exact Flat.of_power (n := n) hs (by simpa using hw)

theorem flat (h : Schedule G f p a q w k) (hp : p = x.pc) (hw : Run G x w y) :
    Flat G x y (2*k+1) := by
  induction h generalizing x with
  | nil =>
    cases hw
    exact .nil _ _
  | edge ha _ ih =>
    cases hw with
    | cons _ hf h =>
      exact ((Flat.edge ha hf).append (ih hf.2.1.symm h)).weaken (by omega)
  | @loop p a q w k c n hc _ _ ih =>
    obtain ⟨z,hu,hv⟩ := hw.cut
    subst p
    have hz := endpoint (hc.copies n) hu.walk
    exact ((power hc hu).append (ih hz hv)).weaken (by omega)

end Schedule
end VASS.Ordinary.Raw.Plane
