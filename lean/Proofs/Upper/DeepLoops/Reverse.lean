import Proofs.Upper.Periods.Theorem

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

theorem append (h : Schedule G f p a q w k) (g : Schedule G f q c r v m) :
    Schedule G f p (a ++ c) r (w ++ v) (k+m) := by
  induction h with
  | nil => simpa using g
  | edge ha _ ih =>
    rw [add_assoc];exact .edge ha (ih g)
  | loop hc he _ ih =>
    rw [List.append_assoc,add_assoc _ _ m];exact .loop hc he (ih g)

theorem reverse (h : Schedule G f p a q w k) :
    Schedule (back G) (-f) q (back a) p (back w) k := by
  induction h with
  | nil => exact .nil _
  | @edge e a q w k ha _ ih =>
    rw [back_cons,back_cons,add_comm]
    exact ih.append (.edge (back_mem ha) (.nil _))
  | @loop p a q w k c n hc he _ ih =>
    have h' : n = 1 ∨ Linear.Aligned (-f) (effect (back c)) := by
      rcases he with h|h
      · exact .inl h
      right
      intro i
      have := h i
      rw [Pi.neg_apply,effect_back]
      omega
    have g := ih.append (.loop hc.reverse h' (.nil _))
    rw [back_append,back_copies,add_comm (c.length+1)]
    simpa only [List.append_nil,add_zero,back_length] using g

end Schedule
end VASS.Ordinary.Raw.Plane
