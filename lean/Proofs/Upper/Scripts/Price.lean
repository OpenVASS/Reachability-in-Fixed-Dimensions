import Proofs.Upper.Scripts.Decode

namespace VASS.Ordinary.Travel.Layer

variable {d p q r k m n L V l z : ℕ} {G w u v : List (Arc d)}
    {a : Arc d} {c : ℕ → Check d} {x : Row d} {j : Check d}
variable {s t b : List (Event d)} {f : Check d → List (Arc d)}


theorem encode_effect (k : ℕ) (s : List (Event d)) : effect (encode k s) = effect (bare s) := by
  induction s generalizing k with
  | nil => rfl
  | cons e s ih =>
    funext i
    cases e with
    | edge a => rw [encode,effect_cons,ih,bare_edge,effect_cons];rfl
    | stop j =>
      rw [encode,effect_cons,effect_cons,ih,bare_stop]
      simp [debit,refund]

theorem encode_cost (k : ℕ) (s : List (Event d)) : effort (bare s) ≤ effort (encode k s) := by
  induction s generalizing k with
  | nil => exact le_rfl
  | cons e s ih =>
    cases e with
    | edge a =>
      rw [encode,bare_edge,effort_cons,effort_cons]
      exact Nat.add_le_add le_rfl (ih k)
    | stop j =>
      rw [encode,bare_stop,effort_cons,effort_cons]
      exact (ih _).trans ((Nat.le_add_left ..).trans (Nat.le_add_left ..))

theorem original_walk (h : Script G p s q) :
    Walk (graph G (marks s).length (checklist s))
      (port 0 p) (encode 0 s) (port (marks s).length q) :=
  booked h (Nat.zero_le _) (by rw [Nat.sub_zero];exact booking s)

theorem check_routes : CheckRoutes := by
  intro d G p q s hs
  have hu := original_walk hs
  refine ⟨hu,?_⟩
  intro v hv
  obtain ⟨t,ht,rfl⟩ := decode hv
  have he := forced _ _ _ _ _ _ _ hv hu
  refine ⟨t,ht,?_,rfl,(encode_effect ..).symm,encode_cost ..⟩
  rw [← filtered 0 t,← filtered 0 s,he]

end VASS.Ordinary.Travel.Layer
