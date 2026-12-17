import Proofs.Upper.Multiple.Minor

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}

theorem pick_pos (h : 0 < effect cs.flatten i) :
    ∃ c ∈ cs, 0 < effect c i := by
  induction cs with
  | nil => simp at h
  | cons c cs ih =>
    rw [List.flatten_cons,effect_append] at h
    by_cases he : 0 < effect c i
    · exact ⟨c,List.mem_cons_self,he⟩
    obtain ⟨u,hu,h⟩ := ih (by omega)
    exact ⟨u,List.mem_cons_of_mem _ hu,h⟩

theorem pick_neg (h : effect cs.flatten i < 0) :
    ∃ c ∈ cs, effect c i < 0 := by
  induction cs with
  | nil => simp at h
  | cons c cs ih =>
    rw [List.flatten_cons,effect_append] at h
    by_cases he : effect c i < 0
    · exact ⟨c,List.mem_cons_self,he⟩
    obtain ⟨u,hu,h⟩ := ih (by omega)
    exact ⟨u,List.mem_cons_of_mem _ hu,h⟩

def sameSign (x y : ℤ) := (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)

theorem pick (h : effect cs.flatten i ≠ 0) :
    ∃ c ∈ cs, sameSign (effect c i) (effect cs.flatten i) := by
  rcases lt_or_gt_of_ne h with he|he
  · obtain ⟨c,hc,h₁⟩ := pick_neg he
    exact ⟨c,hc,.inr ⟨h₁,he⟩⟩
  · obtain ⟨c,hc,h₁⟩ := pick_pos he
    exact ⟨c,hc,.inl ⟨h₁,he⟩⟩

theorem sameSign.scale (he : sameSign (z₁ i) (z₂ i))
    (hh : area i j z₁ z₂ = 0) :
    ((z₂ i).natAbs : ℤ) * z₁ j = (z₁ i).natAbs * z₂ j := by
  unfold area at hh
  rw [mul_comm (z₁ j)] at hh
  rcases he with ⟨h,g⟩ | ⟨h,g⟩
  · rw [Int.natAbs_of_nonneg h.le,Int.natAbs_of_nonneg g.le];omega
  · rw [show ((z₁ i).natAbs : ℤ) = -z₁ i by omega,show ((z₂ i).natAbs : ℤ) = -z₂ i by omega,
      neg_mul,neg_mul];omega

theorem pick_independent (he : area i j z₁ (effect cs.flatten) ≠ 0) :
    ∃ c ∈ cs, area i j z₁ (effect c) ≠ 0 := by
  by_contra! h
  apply he
  clear he
  induction cs with
  | nil => simp [area]
  | cons c cs ih =>
    have h₁ := h c List.mem_cons_self
    have h₂ := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    unfold area at *
    rw [List.flatten_cons,effect_append,effect_append,mul_add,mul_add]
    omega

end VASS.Ordinary.Raw.Plane
