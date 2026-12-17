import Proofs.Upper.DeepLoops.Guards
import Proofs.Upper.DeepLoops.Flat

/-! From a control loop to a legal path scheme at the exact original
markings. Only coordinates active on cycles need large endpoints. -/

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}
variable {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

open Bounds

theorem deep_size (a : ℕ) : ∃ c, ∀ L, elementary a L * L ≤ elementary c L ∧
    2 * elementary a L + 1 ≤ elementary c L := by
  have h := elementary_start (id : ℕ → ℕ)
  have hb := h.elementary a
  exact (hb.mul h).pair (((Within.const 2).mul hb).add (.const 1))

theorem deep_loop : DeepLoop := by
  obtain ⟨a,ha⟩ := planar_schedule
  obtain ⟨c,hc⟩ := deep_size a
  refine ⟨c,?_⟩
  intro d G w x y L hd hl hv hg hw hp hf B hx hy
  have h : Walk G x.pc w x.pc := by nth_rw 2 [hp];exact hw.walk
  obtain ⟨v,u,k,hk,_,hs,he⟩ := ha G w x.pc L hd hl hv hg h
  have hs' : Schedule G (effect w) x.pc v y.pc u k := by rw [← hp];exact hs
  have hm : k*L ≤ B := (Nat.mul_le_mul_right L hk).trans (hc L).1
  have hu : Run G x u y := hs'.execute hv (fun i => by rw [he];exact hw.effect_eq i)
    (fun i hi => hm.trans (hx i hi)) (fun i hi => hm.trans (hy i hi)) hf
  exact (hs.flat rfl hu).weaken ((Nat.succ_le_succ (Nat.mul_le_mul_left 2 hk)).trans (hc L).2)

end VASS.Ordinary.Raw.Plane
