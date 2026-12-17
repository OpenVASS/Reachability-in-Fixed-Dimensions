import Proofs.Upper.SingleTape.Program
import Proofs.Upper.SingleTape.Realize

/-! One deterministic single-tape machine per fixed counter program.
The input length and the running time need not be known when choosing
the control, tape layout or transition function. -/

namespace VASS.SingleTape

open Printer

theorem simulation_time (r n t : ℕ) :
    1 + t * allowance r (n+t) ≤ (rate r + 1) * (n+t+2)^2 := by
  let N := n+t+2
  have h : 1 ≤ N*N := Nat.mul_pos (by unfold N; omega) (by unfold N; omega)
  have ht : t ≤ N := by unfold N; omega
  rw [Nat.add_mul,Nat.one_mul,Nat.pow_two,Nat.add_comm 1]
  apply Nat.add_le_add _ h
  unfold allowance
  rw [Nat.mul_comm t,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ht

theorem linked_decision {f : Table} {m r : ℕ} {w : Word} {t : ℕ} {b : Bool}
    (hf : Fits f m r)
    (h : Steps f t 0 m (fun _ => 0) (fun _ => 0) w [] [b]) :
    ∃ y, Executes (network f m r).compile ((rate r + 1) * (w.length+t+2)^2)
      ⟨blank,cells (inputBits w ++ [true])⟩ b y := by
  obtain ⟨x,hx,hs⟩ := prepare_input r (w.length+t) w (Nat.le_add_right ..)
  have hp := (network f m r).step none hx
  obtain ⟨y,hy,_⟩ := network_steps hf h false hs (fun l => by simp)
  rw [show location m m (lastBit false [b]) = .inr b by simp [location,lastBit]] at hy
  exact ⟨y,(hp.seq hy).more (simulation_time r w.length t)⟩

theorem realize_code (p : Code) :
    ∃ (q C : ℕ) (M : TapeMachine q), ∀ {w : Word} {b : Bool} {t : ℕ},
      Run p t [] [] w [] [b] → M.answers w (C * (w.length + t + 2)^2) b := by
  obtain ⟨f,hf,hm⟩ := link p
  obtain ⟨r,hr⟩ := register_bound f p.size
  have hfit : Fits f p.size r := ⟨hm,hr⟩
  obtain ⟨q,M,hM⟩ := VASS.SingleTape.realize (network f p.size r).compile
  refine ⟨q,rate r + 1,M,?_⟩
  intro w b t h
  have hd : Valid [] 0 (fun _ => 0) := ⟨.nil,by simp,fun _ _ => rfl⟩
  obtain ⟨y,hy⟩ := linked_decision hfit (h.steps hd rfl hf)
  exact hM w b _ y hy

theorem tape_of_code (k : ℕ) (hk : 3 ≤ k) (L : Word → Prop)
    (h : ∃ (p : Code) (c : ℕ), ∀ w, ∃ b : Bool,
      Run p (timeBound k c w.length) [] [] w [] [b] ∧ (L w ↔ b = true)) :
    TapeTime k L :=
  tape_of_compiler realize_code k hk L h

end VASS.SingleTape
