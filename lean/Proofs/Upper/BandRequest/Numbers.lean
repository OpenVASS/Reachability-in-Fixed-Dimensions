import Proofs.Upper.BandRequest.Loss

/-! All dependence on the band and its copy count is in the size
cutoff. The remaining precision can be fixed before the first band. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset Edits Linear.Edit Shorten
open scoped Classical

variable {d k h t p q r L M R B H m n P N C : ℕ} {I J K U : Type}
    {G w y z : List (Arc d)} {S : Finset (Fin d)} {E : Band} {X : Place d}
    {D : K → Shorten.Slot d I} {A : I → U → ℤ} {V : K → ℕ}
    {W : Shorten.Inventory d K U} {Y : K → ℕ → Place d} {b : List (I → ℤ)}
    {a a' : K} {i : Fin d} {j : I} {c : I → ℤ} {e : Pattern d}
    {F : Shorten.Slot d I} {v : List (Arc d)} {g : Arc d → ℤ}
    {x : Row d}
    {s l u o α β : ℕ}

theorem toll_bound (hM : E.scale*M ≤ N) (ha : E.scale*α ≤ N)
    (hb : E.scale*β ≤ 5*N) :
    toll E M N α β ≤ (14+17*E.edge)*N := by
  rw [toll,Nat.mul_left_comm E.scale 2]
  calc
    _ ≤ 2*N + 12*N + 12*E.edge*N + E.edge*(5*N) := by gcongr
    _ = _ := by ring

theorem all_costs (hM : E.scale*M ≤ N) (ha : E.scale*α ≤ N)
    (hb : E.scale*β ≤ 5*N) (ho : E.scale*o ≤ N) (hu : E.scale*E.budget ≤ N)
    (d l : ℕ) :
    d * toll E M N α β + E.scale*(o + l*(E.edge*β)) + E.scale*(M+E.budget) ≤
      factor d l E.edge * N := by
  rw [Nat.mul_add E.scale o,Nat.mul_add E.scale M,Nat.mul_left_comm E.scale l,
    Nat.mul_left_comm E.scale E.edge]
  calc
    _ ≤ d * ((14+17*E.edge)*N) + (N + l*(E.edge*(5*N))) + (N+N) := by
      have ht := toll_bound hM ha hb
      gcongr
    _ = _ := by unfold factor; ring

theorem sufficient (hp : Edits.threshold α C * factor d l E.edge + 6 ≤ E.scale)
    (hN : 0 < N) (hb : E.scale*β ≤ 5*N) (hu : u + β = N)
    (hz : n ≤ factor d l E.edge * N) :
    Edits.threshold α C * n < E.scale * u := by
  have h₁ := Nat.mul_le_mul_right N hp
  rw [Nat.add_mul,Nat.mul_assoc] at h₁
  have h₂ : E.scale * (u+β) = E.scale*N := congrArg _ hu
  rw [Nat.mul_add] at h₂
  have h₃ := Nat.mul_le_mul_left (Edits.threshold α C) hz
  omega

variable [Fintype I] [Fintype K]

theorem Table.sufficient (hc : Table E k h D A W V Y b)
    (hp : E.Priced d (Fintype.card (K × Fin d)) (Fintype.card I) C)
    (hf : E.scale * failures E D W ≤ W.amount)
    (hn : E.required (Fintype.card I) * original D A W V < W.amount) :
    Edits.threshold (Fintype.card (K × Fin d)) C *
      (d * toll E (∑ a, V a) W.amount (failures E D W) (lostUnits E h W Y b) +
        E.scale*(normI (W.obs D A) + Fintype.card I*(E.edge*lostUnits E h W Y b)) +
        E.scale*cap E V) < E.scale * volume h Y b := by
  obtain ⟨hs,hb,-⟩ := hc.sized.required (Fintype.card I)
  obtain ⟨ho,-,hm,hv⟩ := original_le D A W V
  have hl := hc.lost hf hn
  apply Tiles.sufficient hp.scale (Nat.zero_lt_of_lt hn) hl hc.amount
  exact all_costs ((Nat.mul_le_mul hs hm).trans hn.le) hf hl
    ((Nat.mul_le_mul hs hv).trans hn.le)
    ((hb.trans (Nat.le_mul_of_pos_right _ ho)).trans hn.le) _ _

end VASS.Ordinary.Travel.Pricing.Tiles
