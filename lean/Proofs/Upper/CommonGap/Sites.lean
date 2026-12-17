import Proofs.Upper.CommonGap.Ticket
import Proofs.Upper.CommonGap.Budget
import Proofs.Upper.Accounting.Uniform

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel
variable {I J : Type} {d n a b c e g k l u X Y H : ℕ} {f : Finset ℕ} {Y₀ : Site d}
    {P R W K S Q T B A D L V U M E t r i j : ℕ}

theorem Params.cost (h : Params a L W k B R) (ha : 3 ≤ a) (hd : d ≤ L) (hc : c ≤ a) :
    (B+1)*elementary c d+B ≤ B^(elementary a L) := by
  have hb := h.base
  have hh := ((elementary_mono c hd).trans (Budget.elementary_index hc L)).trans h.degree
  have h₁ : B+2 ≤ B*B :=
    (show B+2 ≤ 2*B by omega).trans (Nat.mul_le_mul_right B (by omega))
  calc
    _ ≤ (B+1)*B+B := Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _
    _ = (B+2)*B := by ring
    _ ≤ B*B*B := Nat.mul_le_mul_right B h₁
    _ = B^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) ((show 3 ≤ L+a by omega).trans (elementary_ge ..))

theorem sites : ∃ e, ∀ {d a L W k B R : ℕ},
    e ≤ a → d ≤ L → Params a L W k B R →
    let X := B^(elementary a L)
    let S := unit R W
    let Q := quota R W
    ∃ T, Scale (X^(k+1)) R W S Q T ∧
      ∀ Y : Site d, Y.Ready L → Avoids Y.risks B R →
        ∃ (n : ℕ) (P : Pool d n) (x : Row d), Ticket Y P x X S T Q := by
  obtain ⟨c,hc⟩ := pool_scale
  obtain ⟨b,hb⟩ := return_bits
  refine ⟨c+b+3,?_⟩
  intro d a L W k B R ha hd h X S Q
  let M := 2^(B+1)
  let E := accuracy S
  let K := multiplier d L L M E
  let U := pieceSize d L L M + returnSize d L L M E
  have hl := h.base
  obtain ⟨hp,_,hr⟩ := h.enough
  have h₁ := h.cost (by omega) hd (show c ≤ a by omega)
  have h₂ := h.cost (by omega) hd (show b ≤ a by omega)
  have h₃ : L ≤ B := by omega
  have h₄ : 2 ≤ B := by omega
  obtain ⟨_,_,hu,_⟩ := hb d L L M B h₄ h₃ h₃ le_rfl
  have h₅ : pieceSize d L L M*L ≤ 2^X := by
    apply (Nat.mul_le_mul hu (h₃.trans (Gap.exp B))).trans
    rw [← pow_add]
    exact Gap.exp_mono h₂
  have hX : X ≤ X^(k+1) := by
    have hx : 0 < X := Nat.pow_pos (by omega)
    simpa using Nat.pow_le_pow_right hx (show 1 ≤ k+1 by omega)
  obtain ⟨t,ht,_,hs,_,hv,hw⟩ := hc d L L B _ R W h₄ h₃ h₃ hp
    ((Nat.le_add_right ..).trans (h₁.trans hX)) (by omega) h.room
  have h₆ : L ≤ S := (h₃.trans hp).trans ((Gap.exp _).trans ht.data)
  exact ⟨t*K,ht,fun Y hy hf => Y.ticket (K := K) (U := U) (E := E) (M := M) (t := t)
    hy hf ht h₆ hr rfl rfl rfl rfl rfl hs h₅ hv hw⟩

end VASS.Ordinary.Raw.Terminal
