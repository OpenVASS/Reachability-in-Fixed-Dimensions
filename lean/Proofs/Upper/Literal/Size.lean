import Proofs.Upper.PortLength.Theorem

namespace VASS.Ordinary.Raw

open Chain

variable {d M B L R e P : ℕ} {J : Journey d}

theorem schemeCost_bound (hb : 6 ≤ B) : schemeCost B ≤ B^4 := by
  have hp : 0 < B := by omega
  have h := Nat.le_mul_of_pos_right B hp
  have h₁ : B + Line.dataSize B ≤ 6*(B*B) := by
    unfold Line.dataSize
    rw [mul_assoc 2 B]
    omega
  have h₂ := h₁.trans (Nat.mul_le_mul_right _ hb)
  rw [schemeCost,pow_succ B 3,pow_succ' B 2,sq]
  exact Nat.mul_le_mul_right _ h₂

theorem Flat.realizes (h : Flat J.graph J.start J.finish M)
    (hv : BoundUpdates J.graph M) (hd : d ≤ M) (hp : schemeCost M ≤ P) (R : ℕ) :
    ∃ A : Model d, A.Realizes J P R := by
  obtain ⟨m,hm,hs⟩ := h
  obtain ⟨A,hA⟩ := Scheme.ports (J := J) hs hm hv hd hp (R := R) le_rfl
  exact ⟨A,hA.realizes⟩

theorem Flat.small (h : Flat J.graph J.start J.finish M)
    (hv : BoundUpdates J.graph L) (hd : d ≤ L) (hb : 6 ≤ B)
    (hl : L ≤ B) (he : 0 < e) (hm : M ≤ B^e) (hp : e*4 ≤ P) (R : ℕ) :
    ∃ A : Model d, A.Realizes J (B^P) R := by
  have h₁ : B ≤ B^e := by
    simpa using Nat.pow_le_pow_right (show 0 < B by omega) (show 1 ≤ e from he)
  have h₂ := hl.trans h₁
  apply Flat.realizes (h.weaken hm) (fun _ g i => (hv _ g i).trans h₂) (hd.trans h₂)
  exact (schemeCost_bound (hb.trans h₁)).trans (by
    rw [← pow_mul];exact Nat.pow_le_pow_right (by omega) hp)

end VASS.Ordinary.Raw
