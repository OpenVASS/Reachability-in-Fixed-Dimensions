import Proofs.Upper.TapeCode.Code

namespace VASS.Ordinary.Raw.Reward.Layers.Panel

open Chain Linear Journey
variable {d N R B : ℕ} {P : Panel d} {X Y : Stocking d} {z : Key → ℕ}

def rhs (P : Panel d) : Rows d → ℤ
  | .inl i => (P.entry i).cost
  | .inr (.inl i) => (P.exit i).cost
  | .inr (.inr i) => (P.move i).cost

theorem exact_data (he : P.Accepts X Y z) (j : Rows d) :
    Linear.read (matrix P j) (data P X Y z) = rhs P j := by
  rcases j with i|i|i
  · rw [entry_eq,rhs]
    change (X i : ℤ) - (↑(((X i : ℤ) - (P.entry i).val z).toNat) : ℤ) -
      Linear.read (P.entry i).weights z = _
    have := (he i).1
    unfold Affine.val at *
    omega
  · rw [exit_eq,rhs]
    change (Y i : ℤ) - (↑(((Y i : ℤ) - (P.exit i).val z).toNat) : ℤ) -
      Linear.read (P.exit i).weights z = _
    have := (he i).2.1
    unfold Affine.val at *
    omega
  · rw [move_eq,rhs]
    change -(X i : ℤ) + (Y i - Linear.read (P.move i).weights z) = _
    have hh := (he i).2.2
    unfold Affine.val at hh
    omega

theorem extract (he : P.Accepts X Y z) {v : Vars d → ℕ}
    (hs : (code P X Y z).Same v) :
    P.Accepts (input v) (output v) (values v) := by
  have ha (j) : Linear.read (matrix P j) v = rhs P j := (hs j).trans (exact_data he _)
  intro i
  have h₁ := ha (.inl i)
  have h₂ := ha (.inr (.inl i))
  have h₃ := ha (.inr (.inr i))
  rw [entry_eq,rhs] at h₁
  rw [exit_eq,rhs] at h₂
  rw [move_eq,rhs] at h₃
  unfold Affine.val
  omega

theorem panel_rule : PanelRule := by
  intro d G x y P z N R hd hp he hw
  refine ⟨code P x.stock y.stock z,⟨?_,?_,fits (Nat.pow_pos (by decide)) hp,?_,rfl,rfl⟩,?_⟩
  · change Fintype.card (Vars d) ≤ _
    simp only [Vars,Key,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
    omega
  · change Fintype.card (Rows d) + d ≤ _
    simp only [Rows,Fintype.card_sum,Fintype.card_fin]
    omega
  · intro r
    dsimp only [code]
    rw [exact_data he]
    refine le_trans (b := 2^N) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    rcases r with i|i|i
    · exact (hp i).2.1.1
    · exact (hp i).2.2.1
    · exact (hp i).1.1
  · intro v hv _
    exact hw _ _ _ (extract he hv)

end VASS.Ordinary.Raw.Reward.Layers.Panel
