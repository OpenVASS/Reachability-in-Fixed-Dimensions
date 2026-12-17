import Statements.Assembled
import Proofs.Upper.Assembly.Initialize

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

noncomputable section

variable {d h l r N M S T Q D P R W : ℕ}

namespace Assembly

open scoped Classical

variable {A : Assembly d h} {i j : Fin h} {b : Bool} {x y : A.X → ℝ}
variable {K : ℕ} {j' : Fin (h+1)} {n : (i : Fin h) → Fin (A.size i) → Fin (A.width i) → ℝ}
    {z : (i : Fin h) → Fin (A.size i+1) → Stock d} {E : Fin h → ℝ}

theorem card_sigma {α : Type} {β : α → Type} [Fintype α] [∀ i, Fintype (β i)]
    (hc : ∀ i, Fintype.card (β i) ≤ K) :
    Fintype.card (Sigma β) ≤ Fintype.card α * K := by
  rw [Fintype.card_sigma]
  simpa using sum_le_card_nsmul univ (fun i => Fintype.card (β i)) K (fun i _ => hc i)

theorem level_card {J : Finset (Fin d)} : Fintype.card J ≤ d := by
  exact (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le

theorem Size.priv (ha : A.Size K R) : Fintype.card A.Private ≤ h*(2*K) := by
  conv_rhs => rw [← Fintype.card_fin h,← Fintype.card_bool]
  apply card_sigma
  intro i
  exact card_sigma (fun b => (ha.sides i b).1)

theorem Size.vars (ha : A.Size K R) : Fintype.card A.X ≤ (h+1)*K + h*(2*K) := by
  rw [Fintype.card_sum]
  apply Nat.add_le_add _ ha.priv
  exact (card_sigma (β := fun j => (A.gap j).X) (fun j => (ha.gaps j).1)).trans
    (by simp)

theorem Size.rows (ha : A.Size K R) : Fintype.card A.Rows ≤ (h+1)*K + h*d := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.add_le_add_right ((card_sigma (β := fun j => (A.gap j).R)
    (fun j => (ha.gaps j).2)).trans (by simp)) _

theorem marks (A : Assembly d h) : Fintype.card A.Marks ≤ h*(2*d) := by
  conv_rhs => rw [← Fintype.card_fin h,← Fintype.card_bool]
  apply card_sigma
  exact fun _ => card_sigma (fun _ => level_card)

theorem Size.tests_card (ha : A.Size K R) (i : Fin h) :
    Fintype.card (A.Tests i) ≤ 2*K := by
  rw [← Fintype.card_bool]
  exact card_sigma (fun b => (ha.sides i b).2)

theorem Size.inner_card (ha : A.Size K R) (i : Fin h) :
    Fintype.card (Family.Private d (A.size i) (A.width i)) +
    Fintype.card (Visits.Equations Empty d (A.size i)) +
    Fintype.card (Visits.Outputs (A.Tests i) (A.slot i).active (A.size i) (A.width i)) ≤
    12*(K*K) := by
  obtain ⟨hs,hc⟩ := ha.slots i
  have hd := ha.dim
  have h₁ := Nat.mul_le_mul hs hc
  have h₂ := Nat.mul_le_mul hs hd
  have h₃ := Nat.mul_le_mul (Nat.succ_le_succ hs) hd
  have h₄ := Nat.mul_le_mul (Nat.succ_le_succ hs) ((level_card (J := (A.slot i).active)).trans hd)
  have h₅ := ha.tests_card i
  have h₆ := Nat.le_mul_of_pos_left K ha.pos
  simp only [Family.Private,Visits.Equations,Visits.Outputs,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_empty]
  simp only [Nat.succ_mul] at h₃ h₄
  simp only [Nat.add_mul (A.size i) 1,one_mul]
  omega

theorem Size.extent (ha : A.Size K R) : A.system.extent ≤ envelope K := by
  have hc : ∀ i, Fintype.card (Family.Private d (A.size i) (A.width i)) +
      Fintype.card (Visits.Equations Empty d (A.size i)) +
      Fintype.card (Visits.Outputs (A.Tests i) (A.system.part i).active (A.size i) (A.width i))
      ≤ 12*(K*K) := ha.inner_card
  have hz : A.system.extent ≤ (h+1)*K+h*(2*K) + ((h+1)*K+h*d) + h*(2*d) +
      h*(12*(K*K)) := by
    apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha.vars ha.rows) (marks A))
    conv_rhs => rw [← Fintype.card_fin h,← card_univ,← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun i _ => hc i)
  apply hz.trans
  have hk := ha.count
  have hd := ha.dim
  have h₁ := Nat.mul_le_mul (Nat.succ_le_succ hk) (le_refl K)
  have h₂ := Nat.mul_le_mul hk hd
  have h₃ := Nat.mul_le_mul_right K hk
  have h₄ := Nat.mul_le_mul_right (K*K) hk
  have h₅ := Nat.le_mul_of_pos_left K ha.pos
  have h₆ := Nat.le_mul_of_pos_left (K*K) ha.pos
  rw [Nat.succ_mul,Nat.succ_mul] at h₁
  rw [Nat.add_mul _ 1,one_mul]
  simp only [Nat.mul_left_comm h 2,Nat.mul_left_comm h 12]
  rw [envelope,show K^3 = K*(K*K) by ring]
  omega

theorem cubic (hp : 0 < K) : 2*K+1+K ≤ envelope K := by
  have h₅ := Nat.le_mul_of_pos_left K hp
  have h₆ := Nat.le_mul_of_pos_left (K*K) hp
  rw [envelope,show K^3 = K*(K*K) by ring]
  omega

theorem Size.exponent (ha : A.Size K R) : coeff K ≤ 2^(envelope K) := by
  have he : 2*K+1 ≤ 2^(2*K+1) := Nat.lt_two_pow_self.le
  apply (Nat.mul_le_mul_right (2^K) he).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (cubic ha.pos)

end Assembly
end
end VASS.Ordinary.Raw.Terminal
