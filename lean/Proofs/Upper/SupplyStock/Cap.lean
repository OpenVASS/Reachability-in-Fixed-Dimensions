import Proofs.Upper.SupplyStock.Omit

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {bs fs gs hs : List (Visit d P)} {l k j e f g : ℕ}
    {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : List (Stock d)}

theorem Regular.limit (h : Regular T K x cs) (hc : MassCap T x cs β)
    (hm : C ∈ cs) : travel T C.moves ≤ K * β := by
  obtain ⟨us,vs,rfl⟩ := List.append_of_mem hm
  have he := (h us C vs rfl).2
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have ht : us++[C] <+: us++C::vs := ⟨vs,by simp⟩
  simpa [add_assoc] using hc _ ht

theorem Regular.slow (h : Regular T K x cs) (hp : Ledger.Paid T x (moves cs))
    (hk : 1 ≤ K) (hn : cs.length ≤ n) (ht : T.Nonempty)
    (hc : MassCap T x cs β) (hb : β ≤ L * mass T x) :
    Easy T (pieces d n K L) x cs := by
  apply h.easy hp hk hn ht
  intro C hm
  apply (h.limit hc hm).trans
  apply (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg K)).trans
  rw [← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right ..))
    (mass_nonneg fun _ hi => hp.start hi)

theorem Regular.expenses (h : Regular T K x cs) (hc : MassCap T x cs β)
    (hi : i ∈ T) : expense (moves cs) i ≤ cs.length * (K * β) := by
  have hs := fun C (hm : C ∈ cs) => (le_travel hi C.moves).trans (h.limit hc hm)
  clear hc h
  induction cs with
  | nil => simp
  | cons C cs ih =>
    simp only [moves_cons,expense_append,Pi.add_apply,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add (hs C List.mem_cons_self) (ih fun D hD => hs D (List.mem_cons_of_mem C hD))

theorem Changes.cover (h : Changes R cs ds r) (hg : Regular T K x cs)
    (hc : MassCap T x cs β) (hn : cs.length ≤ n) (hb : 0 ≤ β)
    (hi : i ∈ T) (he : n * (K * β) ≤ w i) : expense r i + r.sum i ≤ 2*w i := by
  have h₀ : expense r i ≤ expense (moves cs) i := by
    have ha := h.account.2 i
    rw [expense_append,Pi.add_apply] at ha
    exact (le_add_of_nonneg_left (expense_nonneg _ _)).trans ha
  have h₁ := (h₀.trans (hg.expenses hc hi)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (mul_nonneg (Nat.cast_nonneg K) hb))
  linarith only [h₁,he,(abs_le.mp (Ledger.abs_sum r i)).2]

end Retain
end VASS.Ordinary.Raw.Terminal
