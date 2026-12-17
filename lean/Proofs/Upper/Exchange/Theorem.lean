import Proofs.Upper.Exchange.Gather

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset

theorem profile_reduction : ProfileReduction := by
  intro I _ n L d g A hg hA P hs
  obtain ⟨S,hS,he⟩ := options d hg
  choose a b h using fun i => he (A i) (hA i)
  let e := fun Q : Packet => score g Q.2.2 n
  have h₁ : ∑ i, e (mix S (b i)) ≤ ((load P*L : ℕ) : ℤ) := by
    apply (sum_le_sum fun i _ => (h i).cheap).trans
    unfold P
    rw [load_sum,sum_mul,Nat.cast_sum]
  have h₂ : (surplus (span n L) : ℤ) + ∑ i, e (mix S (b i)) < ∑ i, e (A i) := by
    change _ < ∑ i, score g (A i).2.2 n
    rw [← sum_gain g n univ A]
    rw [Int.natCast_add] at hs
    exact (add_le_add le_rfl h₁).trans_lt hs
  obtain ⟨f,hf,hh⟩ := exact_exchange (fun i => e (A i)) (fun i => e (mix S (a i)))
    (fun i => e (mix S (b i))) _ (fun i => (h i).bound) h₂
  let z := fun k => ∑ i, part (a i) (b i) (f i) k
  let X := fun i => put (A i) S (a i) (b i) (f i)
  refine ⟨∑ i ∈ kept f, A i,S,z,Inside.sum (fun i _ => (hA i).data.1),
    Limited.sum (fun i _ => (hA i).data.2) hf,hS,?_,?_⟩
  · unfold z P
    rw [load_sum,sum_comm]
    exact sum_le_sum fun i _ => (h i).mass (f i)
  · intro Q
    have hQ : Q = ∑ i, X i := (gather univ A S a b f).symm
    rw [hQ]
    refine ⟨Coincide.sum (fun i _ => (h i).coincide (f i)),?_⟩
    unfold X P
    rw [sum_gain,sum_gain]
    simp_rw [read_put]
    exact hh

end VASS.Ordinary.Raw.Reward.Layers
