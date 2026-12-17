import Proofs.Upper.SampleBlocks.Block

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Grouping

variable {d n k m D H : ℕ} {T R O U : Finset (Fin d)} {V : Space d}
    {x y z : Stock d} {p q u v w : List (Stock d)} {α β δ s M F J : ℝ} {i : Fin d}
    {f : Fin n → Stock d} {ρ : ℕ → Stock d} {a b : ℕ → ℝ}

theorem sample_blocks : SampleBlocks := by
  intro d n T x f q M F hp hm hw
  obtain ⟨a,ha⟩ := cover_blocks hw hp
  exact ⟨a,ha.sample hp hm,ha.ofFn⟩

theorem PricesAt.fixed (h : PricesAt T x f ρ s) (hi : i ∉ T) (t : ℕ) :
    ρ t i = ρ 0 i := by
  induction t with
  | zero => rfl
  | succ t ih => exact (h.2.1 t i hi).symm.trans ih

theorem priced_samples : PricedSamples := by
  intro d n K V O T x f ρ s h M F q hm hw
  obtain ⟨a,ha,rfl⟩ := sample_blocks T x f q M F h.paid hm hw
  have hz : FixedOff T n ρ a (ρ 0) := fun t _ _ _ hi => h.priced.fixed hi t
  have ht : travel T (discount f a) ≤ travel Finset.univ (discount f a) :=
    mass_mono (Finset.subset_univ T) (fun i _ => expense_nonneg _ i)
  exact ht.trans (h.bound T a _ M F (Finset.Subset.refl T) ha hz)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
