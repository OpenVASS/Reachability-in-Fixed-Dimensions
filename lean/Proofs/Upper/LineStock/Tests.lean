import Proofs.Upper.LineStock.Mix

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

variable {d n k B : ℕ} {H : Space d} {J : Finset (Fin d)}
  {α : Stock d} {m : Fin n → Stock d} {a b f : Fin n → ℝ} {x y t : ℝ}

namespace Matching

variable {i j : Fin n} {z u v : ℝ × (Fin n → ℝ)} {S T : Finset (Fin n)}

structure Scalar (J : Finset (Fin d)) (m : Fin n → Stock d) (f : Fin n → ℝ) (r : Stock d) :
    Prop where
  positive : ∀ i ∈ J, 0 < r i
  values : ∀ k, ∀ i ∈ J, m k i = f k * r i

variable {r : Stock d} {l : Fin d}

theorem scalar_form (hm : ∀ k, m k ∈ H) (h : rankOn H J = 0 ∨ PositiveLine H J) :
    ∃ f r, Scalar J m f r := by
  rcases h with h | ⟨j,_,r,_,hr,he⟩
  · have ht : H.map (mask J) = ⊥ := Submodule.finrank_eq_zero.mp h
    refine ⟨0,fun _ => 1,fun _ _ => zero_lt_one,?_⟩
    intro k i hi
    have hx : mask J (m k) ∈ H.map (mask J) := ⟨_,hm k,rfl⟩
    rw [ht] at hx
    have he : mask J (m k) = 0 := by simpa using hx
    simpa using mask_zero.mp he i hi
  exact ⟨fun k => m k j,r,hr,fun k => he _ (hm k)⟩

theorem Scalar.convert (h : Scalar J m f r) (z : ℝ × (Fin n → ℝ)) (k : ℕ)
    (hl : l ∈ J) :
    amount f z k * r l = z.1*r l + beforeSum (rescale m z.2) k l := by
  rw [amount,add_mul,Finset.sum_mul,beforeSum,Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k <;> simp [hi,rescale,h.values _ _ hl,mul_assoc]

@[simp] theorem rescale_one (m : Fin n → Stock d) : rescale m 1 = m := by
  funext i; exact one_smul _ _

theorem Scalar.budget (h : Scalar J m f r) (hk : Keeps J α m) (hn : J.Nonempty) :
    ∃ x, Solvent f (x,1) ∧ ∀ i ∈ J, x*r i ≤ α i := by
  obtain ⟨j,hj,he⟩ := J.exists_min_image (fun i => α i / r i) hn
  have h₀ := h.positive j hj
  have ha : 0 ≤ α j := by simpa using hk j hj 0
  refine ⟨α j/r j,⟨div_nonneg ha h₀.le,fun _ => zero_le_one,?_⟩,
    fun i hi => (le_div_iff₀ (h.positive _ hi)).mp (he _ hi)⟩
  intro k
  apply nonneg_of_mul_nonneg_left _ h₀
  rw [h.convert _ k hj]
  change 0 ≤ α j/r j * r j + beforeSum (rescale m 1) k j
  rw [div_mul_cancel₀ _ h₀.ne',rescale_one]
  exact hk j hj k

theorem Scalar.pay (h : Scalar J m f r) (hz : Solvent f z)
    (he : ∀ i ∈ J, z.1*r i ≤ α i) : Keeps J α (rescale m z.2) := by
  intro i hi k
  have hx := mul_nonneg (hz.floor k) (h.positive i hi).le
  rw [h.convert _ k hi] at hx
  exact hx.trans (add_le_add_left (he _ hi) _)

end Matching
end VASS.Ordinary.Raw.Terminal
