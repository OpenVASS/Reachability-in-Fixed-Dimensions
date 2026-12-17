import Proofs.Upper.LineStock.Tests

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

variable {d n k B : ℕ} {H : Space d} {J : Finset (Fin d)}
  {α : Stock d} {m : Fin n → Stock d} {a b f : Fin n → ℝ} {x y t : ℝ}

namespace Matching

variable {i j : Fin n} {z u v : ℝ × (Fin n → ℝ)} {S T : Finset (Fin n)}

theorem choose (hm : ∀ k, m k ∈ H) (hk : Keeps J α m)
    (h : rankOn H J = 0 ∨ PositiveLine H J) :
    ∃ f r x, Scalar J m f r ∧ Solvent f (x,1) ∧ ∀ i ∈ J, x*r i ≤ α i := by
  rcases J.eq_empty_or_nonempty with hj | hj
  · subst J
    exact ⟨0,0,0,⟨by simp,by simp⟩,⟨le_rfl,fun _ => zero_le_one,by simp [amount]⟩,by simp⟩
  obtain ⟨f,r,hr⟩ := scalar_form hm h
  obtain ⟨x,hx,he⟩ := hr.budget hk hj
  exact ⟨f,r,x,hr,hx,he⟩

theorem saved (hz : Solvent f z) (ht : Times (4*d+2) z.2)
    (he : ledger m z = ledger m (x,1)) (hr : Scalar J m f α)
    {β : Stock d} (hb : ∀ i ∈ J, x*α i ≤ β i) :
    Saved J β m z.2 (4*d+2) := by
  have he₁ : z.1 = x := congrArg Prod.fst he
  refine ⟨hz.weights,ht,?_,?_,hr.pay hz (by rw [he₁];exact hb)⟩
  · have hx : ∑ k, rescale m z.2 k = ∑ k, rescale m 1 k :=
      congrArg (fun v => v.2.1) he
    rwa [rescale_one] at hx
  · have hv : ∑ k, z.2 k • variation (m k) = ∑ k, (1 : ℝ) • variation (m k) :=
      congrArg (fun v => v.2.2) he
    simpa only [rescale,variation_smul (hz.weights _),one_smul] using hv

end Matching

theorem line_stock : LineStock := by
  intro d n H J α m hm hk h
  obtain ⟨f,r,x,hr,hz,hb⟩ := Matching.choose hm hk h
  obtain ⟨v,hv,ht,he⟩ := Matching.save hz m
  exact ⟨_,Matching.saved hv ht he hr hb⟩

end VASS.Ordinary.Raw.Terminal
