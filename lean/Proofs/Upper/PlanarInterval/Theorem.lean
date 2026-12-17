import Proofs.Upper.PlanarInterval.Interval

/-! Charge the old component count using the old graph size,
then absorb the site multiplicity by one more local iteration. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d L M P n a b i j r k p q s h B N T z c f g X : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}
    {l u v w : List (Arc d)} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}
    {α β : Config d} {m₁ m₂ : List (Stock d)} {k₁ k₂ n₁ n₂ : ℕ} {ν : ℕ → ℕ}

open Bounds

theorem planar_interval : PlanarInterval := by
  obtain ⟨c,f,g,hpiece⟩ := planar_piece
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨k,hk⟩ := (h.add (.const 1)).mul (h.elementary g)
  refine ⟨c,f+1+1,k,?_⟩
  intro d L r s a b G A H S R x m hd hl hv hg hw hs hr h₂ h₀ hplan hsign hb ho hx hp hR X ν
  let μ := fun v => selectionCost f r 1 (X+s+v)
  have hM : Monotone μ :=
    fun _ _ e => selectionCost.mono le_rfl le_rfl le_rfl (Nat.add_le_add_left e _)
  have hs' : Piece.PerSlot G A H S μ R (elementary g L) := by
    intro i j y t ht ho' hy hp' p q z hlen
    simp only [one_mul]
    exact hpiece G A H S R p q z y t hd hl hv hg hs hr h₂ h₀ hplan hsign ht ho' hy hp' hR hlen
  have h₁ := Piece.interval hs' hM hR hg hl hw hb ho hx hp
  refine h₁.relax (hk L) (fun _ => selectionCost.mono (by omega) le_rfl le_rfl le_rfl) ?_
  intro v
  rw [one_mul]
  have hX : L+c ≤ X := selectionCost.ge ..
  exact (Nat.mul_le_mul_left (L+1) (selectionCost.mono (Nat.le_succ f)
    (le_refl r) (le_refl 1) (le_refl (X+s+v)))).trans (selectionCost.product h₂ (by omega))

end VASS.Ordinary.Raw.Terminal.Outer
