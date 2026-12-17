import Statements.TestRedemption
import Proofs.Upper.FreshSigns.Rank

/-! Restriction to fewer tests does not enlarge the invisible space precisely
when it keeps the projected rank. This also applies to inherited tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}

theorem Determines.refl (H : Space d) (D : Finset (Fin d)) : Determines H D D :=
  fun _ _ _ _ h => h

theorem Determines.trans (hr : Determines H R D) (ht : Determines H D T) :
    Determines H R T :=
  fun x hx y hy h => ht x hx y hy (hr x hx y hy h)

theorem determines_iff : Determines H R D ↔ silentSpace H R ≤ silentSpace H D := by
  constructor
  · intro h x hx
    exact ⟨hx.1,h x hx.1 0 H.zero_mem hx.2⟩
  intro h x hx y hy he i hi
  have hyx : x-y ∈ silentSpace H R :=
    ⟨H.sub_mem hx hy,fun j hj => sub_eq_zero.mpr (he j hj)⟩
  exact sub_eq_zero.mp ((h hyx).2 i hi)

theorem rank_iff (hr : R ⊆ D) : rankOn H R = rankOn H D ↔ Determines H R D := by
  have h : silentSpace H D ≤ silentSpace H R :=
    fun _ hx => ⟨hx.1,fun j hj => hx.2 j (hr hj)⟩
  have h₁ := rank_sum H D
  have h₂ := rank_sum H R
  rw [determines_iff]
  constructor
  · intro he
    have hs : dimension (silentSpace H R) ≤ dimension (silentSpace H D) := by omega
    exact (Submodule.eq_of_le_of_finrank_le h hs).ge
  intro hs
  rw [le_antisymm h hs] at h₁
  omega

theorem Determines.unique (h : Determines H R D) (hs : Supported D H)
    (hx : x ∈ H) (hy : y ∈ H) (he : ∀ i ∈ R, x i = y i) : x = y :=
  supported_inj hs hx hy (h _ hx _ hy he)

theorem Determines.lower (h : Determines H R D) (K : Space d) (hk : K ≤ H) :
    Determines K R D := fun x hx y hy => h x (hk hx) y (hk hy)

end VASS.Ordinary.Raw.Terminal.Redemption
