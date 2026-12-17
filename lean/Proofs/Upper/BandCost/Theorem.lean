import Proofs.Upper.BandCost.Degree

/-! CI §3. Iterate the bound on the degree rather than applying
an elementary enlargement separately at each band. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Bounds Linear

variable {α : Type} {F : Family α} {D I J C L P R K H S : α → ℕ}
    {f g : α → ℕ → ℕ} {d i j c l a b m t k x y : ℕ}

theorem iteration (ha : ∀ m, (buildBand d i j c l m).top +
    (buildBand d i j c l m).required j + 2 ≤ (m+2)^a) (t : ℕ) :
    (series d i j c l t).top + (series d i j c l t).required j + 2 ≤ 3^(a^(t+1)) := by
  induction t with
  | zero =>
    rw [series,pow_one]
    exact ha 1
  | succ t ih =>
    rw [series,pow_succ a (t+1),pow_mul]
    exact (ha _).trans (Nat.pow_le_pow_left (by omega) _)

theorem covers (ha : 1 ≤ a) (hp : ∀ m, (buildBand d i j c l m).top +
    (buildBand d i j c l m).required j + 2 ≤ (m+2)^a) :
    Covers d i j c l (3^(a^(rounds d i j c l))) := by
  intro t ht
  have h := (iteration hp t).trans (Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.pow_le_pow_right ha ht))
  omega

theorem Covers.mono (h : Covers d i j c l x) (he : x ≤ y) : Covers d i j c l y :=
  fun t ht => ⟨(h t ht).1.trans he,(h t ht).2.trans he⟩

theorem band_cost : BandCost := by
  obtain ⟨A,hA,h⟩ := elementary_degree
  obtain ⟨hd,hi,hj,hc,hl⟩ := Parameters.within
  have hr := (hd.add (.const 1)).mul (Cost.precision hd hi hj hc hl)
  obtain ⟨a,ha⟩ := (Within.const 3).pow (hA.pow hr)
  refine ⟨a,fun d i j c l => ?_⟩
  let p : Parameters := ⟨d,i,j,c,l⟩
  exact (covers (h p).1 (h p).2).mono (ha p)

end VASS.Ordinary.Travel.Pricing.Tiles
