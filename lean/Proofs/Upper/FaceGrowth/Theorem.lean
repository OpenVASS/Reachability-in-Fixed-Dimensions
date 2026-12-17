import Proofs.Upper.FaceGrowth.Section

/-! The growth threshold is independent of the requested reserve and
of the number of movements on the piece. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {K : Space d} {W S : Finset (Fin d)} {L t : ℕ} {B : ℝ} {b : Stock d}


theorem near_of_growth (hs : SmallSpace H L) (hr : R ⊆ T) (hu : S ⊆ R)
    (hd : Sufficient (silentSpace H W) S R) (hx : x ∈ silentSpace H W)
    (hp : Paid T x p) (ht : 1 ≤ t) (ho : ∀ i ∈ T \ R, t * travel T p ≤ x i)
    (he : (2 * (Shift.cost d L 1 : ℝ) + 1) * mass S x < mass S (x+p.sum)) :
    NearRay (silentSpace H W) T R x p := by
  have hm := he.trans_le (mass_exit (hu.trans hr) x p)
  have hn : ∀ i ∈ S, 0 ≤ x i := fun _ hi => hp.start (hr (hu hi))
  obtain ⟨z,hz,hf,hb⟩ := small_section hs hx (mass_nonneg hn)
    (fun i hi => by rw [abs_of_nonneg (hn i hi)];exact le_mass hi hn)
  have hv : x-z ∈ silentSpace (silentSpace H W) R :=
    ⟨Submodule.sub_mem _ hx hz,fun i hi => sub_eq_zero.mpr
      (hd.determines x hx z hz hf i hi)⟩
  have hlt (i) : 2 * |z i| < travel T p := by linarith only [hm,hb i]
  refine ⟨x-z,hv,fun i => by simpa using hlt i,?_⟩
  intro i hi
  have hl : travel T p ≤ t * travel T p :=
    le_mul_of_one_le_left (travel_nonneg _ _) (by exact_mod_cast ht)
  exact sub_pos.mpr (by linarith only [hlt i,le_abs_self (z i),abs_nonneg (z i),hl,ho i hi])

theorem face_growth : FaceGrowth := by
  let f (p : ℕ × ℕ) := p.1 + p.2
  have h := elementary_start f
  have hd : Bounds.Within (elementaryFamily f) Prod.fst := h.lower fun _ => Nat.le_add_right ..
  have hl : Bounds.Within (elementaryFamily f) Prod.snd := h.lower fun _ => Nat.le_add_left ..
  have hm := ((hd.add (.const 1)).mul (hl.add (.const 1))).pow hd
  have hone : Bounds.Within (elementaryFamily f) (fun _ => 1) := .const 1
  have hcost := hone.add (hd.mul (hm.mul hone))
  obtain ⟨c,hc⟩ := ((Bounds.Within.const 2).mul hcost).add hone
  refine ⟨c,?_⟩
  intro d L t H W T R S x p hs hr hu hd hx hp ht ho
  by_cases h : (2 * (Shift.cost d L 1 : ℝ) + 1) * mass S x < mass S (x+p.sum)
  · exact .inr (near_of_growth hs hr hu hd hx hp ht ho h)
  have hb : 2 * Shift.cost d L 1 + 1 ≤ elementary c (d+L) := hc (d,L)
  exact .inl ((le_of_not_gt h).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb)
    (mass_nonneg (fun _ hi => hp.start (hr (hu hi))))))

end VASS.Ordinary.Raw.Terminal.Redemption
