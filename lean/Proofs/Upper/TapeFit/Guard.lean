import Proofs.Upper.TapeFit.Slope
import Proofs.Upper.TapeFit.Other

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q n b t r L H M N K T W : ℕ} {G E w u : List (Arc d)}
    {x y : Config d} {π : Price d} {i j k l : Fin d} {σ : ℤ} {C : Chart d}
    {A : Tape d} {F : Frame} {m : ℕ → ℕ} {v : Key → ℕ}
    {X Y : Stocking d} {P : Packet}

theorem active (h : A.Valid G π i j p q L x y)
    (hc : C.Valid G π i k L) (hσ : σ.natAbs = 1) (hp : p ≤ L)
    (hf : F.Small A.length (fixedSize A.length L p q))
    (hs : ∀ z, Admissible A.length A.sign (A.gainAt k σ) L (F.column z))
    (hb : A.read X (F.counts v) A.length l = Y l)
    (he : keep A.length L p q + rate L * ∑ z, v z ≤ min (X l) (Y l)) (ht : t ≤ A.length) :
    (L : ℤ) ≤ A.read X (F.counts v) t l := by
  have h₁ := anchor_bound h hf ht l
  rw [compose]
  unfold keep at he
  rcases le_total 0 (slope C σ l) with hh | hh
  · have h₂ := anchor_bound h hf (Nat.zero_le _) l
    have h₃ := sum_tilt A F v l
      (fun z => (tilt_column h hc hσ hp (hs z) (Nat.zero_le _) ht l).1 hh)
    have h₄ := read_start A X (F.counts v) l
    rw [compose] at h₄
    omega
  · have h₂ := anchor_bound h hf le_rfl l
    have h₃ := sum_tilt A F v l
      (fun z => (tilt_column h hc hσ hp (hs z) ht le_rfl l).2 hh)
    rw [compose] at hb
    omega

theorem sufficient (h : A.Valid G π i j p q L x y)
    (hc : C.Valid G π i k L) (hσ : σ.natAbs = 1) (hp : p ≤ L)
    (hf : F.Small A.length (fixedSize A.length L p q))
    (hs : ∀ z, Admissible A.length A.sign (A.gainAt k σ) L (F.column z))
    (hb : F.Backs A.length (strip A.length L) p q (x.stock i) (x.stock j) A.sign A.old)
    (hv : A.Admits G π i j p q L x F X Y v) : A.Sufficient x L X (F.counts v) := by
  intro t ht l
  have hw := work h hb hv.2.1 hv.2.2.1 ht
  by_cases hi : l = i
  · subst l;exact hw.1
  by_cases hj : l = j
  · subst l;exact hw.2
  obtain ⟨ha,hp'⟩ := hv.2.2.2 l hi hj
  by_cases hl : ActiveAt G π l
  · exact (min_le_left ..).trans (active h hc hσ hp hf hs (hv.1 l) (ha hl) ht)
  exact passive h hl (hp' hl) ht _

end VASS.Ordinary.Raw.Reward.Layers.Tape
