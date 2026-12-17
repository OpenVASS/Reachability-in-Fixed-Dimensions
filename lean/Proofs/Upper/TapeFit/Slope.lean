import Proofs.Upper.TapeFit.Flow
import Proofs.Upper.Peeling.Add

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q n b t r L H M N K T W : ℕ} {G E w u : List (Arc d)}
    {x y : Config d} {π : Price d} {i j k l : Fin d} {σ : ℤ} {C : Chart d}
    {A : Tape d} {F : Frame} {m : ℕ → ℕ} {v : Key → ℕ}
    {X Y : Stocking d} {P : Packet}

private theorem tilt {a c r s g z w : ℤ} (ha : 0 < a) (hc : 0 ≤ c)
    (hc' : c.natAbs ≤ L) (hr : r.natAbs ≤ L*L) (hs : s.natAbs ≤ 1)
    (hg : g ≤ (L : ℤ)) (he : a*(z-w) = c*g + r*s) : z ≤ w + rate L := by
  by_cases hz : z ≤ w
  · omega
  have h₁ : c*g ≤ (L : ℤ)*L :=
    (mul_le_mul_of_nonneg_left hg hc).trans
      (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L))
  have h₂ : (r*s).natAbs ≤ L*L := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul hr hs).trans (by rw [mul_one])
  have h₃ : z-w ≤ a*(z-w) := le_mul_of_one_le_left (by omega) (by omega)
  unfold rate
  omega

theorem tilt_column {a b : ℕ} (h : A.Valid G π i j p q L x y)
    (hc : C.Valid G π i k L) (hσ : σ.natAbs = 1) (hp : p ≤ L)
    (hs : Admissible A.length A.sign (A.gainAt k σ) L P)
    (hab : a ≤ b) (hb : b ≤ A.length) (l : Fin d) :
    (0 ≤ slope C σ l → A.flow P.2.2 a l ≤ A.flow P.2.2 b l + rate L) ∧
    (slope C σ l ≤ 0 → A.flow P.2.2 b l ≤ A.flow P.2.2 a l + rate L) := by
  have h₁ := pricing h hc hσ (hab.trans hb) l P.2.2
  have h₂ := pricing h hc hσ hb l P.2.2
  have h₃ : (slope C σ l).natAbs ≤ L := by
    rw [slope,Int.natAbs_mul,hσ,mul_one];exact hc.small l
  have h₄ : (C.stride l*p).natAbs ≤ L*L := by
    rw [Int.natAbs_mul,Int.natAbs_natCast];exact Nat.mul_le_mul (hc.stride l) hp
  have h₅ : score (A.gainAt k σ) P.2.2 a - score (A.gainAt k σ) P.2.2 b ≤ (L : ℤ) :=
    sub_le_iff_le_add'.mpr (hs.2.2 a b hab hb)
  have ha' := hs.1 a (hab.trans hb)
  have hb' := hs.1 b hb
  have hs' := hs.2.1.1
  unfold load at hs'
  constructor
  · intro hz
    refine tilt (s := score A.sign P.2.2 a - score A.sign P.2.2 b) hc.pos hz h₃ h₄
      (by omega) h₅ ?_
    rw [mul_sub,h₁,h₂];ring
  · intro hz
    refine tilt (s := score A.sign P.2.2 b - score A.sign P.2.2 a) hc.pos
      (neg_nonneg.mpr hz) (by rw [Int.natAbs_neg];exact h₃) h₄ (by omega) h₅ ?_
    rw [mul_sub,h₁,h₂];ring

theorem flow_packet (A : Tape d) (F : Frame) (v : Key → ℕ) (t : ℕ) (l : Fin d) :
    A.flow (F.packet v).2.2 t l = ∑ z, (v z : ℤ)*A.flow (F.column z).2.2 t l := by
  rw [flow,Frame.packet,sum_gain]
  exact sum_congr rfl fun z _ => score_scale _ (v z) (F.column z).2.2 _

theorem sum_tilt {a b : ℕ} (A : Tape d) (F : Frame) (v : Key → ℕ) (l : Fin d)
    (hh : ∀ z, A.flow (F.column z).2.2 a l ≤ A.flow (F.column z).2.2 b l + rate L) :
    A.flow (F.packet v).2.2 a l ≤
      A.flow (F.packet v).2.2 b l + ((rate L * ∑ z, v z : ℕ) : ℤ) := by
  rw [flow_packet,flow_packet,mul_comm (rate L),Nat.cast_mul,Nat.cast_sum,sum_mul,
    ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hh z) (Int.natCast_nonneg _)

def anchor (A : Tape d) (F : Frame) (t : ℕ) (l : Fin d) :=
  A.fixed t l + A.flow F.fixed t l

theorem anchor_bound (h : A.Valid G π i j p q L x y)
    (hf : F.Small A.length (fixedSize A.length L p q)) (ht : t ≤ A.length) (l : Fin d) :
    (A.anchor F t l).natAbs ≤ extent A.length L p q := by
  have hs := score_bound (g := fun b => A.step b l)
    (fun b hb => h.increment b hb l) hf.2 ht
  exact (Int.natAbs_add_le ..).trans
    (Nat.add_le_add (fixed_bound h ht _) (hs.trans (Nat.mul_le_mul_right _ ht)))

theorem compose (A : Tape d) (F : Frame) (X : Stocking d) (v : Key → ℕ)
    (t : ℕ) (l : Fin d) :
    A.read X (F.counts v) t l = X l + A.anchor F t l + A.flow (F.packet v).2.2 t l := by
  simp only [read,Frame.counts,score_add,flow,anchor,add_assoc]

end VASS.Ordinary.Raw.Reward.Layers.Tape
