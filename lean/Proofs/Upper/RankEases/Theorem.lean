import Proofs.Upper.RankEases.Cut
import Proofs.Upper.MassRank.Theorem

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {K : Space d} {W : Finset (Fin d)} {L n m k F : ℕ} {A : ℝ}


theorem SpareEases.bounded {t : ℕ} (hc : SpareEases.Controls K T L t)
    (hl : 0 < L) (ht : 0 < rankOn K T) (hx : x ∈ K) (hm : ∀ z ∈ p, z ∈ K)
    (ha : 0 ≤ A) (hp : Paid T x p) (hf : Ledger.Floor T x p A)
    (hv : travel T p ≤ F*A) :
    ∃ n ≤ 2*L*F+1, SpareEases K T t x p n := by
  rcases ha.eq_or_lt with rfl | h
  · rw [mul_zero] at hv
    have h₀ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) L) hv
    obtain ⟨n,hn,he⟩ := SpareEases.one hc hl ht hx hm hp (h₀.trans hf.start)
    exact ⟨n,hn.trans (Nat.succ_pos _),he⟩
  obtain ⟨n,he,hn⟩ := SpareEases.rank_count hc hl ht hx hm ha hp hf
  have hu := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) L)
  have hb : (n : ℝ) ≤ 2*L*F+1 := by
    apply le_of_mul_le_mul_right _ h
    linarith only [hu,hn]
  exact ⟨n,by exact_mod_cast hb,he⟩

theorem spare_omit : SpareOmit := by
  obtain ⟨c,hc⟩ := mass_rank
  let f (p : ℕ × ℕ) := p.1 + p.2
  have h := elementary_start f
  have hd : Bounds.Within (elementaryFamily f) Prod.fst := h.lower fun _ => Nat.le_add_right ..
  obtain ⟨b,hb⟩ := (h.elementary c).mul hd
  refine ⟨b,?_⟩
  intro d L H W T x p A F t ht hs hr hx hm ha hp hf hv
  have hg : SpareEases.Controls (silentSpace H W) T ((elementary b (d+L)+1)*t) t := by
    refine ⟨ht,?_⟩
    intro R hu hn he y hy hn'
    obtain ⟨i,hi,hi'⟩ := mass_max hn y
    have hd' : R.card ≤ d := R.card_le_univ.trans (Fintype.card_fin _).le
    have hk : elementary c (d+L)*R.card ≤ elementary b (d+L)+1 :=
      (Nat.mul_le_mul_left _ hd').trans ((hb (d,L)).trans (Nat.le_succ _))
    have hv' : mass T y ≤ ((elementary b (d+L)+1 : ℕ) : ℝ) * y i := by
      apply (hc H W T R y hs hu hy hn' he).trans
      apply (mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg _)).trans
      rw [← mul_assoc,← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (hn' _ (hu hi))
    refine ⟨i,hi,?_⟩
    rw [Nat.cast_mul,mul_right_comm _ (t : ℝ)]
    exact mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg _)
  exact SpareEases.bounded hg (Nat.mul_pos (Nat.succ_pos _) ht) hr hx hm ha hp hf hv

theorem rank_omit : RankOmit := by
  obtain ⟨c,hc⟩ := spare_omit
  refine ⟨c,?_⟩
  intro d L H W T x p A F hs ht hx hm ha hp hf hv
  obtain ⟨n,hn,he⟩ := hc H W T x p A F 1 le_rfl hs ht hx hm ha hp hf hv
  exact ⟨n,by simpa only [mul_one] using hn,he.rankEases⟩

end VASS.Ordinary.Raw.Terminal.Redemption
