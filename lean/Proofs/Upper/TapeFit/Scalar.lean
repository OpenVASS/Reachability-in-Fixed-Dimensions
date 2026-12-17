import Proofs.Upper.TapeFit.Flow

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q n b t r L H M N K T W : ℕ} {G E w u : List (Arc d)}
    {x y : Config d} {π : Price d} {i j k l : Fin d} {σ : ℤ} {C : Chart d}
    {A : Tape d} {F : Frame} {m : ℕ → ℕ} {v : Key → ℕ}
    {X Y : Stocking d} {P : Packet}

theorem readings (h : A.Valid G π i j p q L x y) (ht : t ≤ A.length)
    (X : Stocking d) (m : ℕ → ℕ) :
    A.read X m t i = left p (X i) (score A.sign m t) + A.fixed t i ∧
    A.read X m t j = right q (X j) (score A.sign m t) + A.fixed t j := by
  have hh := amount h ht m
  unfold flow at hh
  simp only [read,left,right,hh.1,hh.2,neg_mul]
  omega

theorem allowance (h : A.Valid G π i j p q L x y) :
    Allows A.length (strip A.length L) p q (x.stock i) (x.stock j) A.sign A.old := by
  intro t ht
  have h₁ := h.legal t ht i
  have h₂ := h.legal t ht j
  rw [(readings h ht _ _).1] at h₁
  rw [(readings h ht _ _).2] at h₂
  have := fixed_bound h ht i
  have := fixed_bound h ht j
  unfold strip
  omega

theorem profit (h : A.Valid G π i j p q L x y)
    (hw : Run G x w y) (hσ : σ.natAbs = 1)
    (hg : ((large A.length L p q + (x.stock i+x.stock j)*L : ℕ) : ℤ) < gain k σ w) :
    ((fee A.length L (strip A.length L) p q + (x.stock i+x.stock j)*L : ℕ) : ℤ) <
      score (A.gainAt k σ) A.old A.length := by
  have he : effect w k = A.fixed A.length k + A.flow A.old A.length k := by
    have hh := h.finish k
    rw [hw.effect_eq,read] at hh
    unfold flow;omega
  have h₁ : (σ*A.fixed A.length k).natAbs ≤ A.length*L :=
    by rw [Int.natAbs_mul,hσ,one_mul];exact fixed_bound h le_rfl k
  rw [gain,he,mul_add,large] at hg
  rw [reward]
  omega

theorem zero (h : A.Valid G π i j p q L x y)
    (hn : ¬Repeatable (unpaid π G) i k σ) (ht : t < A.length) (he : A.sign t = 0) :
    A.gainAt k σ t ≤ 0 := by
  obtain ⟨b,u,hw,hg⟩ := h.free t ht
  apply le_of_not_gt
  intro hh
  exact hn ⟨b,u,hw,by rw [hg,h.first t ht,he,mul_zero],by rw [gain,hg];exact hh⟩

theorem old_balance (h : A.Valid G π i j p q L x y) (hc : C.Valid G π i k L)
    (hσ : σ.natAbs = 1) (hh : F.Holds A.length p q (x.stock i) (x.stock j)
      A.sign (A.gainAt k σ) A.old v) (l : Fin d) :
    A.read x.stock (F.counts v) A.length l = y.stock l := by
  obtain ⟨_,_,hd,hg,_⟩ := hh
  have he : A.flow (F.counts v) A.length l = A.flow A.old A.length l := by
    apply mul_left_cancel₀ hc.pos.ne'
    rw [pricing h hc hσ le_rfl,pricing h hc hσ le_rfl,hg,hd]
  unfold flow at he
  rw [← h.finish,read,read,he]

end VASS.Ordinary.Raw.Reward.Layers.Tape
