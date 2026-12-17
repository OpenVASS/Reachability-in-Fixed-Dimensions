import Proofs.Upper.TapeFit.Scalar

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q n b t r L H M N K T W : ℕ} {G E w u : List (Arc d)}
    {x y : Config d} {π : Price d} {i j k l : Fin d} {σ : ℤ} {C : Chart d}
    {A : Tape d} {F : Frame} {m : ℕ → ℕ} {v : Key → ℕ}
    {X Y : Stocking d} {P : Packet}

theorem work (h : A.Valid G π i j p q L x y)
    (hb : F.Backs A.length (strip A.length L) p q (x.stock i) (x.stock j) A.sign A.old)
    (hi : F.start p v ≤ X i) (hj : F.other q v ≤ X j) (ht : t ≤ A.length) :
    min (L : ℤ) (A.read x.stock A.old t i) ≤ A.read X (F.counts v) t i ∧
    min (L : ℤ) (A.read x.stock A.old t j) ≤ A.read X (F.counts v) t j := by
  obtain ⟨h₁,h₂⟩ := hb v t ht
  unfold strip left at h₁
  unfold strip right at h₂
  constructor
  · rw [(readings h ht _ _).1,(readings h ht _ _).1]
    have := fixed_bound h ht i
    unfold left
    omega
  · rw [(readings h ht _ _).2,(readings h ht _ _).2]
    have := fixed_bound h ht j
    unfold right
    omega

theorem passive (h : A.Valid G π i j p q L x y) (hl : ¬ActiveAt G π l)
    (he : min (strip A.length L) (x.stock l) ≤ X l) (ht : t ≤ A.length) (m : ℕ → ℕ) :
    min (L : ℤ) (A.read x.stock A.old t l) ≤ A.read X m t l := by
  have hs (z : ℕ → ℕ) : score (fun b => A.step b l) z t = 0 := by
    apply sum_eq_zero
    intro b hb
    obtain ⟨r,u,hw,he'⟩ := h.free b ((mem_range.mp hb).trans_le ht)
    have hz : A.step b l = 0 := by
      by_contra hn
      exact hl (.inr ⟨r,u,hw,by rw [he'];exact hn⟩)
    simp only [hz,mul_zero]
  rw [read,read,hs,hs]
  have := fixed_bound h ht l
  unfold strip at he
  omega

end VASS.Ordinary.Raw.Reward.Layers.Tape
