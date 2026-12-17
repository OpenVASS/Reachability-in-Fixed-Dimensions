import Proofs.Upper.Reward.Free

namespace VASS.Ordinary.Raw.Reward

open Journey
variable {d L M N B D E F t n p q r : ℕ} {J : Journey d}
    {G H w u v c : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {a b x y σ : ℤ}

def toll (L : ℕ) := (L*L+1)*(L*L)+(L*L+1)*(L*L)

theorem excess_small (hv : BoundUpdates G L) (hσ : σ.natAbs = 1)
    (ha : a.natAbs ≤ L*L+1) (hb : b.natAbs ≤ L*L+1)
    (hw : Walk G p w q) (hl : w.length ≤ L) :
    excess i k σ a b w ≤ (toll L : ℤ) := by
  have he (j) := (effect_bound hw.subset j L (fun _ h => hv _ h _)).trans
    (Nat.mul_le_mul_right _ hl)
  suffices h : (excess i k σ a b w).natAbs ≤ toll L by omega
  unfold excess
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,gain_abs hσ]
  exact Nat.add_le_add (Nat.mul_le_mul hb (he k)) (Nat.mul_le_mul ha (he i))

theorem extend (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hp : π.Proper G) (hσ : σ.natAbs = 1) (ha : a.natAbs ≤ L*L+1)
    (hb : b.natAbs ≤ L*L+1)
    (he : ∀ w, SimpleCycle (unpaid π G) w → b * gain k σ w ≤ a * effect w i)
    (w : List (Arc d)) (hw : SimpleCycle G w) :
    excess i k σ a b w ≤ (toll L : ℤ)*cost π.row w := by
  rcases (hp.cycles _ hw).eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    exact sub_nonpos.mpr (he _ (unpaid_cycle hp hw hz.symm))
  obtain ⟨p,hw'⟩ := hw.1
  apply le_trans (excess_small hv hσ ha hb hw' (hw.length_le.trans hl))
  exact le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)

theorem estimate (hl : J.graph.length ≤ L) (hv : BoundUpdates J.graph L)
    (hw : Run J.graph J.start J.word J.finish) (hp : π.Proper J.graph)
    (hσ : σ.natAbs = 1) (ha : a.natAbs ≤ L*L+1) (hb : b.natAbs ≤ L*L+1)
    (he : ∀ w, SimpleCycle (unpaid π J.graph) w → b * gain k σ w ≤ a * effect w i) :
    excess i k σ a b J.word ≤ (toll L : ℤ) * (1 + π.total J.start J.finish) := by
  obtain ⟨r,cs,hr,hs,hc,h⟩ := cycle_erasure _ _ _ _ hw.walk
  have h₁ := excess_small (i := i) (k := k) hv hσ ha hb hr
    ((hr.length_le hs.of_append_left).trans hl)
  have h₂ := excess_list cs hc (extend hl hv hp hσ ha hb he)
  have h₃ : cost π.row cs.flatten ≤ (π.total J.start J.finish : ℤ) := by
    rw [hp.total_eq hw,Price.level,Price.level,hw.cost_eq,cost_perm _ h,cost_append]
    have := hp.walk hr
    omega
  rw [excess_perm h,excess_add,mul_add,mul_one]
  exact add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left h₃ (Int.natCast_nonneg _)))

end VASS.Ordinary.Raw.Reward
