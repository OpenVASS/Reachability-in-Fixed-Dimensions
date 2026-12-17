import Proofs.Upper.Narrow.Strict

namespace VASS.Ordinary.Raw.Reward.Narrow

open Chain Travel Journey
variable {d L M N B D E F K T X R H p q r b : ℕ} {J : Journey d}
    {G H' W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {σ : ℤ}

open Plane Store

def Priced (f : Row d) (L : ℕ) (w : List (Arc d)) :=
  0 ≤ cost f w ∧ ∀ i, ((effect w i).natAbs : ℤ) ≤ (L : ℤ)*cost f w

theorem Priced.add {f : Row d} (h : Priced f L u) (h' : Priced f L v) :
    Priced f L (u++v) := by
  refine ⟨by rw [cost_append];exact add_nonneg h.1 h'.1,?_⟩
  intro i
  rw [effect_append,cost_append,mul_add]
  have h₁ := Int.ofNat_le.mpr (Int.natAbs_add_le (effect u i) (effect v i))
  rw [Int.natCast_add] at h₁
  exact h₁.trans (add_le_add (h.2 i) (h'.2 i))

theorem Priced.all {f : Row d} (h : ∀ c, SimpleCycle G c → Priced f L c)
    (hw : Walk G p w p) : Priced f L w := by
  obtain ⟨cs,hc,he⟩ := hw.cycles
  have hh : Priced f L cs.flatten := by
    clear he
    induction cs with
    | nil => simp [Priced]
    | cons c cs ih =>
      rw [List.flatten_cons]
      exact (h c (hc _ List.mem_cons_self)).add (ih fun _ e => hc _ (List.mem_cons_of_mem _ e))
  unfold Priced
  rw [cost_perm _ he,effect_perm he]
  exact hh

theorem stored_pointed (hs : H' ⊆ Exchange.box G i B)
    (hp : π.Proper G) (hm : π.Small M) (hσ : σ.natAbs = 1)
    (hn : ¬Repeatable (unpaid π G) i k σ)
    {C : Chart d} (hc : C.Valid G π i k L)
    (hl : H'.length ≤ M) (hv : BoundUpdates H' M) :
    Pointed H' (size M) := by
  refine ⟨rate π k σ M,rate_bound hm hσ,fun _ _ hw => Priced.all ?_ hw⟩
  intro c ht
  rcases stored_strict hs hp hσ hn hc hl hv ht with he|he
  · simp [Priced,cost,pairing,he]
  · refine ⟨he.le,fun l => ?_⟩
    apply le_trans _ (le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega))
    exact Int.ofNat_le.mpr ((ht.size hl hv l).trans (Nat.le_add_left ..))

end VASS.Ordinary.Raw.Reward.Narrow
