import Proofs.Upper.ReleaseCuts.Split

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}
variable {F U S : Finset (Fin d)} {D T K : ℕ} {y : Row d} {e : Arc d}
variable {P : Portion d} {ps : List (Portion d)}

theorem Portion.budget :
    ∃ c, ∀ d L V, growth d L V ^ (d+1) ≤ elementary c (d+L+V) := by
  obtain ⟨b,hb⟩ := Heights.budget
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := (((e.elementary b).add e).add (.const 1)).pow (e.add (.const 1))
  refine ⟨c,fun d L V => ?_⟩
  let z := d+L+V
  have h : (elementary b z+z+1)^(z+1) ≤ elementary c z := hc z
  have h₀ : growth d L V ≤ elementary b z+z+1 :=
    Nat.succ_le_succ (Nat.add_le_add (hb d L V) (Nat.le_add_left ..))
  exact ((Nat.pow_le_pow_right (growth_pos d L V) (by unfold z;omega : d+1 ≤ z+1)).trans
    (Nat.pow_le_pow_left h₀ _)).trans h

theorem release_cuts : ReleaseCuts := by
  obtain ⟨c,hc⟩ := Portion.budget
  refine ⟨c,?_⟩
  intro d G W p q x w L V A hl hv hr hw hx ha B
  obtain ⟨U,ps,hp,hb⟩ := Portions.split hl hv hr hw hx ha
    (show W.card ≤ d by simpa using Finset.card_le_univ W)
  have h := hp.grow (Nat.mul_le_mul_left (1+A) (hc d L V))
  refine ⟨U,ps,h,hb,h.inside,h.surviving ?_⟩
  intro i hi
  have h₁ : 0 < elementary c (d+L+V) :=
    (pow_pos (Portion.growth_pos ..) _).trans_le (hc d L V)
  exact (ha i hi).trans (Int.ofNat_le.mpr ((Nat.le_add_left ..).trans
    (Nat.le_mul_of_pos_right _ h₁)))

end VASS.Ordinary.Raw.Terminal
