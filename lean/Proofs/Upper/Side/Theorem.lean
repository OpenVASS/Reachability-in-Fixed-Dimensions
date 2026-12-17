import Proofs.Upper.Side.Chain
import Proofs.Upper.Return.Actual

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset

variable {d D S P R W T Q H K C r E p q : ℕ} {G w : List (Arc d)}
    {J U : Finset (Fin d)} {a b x : Row d} {u z : Stocking d}
    {k : Stage d} {s : List (Stage d)} {X : Type} {h : X → ℕ}

theorem Scale.side_error (hs : Scale P R W S Q T) (h : s.length ≤ S) :
    Q + s.length*(Q*S^4) ≤ Q*S^10 := by
  apply le_trans _ (hs.charge (show 5 < 10 by decide) Q)
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos hs.spos))
    ((Nat.mul_le_mul_right _ h).trans (le_of_eq (by ring)))

theorem side_rule : SideRule := by
  intro d X _ G J U h S P R Q T W C D p q x u z s hs hc hd hh hl ha hx hz hf
  have hb : Credit J U (fun i => x i) (fun i => u i) (fun i => x i) T Q :=
    ⟨fun _ _ => Int.natCast_nonneg _,fun _ _ => le_rfl,fun i _ => by have := hx i;omega⟩
  have he := hs.side_error hl
  have ht := he.trans ((hs.q_pow (show 10 ≤ 40 by decide)).trans hs.scale)
  obtain ⟨w,hw⟩ := ha.trace hc hd hh hb ht
  have hg : Legal univ (fun i => (x i : ℤ)) w := by
    intro u v e i hi
    by_cases hj : i ∈ J
    · exact hw.legal u v e i hj
    · exact hf w hw.walk u v e i (mem_sdiff.mpr ⟨hi,hj⟩)
  obtain ⟨⟨_,y⟩,hr,hq⟩ := Travel.execute hw.walk (z := ⟨p,x⟩) rfl hg
  change _ = q at hq
  subst q
  refine ⟨w,y,hr,hw.length.trans ?_,fun i => ?_,hw.residue⟩
  · exact (Nat.mul_le_mul_right _ hl).trans (le_of_eq (by ring))
  · have hm : (y i : ℤ) = x i + effect w i := hr.effect_eq i
    rw [hz,mul_add]
    have := hw.error i
    have := hx i
    omega

end VASS.Ordinary.Raw.Terminal
