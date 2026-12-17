import Proofs.Upper.ReachLoop.Height
import Proofs.Upper.Scheme.Basic

namespace VASS.Ordinary.Raw.Reward.Access

open Rounding Journey Travel
variable {d m L M N B D E F K T X H p q r b : ℕ} {J : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {S : Finset (Fin d)}

theorem enter (hv : BoundUpdates G K) (ha : Run G x f a) (he : a.pc = x.pc)
    (hf : ∀ i, Silent G i → Floor G x i) (ht : Tour G x.pc g) (hl : g.length ≤ K)
    (hc : Walk G p w p) (hne : w ≠ []) (hw : w.length ≤ K)
    (hx : Line.Inside G (D + K*(K+K) + K*K) a)
    (hX : D + K*(K+K) ≤ X) (hk : Keeps x y (effect w) N X)
    (hu : ∀ i, 8*(effect (f++g) i).natAbs ≤ X) :
    ∃ z : Config d, z.pc = x.pc ∧ Flat G x z (f.length+1+(K+K+1)) ∧
      (∀ i, min D (x.stock i) ≤ z.stock i) ∧
      (∀ i, effect w i < 0 → 0 < N → X ≤ z.stock i) ∧
      ∀ i, (z.stock i : ℤ) = dest x (f++g) w N i := by
  let z := atStock x (fun i => (dest x (f++g) w N i).toNat)
  have fh : Walk G x.pc f x.pc := he ▸ ha.walk
  have ha' (i) (hi : ¬Silent G i) :=
    live hk (hu i) hv ha ht hl (hx i hi) hX
  have ez (i) : (z.stock i : ℤ) = dest x (f++g) w N i := by
    apply Int.toNat_of_nonneg
    by_cases hi : Silent G i
    · rw [quiet hc (fh.append ht.1) hi]
      omega
    · exact le_trans (Int.natCast_nonneg _) (ha' i hi)
  have hz (i) (hi : ¬Silent G i) : D+K*(K+K) ≤ z.stock i :=
    Int.ofNat_le.mp (by rw [ez];exact ha' i hi)
  refine ⟨z,rfl,?_,fun i => ?_,fun i h hn => ?_,ez⟩
  · obtain ⟨u,v,hg,hs⟩ := spot hc hne ht hl hw
    have hs' : Line.shape G a.pc z.pc (K+K) u w v := by rw [he];exact hs
    refine (Flat.fixed ha).append (Flat.of_power hs' (n := N) ?_)
    apply Line.inside_run hs' hv
    · intro i
      change (z.stock i : ℤ) = (a.stock i : ℤ) + _
      rw [ez,ha.effect_eq,dest,hg,effect_append,effect_append,effect_append,effect_append,
        effect_copies]
      omega
    · exact fun i hi => le_trans (by omega) (hx i hi)
    · exact fun i hi => le_trans (by omega) (hz i hi)
    · intro i hi
      have ha₁ := ha.effect_eq i
      rw [fh.inactive hi,add_zero] at ha₁
      intro q v hv'
      rw [he] at hv'
      rw [ha₁]
      exact hf _ hi _ _ hv'
  · by_cases hi : Silent G i
    · have h := ez i
      rw [quiet hc (fh.append ht.1) hi] at h
      omega
    · have := hz i hi
      omega
  · exact Int.ofNat_le.mp (by rw [ez];exact falling hk (hu i) h hn)

end VASS.Ordinary.Raw.Reward.Access
