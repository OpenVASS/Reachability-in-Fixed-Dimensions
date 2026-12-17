import Proofs.Upper.CommonGap.Risks
import Proofs.Upper.Committed.Choose

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel
variable {I J : Type} {d n a b c e g k l u X Y H : ℕ} {f : Finset ℕ} {Y₀ : Site d}
    {P R W K S Q T B A D L V U M E t r i j : ℕ}

theorem Site.ticket (Y : Site d) (h : Y.Ready L) (hf : Avoids Y.risks B R)
    (scale : Scale P R W S Q T) (hL : L ≤ S) (hr : 0 < R)
    (hm : M = 2^(B+1)) (he : E = accuracy S)
    (hk : K = multiplier d L L M E) (ht : T = t*K)
    (hu : U = pieceSize d L L M + returnSize d L L M E)
    (hs : U ≤ S^137) (hc : pieceSize d L L M * L ≤ 2^X) (hv : L*U < 2^R)
    (hp : ∀ D A, D ≤ S → A ≤ S → deviation t K D A L E + A*U*L ≤ Q ∧
        t*D*(A*U) ≤ T*S^139) :
    ∃ (n : ℕ) (P : Pool d n) (x : Row d), Ticket Y P x X S T Q := by
  have hh : Travel.cutoff d L L M E < 2^R :=
    lt_of_le_of_lt (Nat.mul_le_mul_left L (show returnSize d L L M E ≤ U by omega)) hv
  have h₀ : ∀ i ∈ Y.test, Y.old i ≤ M ∨ (Travel.cutoff d L L M E : ℤ) ≤ Y.old i := by
    intro i _
    exact (Y.separation hf hr hh i).imp_left (by rw [hm];exact id)
  obtain ⟨n,hn,A,ho,ha,hb⟩ := h.pool h₀
  rw [← hu,← hk] at ha
  rw [← hu] at hb
  have hpos : 0 < S := by have := scale.positive;omega
  have hu' : U ≤ allowance S :=
    hs.trans (Nat.pow_le_pow_right hpos (by decide : 137 ≤ 150))
  have hx : L*U ≤ allowance S := by
    refine (Nat.mul_le_mul hL hs).trans ?_
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right hpos (by decide : 137+1 ≤ 150)
  refine ⟨n,A,clipped Y.old (L*U),hn,ho,fun z i => (ha.size z i).trans hc,?_,?_,?_⟩
  · intro z
    obtain ⟨b,hb,hb'⟩ := hb z
    exact ⟨b,{hb with length := hb.length.trans hu'},hb'⟩
  · intro i hi
    exact ⟨le_min (h.legal i hi) (Int.natCast_nonneg _),min_le_left ..,
      (min_le_right ..).trans (Int.ofNat_le.mpr hx)⟩
  · intro D hD a ha'
    have hE : 0 < E := by rw [he];exact Nat.pow_pos hpos
    obtain ⟨w,hw⟩ := Pool.play _ _ _ _ A _ _ _ _ _ t D S a h.updates hE
      (fun i hi => h.legal i (h.subset hi)) ha ha'
    obtain ⟨hd,hl⟩ := hp D S hD le_rfl
    refine ⟨w,hw.paid,hw.length.trans hl,hw.residue,?_,?_⟩
    · intro i
      rw [ht]
      exact (hw.error i).trans ((Nat.le_add_right ..).trans hd)
    · intro u v hh i
      rw [ht]
      exact (hw.guard u v hh i).trans (add_le_add le_rfl (Int.ofNat_le.mpr hd))

end VASS.Ordinary.Raw.Terminal
