import Proofs.Upper.DeletionStages.Reserve

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}
variable {S : Setup} {T : ℝ} {a : K} {u : Holding d}

theorem stage_step : StageStep := by
  intro d I J K O P iK iI iJ iO iP S t A U b θ T E M D R m e h ht he hn
  by_cases high : ∀ a, (e a).high (queries t a) (S.height (stage e))
  · let B := (S.groups (stage e)+1)*S.step (stage e)
    have hb : B ≤ S.removal := h.valid.bound _ (stage_le _)
    have hs : B*(target A e + peaks e) < size e :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (hb.trans h.static.bound)) hn
    have hv (a) : (e a).sound (queries t a) (S.groups (stage e)) := (he.safe a).valid
    obtain ⟨y,f,hd⟩ := whole_deletion (queries t) A e S.counters S.rows S.input _ _ _
      h.valid.positive h.rows h.valid.slots (h.valid.shorten _ (stage_le e))
      (fun a => (h.ready a).1) h.counters h.limited hv high hs
    obtain ⟨z,g,hr,ha,hsize,hpeak,hg,hpot⟩ :=
      potential_step t A U S.removal S.coeff _ B θ m e y f h.rate hb h.valid.peaks h.static hv hd
    refine ⟨z,⟨he.count,?_,?_⟩,hg,hpot,hpeak,Or.inl hsize⟩
    · intro a
      rw [show stage z = stage e by rw [stage,stage,ha]]
      exact (he.safe a).revise (hr a)
    · exact (add_le_add hg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsize.le)
        h.floor)).trans he.total
  push Not at high
  obtain ⟨a,ha⟩ := high
  obtain ⟨y,hy,hi,hp,hu⟩ := h.convert ht he ha
  have hg := same_gain t m hi
  have hl := same_size hi
  refine ⟨y,hy,hg.le,?_,by rw [hl];exact Nat.add_le_add_right hp _,Or.inr ⟨hl,hu⟩⟩
  rw [potential,potential,hg,same_target _ hi,same_local _ hi]

end VASS.Ordinary.Travel.Pricing.Shorten
