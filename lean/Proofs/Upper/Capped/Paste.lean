import Proofs.Upper.Capped.Funds

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g : List (Arc d)} {cs : List (List (Arc d))}
variable {K P R T l z : ℕ} {I J : Finset (Fin d)} {b f g₁ g₂ : Row d}
variable {N O W : ℕ}


theorem request_mono (K A B V : ℕ) : Monotone (request K A B V) :=
  fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

theorem paste : Paste := by
  intro d G p q r s K M D A B V T S I U J x y b f g w hu hj hi hb hw hl he h₁ h₂
  have h := h₁.direction.pay h₂.direction (hj.trans Finset.sdiff_subset)
  refine ⟨⟨h.origin,h.norm,h.sign,fun i hm => h.gain i (hi hm)⟩,?_⟩
  intro R hr
  obtain ⟨u,hu',hp,hm⟩ := h₁.travel _ (request_mono K A B V hr)
  obtain ⟨v,hv,ht,hk⟩ := h₂.travel _ hr
  have hs : I ⊆ S := hi.trans (Finset.union_subset hu (hj.trans Finset.sdiff_subset))
  have hf := hp.paste hl he ht hk.price hj hi hb
  have hz := (Meter.fixed he R).join hk
  rw [zero_add,zero_add] at hz
  unfold request at hm
  have hc := (hm.shift h₁.direction.norm).scale.join hz
  exact ⟨_,hu'.append (hw.append hv),hf.mono hs (fun _ _ =>
    clip_mono (show D ≤ pasteCost M A B V D by unfold pasteCost;omega) _ _),hc⟩

end VASS.Ordinary.Travel
