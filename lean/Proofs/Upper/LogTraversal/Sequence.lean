import Proofs.Upper.LogTraversal.Setup
import Proofs.Upper.Euler.Legal
import Proofs.Upper.Return.Actual

namespace VASS.Ordinary.Raw.Dyadic

open Rounding
variable {d k F m D N r s a b j M U E : ℕ} {G T W w u v : List (Arc d)}
    {x y : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n : I → ℕ}
    {t : ℕ → ℕ}

namespace Setup

variable (h : Setup G x y S i T W C n k F m D N t)
include h

open Travel

theorem safe (hw : Walk G x.pc w x.pc) (hj : j < N)
    (hc : w.length = T.length + total C (take D n (t j) (t (j+1))))
    (hi : Cushioned i w k)
    (he : ∀ l, position T C n D j (t j) l + effect w l = position T C n D (j+1) (t (j+1)) l) :
    Legal S (stocks x + position T C n D j (t j)) w := by
  intro u v hu l hl
  rw [Pi.add_apply,stocks]
  rcases (h.funds _ hl).2 with ⟨rfl,hz⟩|hf
  · obtain ⟨ha,hb⟩ := h.step j hj
    have h₁ := h.constant hl hz (ha.trans hb) j
    have h₂ := h.constant hl hz hb (j+1)
    have h₃ := he l
    rw [hu,effect_append] at h₃
    have h₄ := hi u v hu
    omega
  · have h₁ := h.variable_cost hl hf hj hc
    have h₂ := hw.subset
    rw [hu] at h₂ h₁
    have h₃ := effect_bound (List.append_subset.mp h₂).1 l k (fun _ ha => h.updates _ ha _)
    rw [List.length_append,add_mul] at h₁
    omega

theorem sequence (hj : j ≤ N) :
    ∃ w, Walk G x.pc w x.pc ∧ Legal S (stocks x) w ∧
      effect w = position T C n D j (t j) ∧
      w.length = j*T.length + total C (cum D n (t j)) := by
  induction j with
  | zero =>
    refine ⟨[],.nil _,?_,?_,?_⟩
    · rintro u v he l _
      obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp he.symm
      simp [stocks]
    · funext l
      simp [position,h.initial,cum,volume]
    · simp [h.initial,total,cum]
  | succ j ih =>
    obtain ⟨w,hw,hs,he,hl⟩ := ih (by omega)
    obtain ⟨v,hv,hc,hv',hi⟩ := h.carrier.batch (take D n (t j) (t (j+1)))
    have hh := (h.step j hj).1
    have hp (l) : position T C n D j (t j) l + effect v l =
        position T C n D (j+1) (t (j+1)) l := by
      rw [position,position,hv',Int.natCast_succ,add_mul,one_mul,← volume_add hh]
      omega
    refine ⟨_,hw.append hv,hs.append ?_,?_,?_⟩
    · rw [he]
      exact h.safe hv hj hc hi hp
    · funext l
      rw [effect_append,he,hp]
    · rw [List.length_append,hl,hc,Nat.succ_mul,← total_add hh]
      omega

theorem complete :
    ∃ w, Walk G x.pc w y.pc ∧ Legal S (stocks x) w ∧
      (∀ l, (y.stock l : ℤ) = x.stock l + effect w l) ∧
      w.length = N*T.length + total C n + W.length := by
  obtain ⟨w,hw,hs,he,hl⟩ := h.sequence le_rfl
  rw [h.last,finish_counts h.period] at hl
  have hb (l) : (y.stock l : ℤ) = x.stock l + effect w l + effect W l := by
    rw [he,position,h.last,finish_counts h.period,h.balance,add_assoc (x.stock l : ℤ)]
  refine ⟨_,hw.append h.path,hs.append ?_,fun l => ?_,by rw [List.length_append,hl]⟩
  · apply Legal.by_length h.path.subset h.updates
    intro l hh
    have := h.path_bound l
    have hm := (h.funds l hh).1
    have := Nat.mul_le_mul_left k h.size
    have := hb l
    dsimp only [Pi.add_apply,stocks]
    rw [reserve,mul_assoc] at hm
    omega
  · rw [hb,effect_append,add_assoc]

end Setup
end VASS.Ordinary.Raw.Dyadic
