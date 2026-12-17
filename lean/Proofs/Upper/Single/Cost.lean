import Proofs.Upper.Single.Initial
import Proofs.Upper.Planar.Theorem

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}


open Chain Budget Bounds

variable {r k n : ℕ}

/-- Only the graph length and numerical updates and markings enter
this local bound. In particular, relabeling controls is free. -/
theorem local_solution {k : ℕ} (hb : Strategy k) :
    ∃ b, ∀ {d : ℕ} (J : Journey d) (L r : ℕ), d ≤ L → Data J L → cycleRank J.graph ≤ r →
      Short J.instanceOf (cutoff (baseIndex k r) b L) := by
  obtain ⟨c,hc⟩ := hb.solve
  obtain ⟨b,hb⟩ := initial_size c
  refine ⟨b,?_⟩
  intro d J L r hd h hr
  obtain ⟨s,ht,hp,hs⟩ := split_visit _ _ _ _ L h.run h.length h.updates
  have h₁ : Profile.copies c + 2*L+1 ≤ initialSize c L := Nat.le_add_right ..
  have h₂ : L ≤ initialSize c L := by omega
  have h₃ : Problem s (initialSize c L) := by
    refine ⟨by omega,hd.trans h₂,?_,?_,?_,ht.mono h₂⟩
    · have := h.length;omega
    · rw [hp.first];exact h.start.mono h₂
    · rw [hp.last];exact h.finish.mono h₂
  have h₄ := hc s _ r h₃ (fun _ hi => hp.rank _ (hr.trans_lt hi)) (by omega)
  obtain ⟨w,hw,hm⟩ := hp.project _ _ _ h₄
  rw [hp.first,hp.last] at hw
  exact ⟨w,hw,hm.trans (F_mono _ (hb L))⟩

theorem cap_bound {k : ℕ} (hb : Strategy k) :
    ∃ c, ∀ {d : ℕ} (J : Journey d) (L r : ℕ), 0 < L → d ≤ L → Data J L →
      TopSlot J.instanceOf r → Short J.instanceOf (cutoff (baseIndex k (r-1)) c L) := by
  obtain ⟨a,ha⟩ := first_step
  obtain ⟨b,hb⟩ := local_solution hb
  obtain ⟨c,hc⟩ := ((elementary_start (id : ℕ → ℕ)).elementary a).elementary b
  refine ⟨c,?_⟩
  intro d J L r hL hd h ht
  have hm : elementary b (elementary a L) ≤ elementary c L := hc L
  have hl := (Nat.le_add_right L a).trans (elementary_ge a L)
  have he : elementary a L ≤ elementary c L :=
    (Nat.le_add_right ..).trans ((elementary_ge b _).trans hm)
  rcases ha J L r hL hd h ht with ⟨w,hw,hw'⟩|⟨K,hK,hr,hp⟩
  · exact ⟨w,hw,hw'.trans (he.trans (le_F ..))⟩
  obtain ⟨w,hw,hw'⟩ := hb K _ _ (hd.trans hl) hK hr
  exact hp _ ⟨w,hw,hw'.trans (F_mono _ hm)⟩

end VASS.Ordinary.Raw
