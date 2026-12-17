import Proofs.Upper.LinearMargin.Budget

namespace VASS.Ordinary.Raw

open Bounds Chain Interior

variable {d Q T : ℕ} {J : Journey d}

theorem Price.Small.mono {p : Raw.Price d} (h : p.Small Q) (he : Q ≤ T) : p.Small T :=
  ⟨fun _ => (h.1 _).trans he, fun _ => (h.2 _).trans he⟩

theorem Residual.mono (h : Residual J T) (he : Q ≤ T) : Residual J Q :=
  ⟨h.1,fun hs => h.2.1 (hs.mono he), fun p hp => he.trans_lt (h.2.2 p hp)⟩

theorem interior_rule : InteriorRule := by
  obtain ⟨a,ha⟩ := Reversible.schedule
  obtain ⟨e,he⟩ := ((elementary_start (id : ℕ → ℕ)).elementary a).price_bound
  obtain ⟨c,hc⟩ := Interior.budget a
  refine ⟨e,c,?_⟩
  intro d J L H hL hd h B
  have hf := h.paid
  obtain ⟨hl,hv,hs,hw,_⟩ := h
  let k := elementary a L
  let b := depth k H
  let q := quantity k b H (distance J)
  have hk : L ≤ k := (Nat.le_add_right ..).trans (elementary_ge a L)
  have hb : k ≤ b := Nat.le_add_right ..
  have hq : minimum b ≤ q := Nat.le_add_right ..
  have h₀ : 0 < q := (Nat.succ_pos _).trans_le hq
  obtain ⟨h₁,h₂,h₃⟩ := hc L H
  rcases ha J L hd hl hv hs hw hf b hb with hh|⟨s,hz,n,hn⟩
  · exact .inr (.inl (hh.mono h₂))
  rcases Interior.alternative s (hd.trans hk) hn hL hl hv hk hw hz h₀ with
    ⟨r,hr,hlo,hhi⟩ | ⟨p,hp,hm,hfee⟩
  · have hrat : Ratios k b (cap k (denom k H)) q r :=
      ⟨hq,hlo,fun i => (hhi i).trans (increase h₀ cover hz le_rfl)⟩
    obtain ⟨A,hA⟩ := Interior.realize s (hd.trans hk) hr hrat (Nat.le_add_left ..)
    exact .inl ⟨A,fun R => (hA R).enlarge h₁⟩
  · exact .inr (.inr ⟨p,hp,hm.mono (he L),
      (Interior.split hfee).imp_left (fun hu => hu.trans h₃)⟩)

theorem constant_ports (h : ∃ A : Model d, ∀ R, A.Realizes J Q R)
    (hq : 0 < Q) : HasPorts J Q := by
  obtain ⟨A,ha⟩ := h
  exact ⟨∅,by simp,fun _ R _ hb _ _ => ⟨_,(ha R).enlarge (Gap.power hq hb)⟩⟩

theorem boundary_implication : BoundaryImplication := by
  obtain ⟨a,c,hc⟩ := interior_rule
  refine ⟨a,?_⟩
  intro e t
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨r,hr⟩ := (h.elementary t).pair ((h.add (h.elementary e)).elementary c)
  rw [← residual_implication r]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨f,hf⟩ := (h.elementary r).pair (h.elementary b)
    refine ⟨f,?_⟩
    intro d J L hl hd hj hk hs
    obtain ⟨h₁,h₂⟩ := hr L
    rcases hc J L (elementary e L) hl hd (ready_served hj) with hA | hsh | ⟨p,hp,hm,ht|ht⟩
    · have h₀ := hl.trans_le ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
        (elementary_ge c (L+elementary e L))))
      exact (constant_ports hA h₀).enlarge (h₂.trans (hf L).1)
    · exact False.elim (hs.2.1 (hsh.mono h₂))
    · exact False.elim ((hs.2.2 p hp).not_ge (ht.trans h₂))
    · exact (hb J L hl hd hj hk (hs.mono h₁) ⟨p,hp,hm,ht⟩).enlarge (hf L).2
  · intro hr'
    obtain ⟨b,hb⟩ := third_rank.mpr ((residual_implication r).mp hr')
    exact ⟨b,fun J L hl hd hj hk _ _ => hb J L hl hd hj hk⟩

end VASS.Ordinary.Raw
