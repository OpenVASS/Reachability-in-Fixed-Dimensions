import Proofs.Upper.PortLength.Convert

/-! A rank-k descent supplies the traversal lengths required at
rank k+1 by the new endpoint tests. This leaves only local linear
descriptions for exact rank k+1. -/

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


variable {P R Q : ℕ} {A F : Model d} {H : Type} [Fintype H]

open Bounds

variable {D E : ℕ}

theorem HasPorts.enlarge (h : HasPorts J D) (he : D ≤ E) : HasPorts J E := by
  obtain ⟨g,hg,hg'⟩ := h
  refine ⟨g,hg.trans he,?_⟩
  intro B R hb hd hr ha
  have hm := Nat.pow_le_pow_right (show 0 < B by omega) he
  obtain ⟨A,hA⟩ := hg' B R hb (he.trans hd) (hm.trans hr) ha
  exact ⟨_,hA.enlarge hm⟩

theorem ExactTest.extend (h : ExactTest (k+1)) (ht : PortTest k) : PortTest (k+1) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := ht
  have hx := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := (hx.elementary a).pair (hx.elementary b)
  refine ⟨c,?_⟩
  intro d J L hl hd h hk
  rcases hk.eq_or_lt with he | he
  · exact (ha J L hl hd h he).enlarge (hc L).1
  · exact (hb J L hl hd h (by omega)).enlarge (hc L).2

theorem PortTest.exact (h : PortTest k) : ExactTest k := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun J L hl hd h hk => ha J L hl hd h hk.le⟩

theorem PortTest.extend (h : PortTest (k+1)) (ht : GapPorts k) : GapPorts (k+1) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := ht.strategy.shorten
  have hx := elementary_start (id : ℕ → ℕ)
  have hq : Within (elementaryFamily id) Model.surcharge :=
    hx.add (((Within.const 2).mul hx).mul hx)
  obtain ⟨c,hc⟩ := (((hx.elementary a).add (.const 2)).add hq).pair (hx.elementary b)
  refine ⟨c,?_⟩
  intro d J L hl hd h hk D
  have h₁ : elementary a L + 2 + Model.surcharge L ≤ D := (hc L).1
  obtain ⟨g,hg,hg'⟩ := ha J L hl hd h hk
  refine ⟨g,by omega,?_⟩
  intro B R he hD hr hv
  have h₂ : B^(elementary a L) + Model.surcharge L ≤ B^D :=
    Gap.add_power he (by omega) (by omega)
  have h₃ : L ≤ D := (Nat.le_add_right ..).trans (elementary_ge c L)
  have h₄ := h₃.trans ((Gap.power (hl.trans_le h₃) hD).trans hr)
  obtain ⟨A,hA⟩ := hg' B R he (by omega) (by omega) hv
  exact hA.ports hb hl hd h₄ h hk h₂ (hc R).2

theorem port_length : PortLength :=
  fun _ h => ⟨fun he => he.extend h,GapPorts.test⟩

theorem next_rank (h : GapPorts k) : ExactTest (k+1) ↔ GapPorts (k+1) :=
  ⟨fun ha => (ha.extend h.test).extend h,fun hb => hb.test.exact⟩

theorem third_rank : ExactTest 3 ↔ GapPorts 3 := next_rank gap_two

end VASS.Ordinary.Raw.Chain
