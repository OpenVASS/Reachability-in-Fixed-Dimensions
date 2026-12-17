import Proofs.Upper.OuterPorts.Change

/-! Shifting a representative between two controls costs at most
two potential bounds. This holds in both directions. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping

variable {d L M E p q : ℕ} {F : Journey d} {G w : List (Arc d)} {x y : Config d}
  {H : Space d} {J : Finset (Fin d)} {c : ℕ → Row d} {a b : Stocking d}

theorem level_change (hc : Fits M c) (h : signedChange c p q a b ∈ H)
    (ha : Level H E a) : Level H (E+M+M) b := by
  obtain ⟨v,hv,he⟩ := ha
  refine ⟨shift c p q v,?_,(same_level h v).mp he⟩
  intro i
  rw [shift,Pi.sub_apply,Pi.add_apply,sub_eq_add_neg,Nat.cast_add,Nat.cast_add]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · exact (abs_add_le ..).trans (add_le_add (hv i) (lift_bound (hc q i)))
  · rw [abs_neg]
    exact lift_bound (hc p i)

theorem port_change (hs : Supported J H) (hc : Fits M c) (h : signedChange c p q a b ∈ H) :
    PortChange H J c p q a b M := by
  have hi := fixed_change hs h
  refine ⟨h,hi,same_floor hi,same_level h,fun _ => level_change hc h,?_⟩
  have h' : signedChange c q p b a ∈ H := by
    unfold signedChange at *
    convert H.neg_mem h using 1
    abel
  exact fun _ => level_change hc h'

theorem projected_ports {s : Chain d} {z : Config d} {k : ℕ}
    (hc : Offsets G z c M) (he : cycleSpace G ≤ H) (hs : Supported J H)
    (hp : s.Represents G x y) (hr : s.Exec a b k) :
    PortChange H J c x.pc y.pc a b M := by
  obtain ⟨w,hw,_⟩ := hp.project _ _ _ hr
  exact port_change hs hc.norm (offsets_change hc he hw)

end VASS.Ordinary.Raw.Terminal.Outer
