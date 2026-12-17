import Proofs.Upper.PairSpare.Local
import Proofs.Upper.PlanarTests.Extremes

/-! A rank drop from at most three leaves at most a planar projection.
An isolated pivot needs no new payment. Otherwise a planar piece can
be selected or it exhibits a concrete obstacle on two coordinates. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n t : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R T : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

theorem two_coordinates (hr : rankOn H R = 2) (hz : ∃ z ∈ H, Available R z) :
    ∃ T ⊆ R, T.card = 2 ∧ Sufficient H T R := by
  obtain ⟨U,hu,hc,_,hs⟩ := planar_tests H R hr.le hz
  have hl : 2 ≤ R.card := hr.ge.trans (full_on_support (projected_support H R)).1
  obtain ⟨T,h₁,h₂,h₃⟩ := Finset.exists_subsuperset_card_eq hu hc hl
  exact ⟨T,h₂,h₃,fun z hz hv => hs z hz (fun i hi => hv i (h₁ hi))⟩

theorem point_case (hα : 0 ≤ α) (hβ : α ≤ 1) (hd : rankOn H D ≤ 3)
    (hz : ∃ z ∈ H, Available D z) (hR : R ⊂ D) (hr : rankOn H R < rankOn H D)
    (hx : x ∈ H) (hp : p ≠ []) (hm : ∀ z ∈ p, z ∈ H)
    (hy : Ledger.Paid D x p) (hf : FreeOrder (D \ R) x p)
    (ho : (p.length = 1 ∧ R = ∅) ∨ ((∀ i ∈ D \ R, t * travel D p ≤ x i) ∧
      (∀ i ∈ R, x i < t * travel D p))) :
    Obstruction H D I t L α x p ∨
      ∃ c, PairStep H D I L R x p c ∧ Exposure D t 1 α x p c := by
  have hx' : ∀ i ∈ D, 0 ≤ x i := fun _ h => hy.start h
  by_cases hl : rankOn H R ≤ 1
  · exact .inr ⟨0,.inl hl,(Exposure.empty hα).raise (Nat.zero_le _) hx'⟩
  have he : rankOn H R = 2 := by omega
  rcases ho with ⟨_,rfl⟩|⟨ho,hs⟩
  · rw [rank_empty] at he
    contradiction
  obtain ⟨z,hz,hpos⟩ := hz
  obtain ⟨T,hT,ht,hh⟩ := two_coordinates he ⟨z,hz,hpos.1,fun i hi => hpos.2 i (hR.1 hi)⟩
  by_cases hbad : L * mass T x < mass T (x+p.sum) ∨ Excess I D R α p
  · exact .inl ⟨R,T,hR,hT,he,ht,hh,hx,hp,hm,hy.sub hR.1,hf,ho,hs,hbad⟩
  obtain ⟨hg,hc⟩ := not_or.mp hbad
  refine .inr ⟨spareCost D R α p,.inr ⟨T,hT,ht,.inr hx,hh,le_of_not_gt hg,?_⟩,
    spare_bound hα hβ hx' ho⟩
  exact not_not.mp (excess_iff.not.mp hc)

theorem SpareEases.choose (ht : SpareEases H D t x p n) (hα : 0 ≤ α) (hβ : α ≤ 1)
    (hd : rankOn H D ≤ 3) (hz : ∃ z ∈ H, Available D z) (hp : Ledger.Paid D x p) :
    Alert H D I t L α x p ∨
      ∃ c, PairPieces H D I L x p n c ∧ Exposure D t n α x p c := by
  induction ht with
  | nil => exact .inr ⟨0,.nil _,Exposure.empty hα⟩
  | @cons x p q n R hn hR hr hx hm hf ho _ _ ih =>
    rcases point_case (I := I) (L := L) hα hβ hd hz hR hr hx hn hm hp.first hf ho with
      he | ⟨c,hs,hc⟩
    · exact .inl ⟨[],p,q,rfl,by simpa using he⟩
    rcases ih hp.last with ⟨u,m,v,rfl,he⟩ | ⟨b,hq,hb⟩
    · exact .inl ⟨p++u,m,v,by simp,by simpa only [List.sum_append,← add_assoc] using he⟩
    exact .inr ⟨c+b,.cons hR.1 hf (fun i _ => (hc i).1) hs hq,
      by rw [Nat.add_comm]; exact hc.add hb⟩

end VASS.Ordinary.Raw.Terminal.Redemption
