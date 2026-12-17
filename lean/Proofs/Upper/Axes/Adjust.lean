import Proofs.Upper.Axes.Coordinate

/-! Change a finite set of coordinates. Each adjustment preserves
every other coordinate at the join and returns to the same control. -/

namespace VASS.Ordinary.Axis

variable {d V D L B : ℕ} {G : List (Arc d)} {Q : Finset ℕ}
    {x : Config d} {t : Fin d → ℕ}

theorem partial_adjust (hb : Depth.DataBound G Q V) (hd : 0 < D) (h : Axis G x.pc D L)
    (hx : Depth.Deep (V*L) x) (ht : ∀ i, V*L ≤ t i) (h₁ : Linear.Bounded B x.stock)
    (h₂ : Linear.Bounded B t) (he : ∀ i, (x.stock i : ℤ) ≡ t i [ZMOD (D : ℤ)])
    (S : Finset (Fin d)) :
    ∃ w z, Run G x w z ∧ z.pc = x.pc ∧ w.length ≤ S.card*B*L ∧
      (∀ i ∈ S, z.stock i = t i) ∧ ∀ i ∉ S, z.stock i = x.stock i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],x,.nil _,rfl,Nat.zero_le _,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨u,y,hu,hq,hl,ht',hy⟩ := ih
    have hh : Depth.Deep (V*L) y := by
      intro j
      by_cases hj : j ∈ S
      · rw [ht' _ hj]
        exact ht j
      rw [hy _ hj]
      exact hx j
    obtain ⟨n,hn,neg,e⟩ := quotient hd (h₁ i) (h₂ i) (he i)
    rw [← hy i hi] at e
    obtain ⟨v,z,hv,hp,hv',hz,hz'⟩ := repeated hb h hq hh (ht i) n neg e
    refine ⟨u++v,z,hu.append hv,hp,?_,?_,?_⟩
    · rw [List.length_append,Finset.card_insert_of_notMem hi,Nat.succ_mul,Nat.add_mul]
      exact Nat.add_le_add hl (hv'.trans (Nat.mul_le_mul_right _ hn))
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | g
      · exact hz
      exact (hz' j (fun he => hi (he ▸ g))).trans (ht' _ g)
    · intro j hj
      exact (hz' j (fun he => hj (Finset.mem_insert.mpr (Or.inl he)))).trans
        (hy _ (fun g => hj (Finset.mem_insert.mpr (Or.inr g))))

theorem adjust (hb : Depth.DataBound G Q V) (hd : 0 < D) (h : Axis G x.pc D L)
    (hx : Depth.Deep (V*L) x) (ht : ∀ i, V*L ≤ t i) (h₁ : Linear.Bounded B x.stock)
    (h₂ : Linear.Bounded B t) (he : ∀ i, (x.stock i : ℤ) ≡ t i [ZMOD (D : ℤ)]) :
    ∃ w, Run G x w ⟨x.pc,t⟩ ∧ w.length ≤ d*B*L := by
  obtain ⟨w,z,hw,hz,hl,hf,_⟩ := partial_adjust hb hd h hx ht h₁ h₂ he Finset.univ
  have e : z = ⟨x.pc,t⟩ := Config.eq hz (fun i => hf i (Finset.mem_univ _))
  exact ⟨w,e ▸ hw,by simpa using hl⟩

end VASS.Ordinary.Axis
