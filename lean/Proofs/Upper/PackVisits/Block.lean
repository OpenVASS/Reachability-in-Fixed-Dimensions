import Proofs.Upper.PackVisits.Append

/-! Within a consecutive block the old letter is valid at
every cut. Join all its movements as a list in their original
order. No simultaneity of the original offers is required. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Plain

variable {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
variable {u v w : List (Stock d)} {s : Stock d} {us vs : List (Visit d P)} {I : Letter d P}
variable {es gs : List (Visit d P)} {Ω : Finset (Letter d P)} {N Q : ℕ}

theorem covers_cut (hv : Visits G A a b cs) (ha : a ≤ k) (hb : k < b) :
    ∃ F ∈ cs, F.first ≤ k ∧ k ≤ F.last := by
  induction hv with
  | nil => omega
  | @cons F b cs _ _ ih =>
    by_cases hh : k ≤ F.last
    · exact ⟨F,List.mem_cons_self,ha,hh⟩
    obtain ⟨E,he,h⟩ := ih (by omega) hb
    exact ⟨E,List.mem_cons_of_mem F he,h⟩

theorem combine_block (hv : Visits G A a b cs) (hp : PoolsAt G A cs)
    (hc : ∀ F ∈ cs, F.letter = I) (hab : a < b) :
    let E : Visit d P := ⟨a,b-1,I,moves cs⟩
    E.Valid G A ∧ PoolAt G A E := by
  let E : Visit d P := ⟨a,b-1,I,moves cs⟩
  have h₀ : a ≤ b-1 := by omega
  have hpo : PoolAt G A E := by
    intro k ha hb
    obtain ⟨F,hF,h₁,h₂⟩ := covers_cut hv ha (lt_of_le_of_lt hb (show b-1 < b by omega))
    change ∀ M, AllRaised G A M k → ∀ z, I.admits z →
      PermitsMove G A (P+visitCap d P P) M k z
    rw [← hc F hF]
    exact hp F hF k h₁ h₂
  obtain ⟨F,hF,_,hh⟩ := covers_cut hv h₀ (by omega)
  refine ⟨⟨h₀,hh.trans (hv.mem hF).2.2.end_le,hv.source hab,?_,hpo _ h₀ le_rfl⟩,hpo⟩
  intro k ha hb
  obtain ⟨Y,hY,h₁,h₂⟩ := covers_cut hv ha (lt_of_le_of_lt hb (show b-1 < b by omega))
  change ∀ z, OfferedAt G A k z → I.admits z
  rw [← hc Y hY]
  exact (hv.mem hY).2.2.include_moves k h₁ h₂

theorem one_block (hv : Visits G A a b cs) (hp : PoolsAt G A cs)
    (hc : ∀ F ∈ cs, F.letter = I) :
    ∃ ds, VisitPack G A a b cs ds ∧ ds.length ≤ 1 := by
  by_cases h : cs = []
  · subst cs
    exact ⟨[],.refl hv hp,by simp⟩
  obtain ⟨F,hF⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨ha,hb,hv'⟩ := hv.mem hF
  have hab := (ha.trans hv'.order).trans_lt hb
  let E : Visit d P := ⟨a,b-1,I,moves cs⟩
  obtain ⟨he,hpo⟩ := combine_block hv hp hc hab
  have hl : E.last+1 = b := Nat.sub_add_cancel (by omega)
  have hm : moves [E] = moves cs := by simp [moves,E]
  refine ⟨[E],⟨.cons he (by rw [hl];exact .nil _),.cons hpo .nil,hm,?_,?_,?_⟩,le_rfl⟩
  · intro ys hy
    rcases List.prefix_cons_iff.mp hy with rfl|⟨t,rfl,ht⟩
    · exact ⟨[],List.nil_prefix,rfl⟩
    obtain rfl := List.eq_nil_of_prefix_nil ht
    exact ⟨_,List.prefix_refl _,hm⟩
  · intro Y hY
    obtain rfl := List.mem_singleton.mp hY
    exact ⟨F,hF,hc F hF⟩
  exact fun Y hY => ⟨E,List.mem_cons_self,(hc Y hY).symm⟩

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
