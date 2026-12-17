import Proofs.Upper.LetterMeet.Bound

/-! Replace the receiving letters at the same cuts. Every private
offer is still admitted. Any new pooled move was already permitted
at that cut by the original visit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}
variable {J : Letter d B} {J' : Letter d M} {es : List (Visit d M)}

theorem permit_increase (h : PermitsMove G A L n k x) (hl : L ≤ M) :
    PermitsMove G A M n k x := by
  obtain ⟨Y,⟨hy,hY⟩,he⟩ := h
  exact ⟨Y,⟨hy.increase hl,hY⟩,he⟩

theorem restrict_visits
    (hc : P+visitCap d P P ≤ M)
    (hi : ∀ I : Letter d P, ∃ K : Letter d M, ∀ x, K.admits x ↔ I.admits x ∧ J.admits x)
    (hv : Visits G A a b cs) (hp : PoolsAt G A cs)
    (hj : ∀ k, a ≤ k → k < b → ∀ x, OfferedAt G A k x → J.admits x) :
    ∃ ds : List (Visit d M), Visits G A a b ds ∧ PoolsAt G A ds ∧ Subcones J ds ∧
      ds.length = cs.length ∧ moves ds = moves cs := by
  induction hv with
  | nil =>
    exact ⟨[],.nil _,fun _ h => False.elim (by contradiction),
      fun _ h => False.elim (by contradiction),rfl,rfl⟩
  | @cons F b cs hF hw ih =>
    have ha := hF.order
    have hb := hw.le
    obtain ⟨ds,hd,hpool,hsub,hn,hm⟩ := ih (fun _ h => hp _ (List.mem_cons_of_mem _ h))
      (fun k h => hj k (by omega))
    obtain ⟨K,hK⟩ := hi F.letter
    let D : Visit d M := ⟨F.first,F.last,K,F.moves⟩
    have hD : PoolAt G A D := by
      intro k h₁ h₂ T ht x hx
      exact permit_increase (hp F List.mem_cons_self k h₁ h₂ T ht x ((hK _).mp hx).1)
        (hc.trans (Nat.le_add_right ..))
    have hd' : D.Valid G A := by
      refine ⟨hF.order,hF.end_le,hF.source,?_,hD _ hF.order le_rfl⟩
      intro k h₁ h₂ x hx
      exact (hK _).mpr ⟨hF.include_moves k h₁ h₂ x hx,hj k h₁ (Nat.lt_of_le_of_lt h₂ hb) x hx⟩
    refine ⟨D::ds,.cons hd' hd,?_,?_,by simp [hn],by simp [hm,D]⟩
    · intro E he
      rcases List.mem_cons.mp he with rfl|h
      · exact hD
      exact hpool E h
    intro E he
    rcases List.mem_cons.mp he with rfl|h
    · exact fun x hx => ((hK x).mp hx).2
    exact hsub E h

theorem meet_word : MeetWord := by
  obtain ⟨c,hc⟩ := letter_meet
  refine ⟨c,?_⟩
  intro d a b P G A Z cs hv hp hz
  obtain ⟨M,hM,hb,hi⟩ := hc d P Z.width
  exact ⟨M,hb,restrict_visits hM (fun I => hi I Z.cone) hv hp
    (fun k h₁ h₂ => hz k h₁ (Nat.le_of_lt_succ h₂))⟩

end VASS.Ordinary.Raw.Terminal.Redemption
