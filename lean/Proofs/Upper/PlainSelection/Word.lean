import Proofs.Upper.PlainSelection.Failed

/-! The ordinary word rule needs the quiet rule only on a
movement space with a small description. Restricting to the
silent space of the graph never increases the tested rank. -/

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

namespace Plain

open Alphabet

variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

theorem at_word (g : ℕ) :
    ∃ g' w, ∀ e f, ∃ f', ∀ r c, 3 ≤ r → Inherited Base e c (r-1) →
      QuietAt r c f g w → LongAt After r c f' g' := by
  obtain ⟨u,hu,hK⟩ := uniform_retention
  obtain ⟨v,hv⟩ := guarded_visits
  obtain ⟨w,_,hcap⟩ := spare_cost u v 0 0
  obtain ⟨g',hg⟩ := Reservation.uniform_letters g
  refine ⟨g',w,?_⟩
  intro e f
  obtain ⟨s,hs,ht,hM⟩ := Reservation.policy_cost e f
  obtain ⟨t,_,ht',_⟩ := first_size (s+1) g'
  refine ⟨t,?_⟩
  intro r c hr ih rule d L a b P G A H T x cs R sc hd hP hab hcs _ hn hp hR p q z hl
  obtain ⟨U,hU,sc',he,hsm⟩ := smaller_scene sc
  have hd' : After r (rankOn U A.waiting) (silentSpace U A.waiting) T := by
    unfold After at hd ⊢
    rw [he]
    have h := rankOn_le (show silentSpace U A.waiting ≤ silentSpace H A.waiting
      from fun _ h => ⟨hU h.1,h.2⟩) T
    omega
  let M := L+L*L
  let K := price u M
  let B := held G A T c (r-1)
  let μ := fun t => price s (M+t)
  have hL : L ≤ M := Nat.le_add_right ..
  have hn' := hn.trans (Nat.succ_le_succ hL)
  have hP' := hP.trans hL
  have h₀ : 1 ≤ K := (show 1 ≤ M+u by omega).trans (selectionCost.ge ..)
  have h₁ := hK G A T P M sc'.dim hP' sc'.length sc'.updates
  have h₂ : SelectionTest B (unrestricted G A P) μ :=
    test hr ih sc' hd' (ht _ _ _ sc'.dim hP')
  have h₃ : B.Accepts cs :=
    ⟨fun he => (he rfl).elim,fun _ _ _ _ => trivial⟩
  have htest := hg d P 0
  have hm (l) : price f (M+l) ≤ μ l :=
    (price.mono le_rfl (Nat.add_le_add_right (Reservation.square_le _) l)).trans (hM M l)
  obtain ⟨i,l,hwin,ans⟩ := hv G A T B (unrestricted G A P) (M+1) K (elementary g (d+P))
    μ R p q h₂ hR h₀ h₁
    (fun _ _ _ _ hv hn _ hp hq _ => quiet sc' hsm hd' hP' h₀
      (hcap d P M sc'.dim hP').2.1 hm rule hR hv hn hp hq)
    a _ x cs hcs hn' trivial hp h₃ p q z le_rfl le_rfl
    ((Nat.add_le_add_left (Scan.width_mono _ (Nat.add_le_add_right htest _)) _).trans hl)
  have h := ans a b le_rfl le_rfl hab
  have hlen : cs.length ≤ μ (R i) :=
    hn'.trans ((show M+1 ≤ M+R i+s by omega).trans (selectionCost.ge ..))
  exact ⟨i,l,hwin,h.relax le_rfl ((price.mul hlen le_rfl).trans (ht' L _))
    ((price.mono (Nat.le_succ _) le_rfl).trans (ht' L _)) le_rfl⟩

theorem long_step : Step → LongStep := by
  rintro ⟨g,hg⟩
  obtain ⟨s,w,hs⟩ := at_word g
  refine ⟨s,?_⟩
  intro e
  obtain ⟨f,c₀,hf⟩ := hg e w
  obtain ⟨u,hu⟩ := hs e f
  exact ⟨u,c₀,fun r c hr hc ih => hu r c hr ih.1 (hf r c hr hc ih)⟩

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
