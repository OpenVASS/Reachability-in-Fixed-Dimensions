import Proofs.Upper.CriticalRenewal.Scale

/-! Reduce the renewal rule to a single rank sum. The test budget
is chosen before the travel and inheritance constants. -/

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
variable {E : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d}

variable {w₀ : ℕ}

theorem ordinary_word (hz : Z.Ready G A V T x a b m L)
    (hs : ∀ p q z, p + Scan.width d (k+z) ≤ q →
      ∃ i l, WindowLeft d p q z i l ∧
        let M := price e (L+R₀ i)
        Plan G A T x a b m c j M M (R₀ l))
    (hk : k ≤ n) (he : e ≤ f₀) :
    Z.Choice G A V T x a b m c j (fun B => price f₀ (L+B)) R₀ n 1 := by
  intro p q z hw
  obtain ⟨i,l,hi,ha⟩ := hs p q z
    ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hk _)) _).trans hw)
  have h := price.mono he (le_refl (L+R₀ i))
  refine ⟨i,l,hi,?_⟩
  rw [one_mul]
  exact hz.ordinary (ha.relax le_rfl h h le_rfl)

theorem from_critical (main : CriticalRenewal) : Renewal := by
  intro s
  obtain ⟨g,hg⟩ := main s
  obtain ⟨_,c₁,v,t,hl⟩ := light_plan
  let g' := g+s+t
  refine ⟨g',?_⟩
  intro e w u
  obtain ⟨w₁,hw⟩ := scales w
  obtain ⟨w₂,he⟩ := exact_opening e w
  obtain ⟨f,c₂,hf⟩ := hg e w₁ u
  let f' := f+v+u+e+w₂
  refine ⟨f',c₁+c₂,?_⟩
  intro r c hr hc ih hlong d L a b P G A H Z T x cs α R sc V hV hd hP hab hv hpo
    hsub hn hp hz hα hfl ht hR
  have ha := Nat.lt_succ_of_le hab
  have ho := hv.source ha
  have hb := Nat.le_of_succ_le_succ (RankSelection.visits_end hv ha)
  have hcost : ∀ j ≤ g', elementary j (d+P) ≤ elementary g' (d+P+Z.width) :=
    fun _ hj => (Budget.elementary_index hj _).trans (elementary_mono _ (Nat.le_add_right ..))
  by_cases h₁ : After r (rankOn H A.waiting) V T
  · exact ordinary_word hz (hlong G A H T x cs R sc h₁ hP hab hv hpo hn hp hR)
      (hcost s (by unfold g';omega)) (by unfold f';omega)
  by_cases h₂ : LightWord r (rankOn H A.waiting) V T
  · have h := (hl c (by omega)).2 G A H T x (moves cs) R hr sc h₂
      (Nat.le_add_right d P) hP hn (.inl (Nat.le_add_left ..)) ⟨cs,hv,le_rfl,hpo⟩ ho hp hR
    exact ordinary_word hz h (hcost t (by unfold g';omega)) (by unfold f';omega)
  have h₃ : CriticalRank r (rankOn H A.waiting) V T := by
    unfold After at h₁
    unfold LightWord at h₂
    unfold CriticalRank
    omega
  have hq := h₃.2.2.1
  by_cases h : 0 < α ∧ 0 < gap V T x
  · obtain ⟨β,hb⟩ := hw V T x (moves cs) α sc.dim hV (silent_offers sc.space ho)
      hp h.2 h.1 hfl ht
    have h₄ := hf r c hr (by omega) ih hlong G A H Z T x cs β R
      sc hV h₃ hP hab hv hpo hsub hn hp hz hb hR
    have hm : ∀ B, price f (L+B) ≤ price f' (L+B) :=
      fun _ => price.mono (by unfold f';omega) le_rfl
    exact h₄.relax (Budget.elementary_index (by unfold g';omega) _) hm
      (fun _ => Nat.mul_le_mul_left _ (hm _))
  intro p q z hlen
  refine ⟨p,q,⟨le_rfl,le_rfl,?_⟩,?_⟩
  · exact (Nat.add_le_add_left (Scan.width_mono d (Nat.le_add_left ..)) p).trans hlen
  rw [one_mul]
  apply hz.ordinary
  rcases hα.eq_or_lt with hα'|hα'
  · rw [← hα',mul_zero] at ht
    exact at_zero hr ih sc (by omega) hb ho hp ht
      (price.mono (by unfold f';omega) (Nat.le_add_right ..))
  have h₅ := (gap_nonneg V T x).antisymm (le_of_not_gt (fun ht => h ⟨hα',ht⟩))
  exact he G A H T x (moves cs) α hr ih.2 sc hV ((by decide : 0 < 2).trans_le hq) hd hb ho hp
    ((vanishing_gap V T x).mp h₅.symm) hα hfl ht
    (price.mono (by unfold f';omega) (Nat.le_add_right ..))

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption

namespace VASS.Ordinary

theorem even_from_critical : EvenFromCritical :=
  fun h => even_from_renewal (Raw.Terminal.Redemption.Plain.from_critical h)

end VASS.Ordinary
