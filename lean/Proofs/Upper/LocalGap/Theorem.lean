import Proofs.Upper.LocalQuiet.Theorem
import Statements.LocalGap

/-! Use ordinary selection at smaller rank sums, light selection
at the extreme ranks, and the proved floor rule whenever all
full-rank subsets retain a comparable floor. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {D : ℕ} {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}
variable {t₁ s₀ s₁ u₀ : ℕ} {G' K' : List (Arc d)} {A' : Chunk d}

theorem prior (g : ℕ) :
    ∃ k, ∀ d P W D, d ≤ D → P ≤ D → W ≤ D+1 → elementary g (d+P+W) ≤ price k D := by
  have h := RR.start (id : ℕ → ℕ)
  obtain ⟨k,hk⟩ := ((h.add h).add (h.add (.const 1))).elementary g
  exact ⟨k,fun d P W D hd hp hw =>
    (elementary_mono g (Nat.add_le_add (Nat.add_le_add hd hp) hw)).trans (hk D)⟩

theorem from_gap : FromGap := by
  intro main s
  obtain ⟨g,hg⟩ := main s
  obtain ⟨z,hz'⟩ := floor_renewal s
  obtain ⟨_,c₁,v,t,hl⟩ := light_plan
  obtain ⟨k,hk⟩ := prior (s+t+z)
  let g' := g+k
  refine ⟨g',?_⟩
  intro e w u
  obtain ⟨w₁,hw⟩ := scales w
  obtain ⟨w₂,he⟩ := exact_opening e w
  obtain ⟨f,c₂,hf⟩ := hg e w₁ u
  obtain ⟨f₀,hf₀⟩ := hz' e w₁ u
  let f' := f+v+u+e+w₂+f₀
  refine ⟨f',c₁+c₂,?_⟩
  intro r c hr hc ih hlong d D L a b P G A H Z T x cs α R sc hD V hd hab hv hpo
    hsub hn hp hz hα hfl ht hR
  have hP := hD.visits.trans hD.size
  have hV := hD.small.mono hD.size
  have ha := Nat.lt_succ_of_le hab
  have ho := hv.source ha
  have hb := Nat.le_of_succ_le_succ (RankSelection.visits_end hv ha)
  have hcost₀ : ∀ j ≤ s+t+z, elementary j (d+P+Z.width) ≤ price g' D :=
    fun _ hj => (Budget.elementary_index hj _).trans
      ((hk d P Z.width D hD.dim hD.visits hD.width).trans (price.mono (Nat.le_add_left ..) le_rfl))
  have hcost : ∀ j ≤ s+t+z, elementary j (d+P) ≤ price g' D :=
    fun _ hj => (elementary_mono _ (Nat.le_add_right ..)).trans (hcost₀ _ hj)
  by_cases h₁ : After r (rankOn H A.waiting) V T
  · exact ordinary_word hz (hlong G A H T x cs R sc h₁ hP hab hv hpo hn hp hR)
      (hcost s (by omega)) (by unfold f';omega)
  by_cases h₂ : LightWord r (rankOn H A.waiting) V T
  · have h := (hl c (by omega)).2 G A H T x (moves cs) R hr sc h₂
      (Nat.le_add_right d P) hP hn (.inl (Nat.le_add_left ..)) ⟨cs,hv,le_rfl,hpo⟩ ho hp hR
    exact ordinary_word hz h (hcost t (by omega)) (by unfold f';omega)
  have h₃ : CriticalRank r (rankOn H A.waiting) V T := by
    unfold After at h₁
    unfold LightWord at h₂
    unfold CriticalRank
    omega
  have hq := h₃.2.2.1
  by_cases h : 0 < α ∧ 0 < gap V T x
  · obtain ⟨β,hb⟩ := hw V T x (moves cs) α sc.dim hV (silent_offers sc.space ho)
      hp h.2 h.1 hfl ht
    rcases hb.kind with hcf|rfl
    · have hx : mass T x ≤ price w₁ L * β := by simpa using hb.roof [] List.nil_prefix
      have h₄ := hf₀ r c hr ih hlong G A H Z T x cs β R sc hV hq hd hP hab hv hpo hn hp hz
        hb.pos hcf hx hb.bound hR
      have hm : ∀ B, price f₀ (L+B) ≤ price f' (L+B) :=
        fun _ => price.mono (by unfold f';omega) le_rfl
      exact h₄.relax (hcost₀ z (by omega)) hm (fun _ => Nat.mul_le_mul_left _ (hm _))
    have h₄ := hf r c hr (by omega) ih hlong G A H Z T x cs R sc hD h₃ hab hv hpo hsub hn
      hp hz hb.pos hb.roof hb.bound hR
    have hm : ∀ B, price f (L+B) ≤ price f' (L+B) :=
      fun _ => price.mono (by unfold f';omega) le_rfl
    exact h₄.relax (price.mono (Nat.le_add_right ..) le_rfl) hm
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

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

namespace VASS.Ordinary

theorem even_from_local_gap : EvenFromLocalGap :=
  fun h => even_from_local_quiet (Raw.Terminal.Redemption.Plain.HR.from_gap h)

end VASS.Ordinary
