import Proofs.Upper.SuffixPlan.Share

/-! Return the remaining share and turn the payments into sites.
The common peak test is made at the first donor's last cut. -/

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

theorem PayService.finish
    (hs : PayService G A T x a F.first p (F::ds) α M h k)
    (hM : P+visitCap d P P ≤ M)
    (hv : Visits G A F.first (b+1) (F::ds)) (ht : AllRaised G A h F.last)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hp : Ledger.Paid T x (p++moves (F::ds))) :
    Service G A T x a b M h (k+(F::ds).length) (p++moves (F::ds)) := by
  obtain ⟨t,hs,hn,he,hq⟩ := hs
  obtain ⟨u,hu,hb,hp'⟩ := he.finish hv hα hα' hp hq
  obtain ⟨v,hv',hv''⟩ := visit_pools G A h _ _ _ hv ht u hu
  refine ⟨t++v,hs.append (hv'.relax hM le_rfl),?_,?_⟩
  · rw [List.length_append,← List.length_map (as := v) (f := Site.move),
        hv'',← List.Forall₂.length_eq hu]
    exact Nat.add_le_add_right hn _
  rw [List.map_append,hv'']
  exact ⟨hb,hp'⟩

theorem PlanFor.finish
    (hs : PlanFor G A T x a F.first p (F::ds) α c j k L h)
    (hl : 1 ≤ L) (hL : P+visitCap d P P ≤ L)
    (hv : Visits G A F.first (b+1) (F::ds)) (ht : AllRaised G A h F.last)
    (hα : 0 ≤ α) (hα' : α ≤ 1) (hp : Ledger.Paid T x (p++moves (F::ds))) :
    Plan G A T x a b (p++moves (F::ds)) c j (k+(F::ds).length) L h := by
  apply (NestedWindows.relax hs PlanFor.stable le_rfl (Nat.le_add_right _ (F::ds).length)
    le_rfl le_rfl).map
  intro M H hm hh hs'
  have ht' : AllRaised G A H F.last := fun _ hi => (ht _ hi).lower hh
  apply (hs'.finish (hL.trans hm) hv ht' hα hα' hp).relax le_rfl le_rfl
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos (hl.trans hm))) _

theorem suffix_plan : SuffixPlan := by
  refine ⟨?_,?_,?_⟩
  · intro d P a b i l c j k n L h G A T x p q cs α β hi hα hβ hs hs'
    exact hs.append hs' hi hα hβ
  · intro d P a b i l c j k L h G A V T R x p cs F α hv hf hα hr he ho hs
    exact PlanFor.reserved hs hv hf hα hr he ho
  · intro d P a b c j k L h G A T x p F ds α hl hL hv ht hα hα' hp hs
    exact hs.finish hl hL hv ht hα hα' hp

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
