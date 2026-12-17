import Statements.SuffixPlan
import Proofs.Upper.SuffixPayment.Theorem

/-! Combine promises before the inner heights are known.
The old running stock supplies the interface on every test. -/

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

namespace PayService

theorem relax (hs : PayService G A T x a b m ds α M h n)
    (hm : M ≤ M') (ht : h' ≤ h) (hn : n ≤ n') :
    PayService G A T x a b m ds α M' h' n' := by
  obtain ⟨t,hts,hl,he,hp⟩ := hs
  exact ⟨t,hts.relax hm ht,hl.trans hn,he,hp⟩

theorem append (hs : PayService G A T x a i p ds α M h k)
    (hs' : PayService G A T (x+p.sum) l b q ds β M h n)
    (hi : i ≤ l) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    PayService G A T x a b (p++q) ds (α+β) M h (k+n) := by
  obtain ⟨u,hu,hk,he,hp⟩ := hs
  obtain ⟨v,hv,hn,he',hq⟩ := hs'
  refine ⟨u++v,(hu.sub le_rfl hi).append hv,by rw [List.length_append]; exact Nat.add_le_add hk hn,?_⟩
  rw [List.map_append]
  exact ⟨he.append he' hα hβ,hp.append (hq.mono (fun i hi => by simp [he.on_tests hi]))⟩

end PayService

namespace PlanFor

theorem stable :
    Stable (fun M t => PayService G A T x a b m ds α M t (k*M^j)) :=
  fun hm ht hh => hh.relax hm ht (Nat.mul_le_mul_left k (Nat.pow_le_pow_left hm j))

theorem relax (hp : PlanFor G A T x a b m ds α c j k L h)
    (hc : c ≤ f₀) (hk : k ≤ n) (hl : L ≤ M) (ht : h' ≤ h) :
    PlanFor G A T x a b m ds α f₀ j n M h' := by
  apply (NestedWindows.relax hp stable hc hk hl ht).map
  exact fun _ _ _ _ h' => h'.relax le_rfl le_rfl (Nat.mul_le_mul_right _ hk)

theorem sub (hp : PlanFor G A T x a b m ds α c j k L h)
    (ha : i ≤ a) (hb : b ≤ l) :
    PlanFor G A T x i l m ds α c j k L h := by
  apply NestedWindows.map hp
  rintro _ _ _ _ ⟨t,ht,hn,he⟩
  exact ⟨t,ht.sub ha hb,hn,he⟩

theorem append (hs : PlanFor G A T x a i p ds α c j k L h)
    (hs' : PlanFor G A T (x+p.sum) l b q ds β c j n L h)
    (hi : i ≤ l) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    PlanFor G A T x a b (p++q) ds (α+β) c j (k+n) L h := by
  apply (NestedWindows.pair hs hs' stable).map
  intro M H _ _ hh
  rw [Nat.add_mul]
  exact hh.1.append hh.2 hi hα hβ

theorem ordinary (hp : Plan G A T x a b m c j k L h)
    (hv : Visits G A i l ds) (hα : 0 ≤ α) :
    PlanFor G A T x a b m ds α c j k L h := by
  apply NestedWindows.map hp
  rintro _ _ _ _ ⟨t,ht,hn,he,hp⟩
  exact ⟨t,ht,hn,.unused hv hα he,hp⟩

theorem reserved (hp : ((deposit T F).part α).Plan G A V R x a b m c j k L h)
    (hv : Visits G A i l ds) (hf : F ∈ ds) (hα : 0 ≤ α)
    (hs : R ⊆ T) (hr : rankOn V R = rankOn V T) (ho : FreeOrder (T \ R) x m) :
    PlanFor G A T x a b m ds α c j k L h := by
  apply NestedWindows.map hp
  rintro _ _ _ _ ⟨t,ht,hn,he,hp⟩
  exact ⟨t,ht,hn,Payment.extend hv hf hα (Payment.single he hs hr),
    (he.account.lift ((rank_iff hs).mp hr)).restore hp ho⟩

end PlanFor

end Plain

end VASS.Ordinary.Raw.Terminal.Redemption
