import Proofs.Upper.FundedFragments.Leaves

/-! Addition of site counts, assigned fractions and outside
permissions across adjacent or coincident cuts. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Plain

variable {funds : List (Sponsor d P)} {debt : Sponsor d P}

namespace PendingPlan

theorem empty (hz : Z.Funded T) (hab : a ≤ b) (hp : ∀ i ∈ T, 0 ≤ x i)
    (funds : List (Sponsor d P)) (hδ : 0 ≤ δ) :
    PendingPlan G A Z V T funds δ x a b [] c j k L h := by
  apply NestedWindows.fixed stable
  refine ⟨[],.nil hab,Nat.zero_le _,.ordinary (hz.settles (.refl _)) ?_ _ hδ⟩
  intro u hu i hi
  obtain rfl := List.eq_nil_of_prefix_nil hu
  simpa using hp _ hi

theorem widen (hs : PendingPlan G A Z V T funds δ x a b m c j k L h)
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) :
    PendingPlan G A Z V T funds ε x a b m c j k L h := by
  apply NestedWindows.map hs
  rintro _ _ _ _ ⟨t,ht,hn,he⟩
  exact ⟨t,ht,hn,he.widen hδ hδε⟩

theorem append (hs : PendingPlan G A (Z.part α) V T funds δ x a i p c j k L h)
    (ht : PendingPlan G A (Z.part β) V T funds ε (x+p.sum) l b q c j n L h)
    (hi : i ≤ l) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    PendingPlan G A (Z.part (α+β)) V T funds (δ+ε) x a b (p++q) c j (k+n) L h := by
  apply (NestedWindows.pair hs ht stable).map
  rintro M H _ _ ⟨⟨u,hu,hk,he⟩,v,hv,hn,he'⟩
  refine ⟨u++v,(hu.sub le_rfl hi).append hv,?_,?_⟩
  · rw [List.length_append,Nat.add_mul]
    exact Nat.add_le_add hk hn
  rw [List.map_append]
  exact he.append he' hδ hε hα hβ

theorem join_scaled
    (hs : PendingPlan G A (Z.part α) V T funds δ (σ • x) a i (scaled σ p) c j k L h)
    (ht : PendingPlan G A (Z.part β) V T funds ε
      (σ • (x+p.sum)) l b (scaled σ q) c j n L h)
    (hi : i ≤ l) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    PendingPlan G A (Z.part (α+β)) V T funds (δ+ε) (σ • x)
      a b (scaled σ (p++q)) c j (k+n) L h := by
  rw [append_scaled]
  rw [smul_add,← sum_scaled] at ht
  exact hs.append ht hi hδ hε hα hβ

end PendingPlan

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
