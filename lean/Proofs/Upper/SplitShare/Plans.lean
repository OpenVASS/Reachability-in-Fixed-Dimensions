import Proofs.Upper.SplitShare.Books

/-! At the join it is enough that the first receipt preserve the
sum on the tests of the current call. The two plans use common
nested windows, so their coefficients simply add. -/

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

namespace Reservation

theorem Serves.append (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : (Z.part α).Serves G A V T x a i M h N p)
    (ht : (Z.part β).Serves G A V T (x+p.sum) i b M h n q) :
    (Z.part (α+β)).Serves G A V T x a b M h (N+n) (p++q) := by
  obtain ⟨l,hl,hn,he,hp⟩ := hs
  obtain ⟨r,hr,hn',he',hp'⟩ := ht
  refine ⟨l++r,hl.append hr,by rw [List.length_append]; exact Nat.add_le_add hn hn',?_⟩
  rw [List.map_append]
  refine ⟨he.merge hα hβ he',hp.append (hp'.mono ?_)⟩
  intro j hj
  simp only [Pi.add_apply,(he.account.on_tests hj).1,le_refl]

namespace Plan

theorem append (h₁ : (Z.part α).Plan G A V T x a i p c j k L h)
    (h₂ : (Z.part β).Plan G A V T (x+p.sum) l b q c j n L h)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hi : i ≤ l) :
    (Z.part (α+β)).Plan G A V T x a b (p++q) c j (k+n) L h := by
  apply (NestedWindows.pair h₁ h₂ service_stable).map
  intro M H _ _ hh
  rw [Nat.add_mul]
  exact (hh.1.mono le_rfl hi).append hα hβ hh.2

theorem transfer (hs : Z.Plan G A V T x a b q c j k L h) (he : Preserves p q) :
    Z.Plan G A V T x a b p c j k L h := by
  apply NestedWindows.map hs
  rintro _ _ _ _ ⟨t,ht,hn,hr,hp⟩
  exact ⟨_,ht,hn,hr.transfer he,hp⟩

theorem mono (hs : Z.Plan G A V T x a b p c j k L h) (ha : i ≤ a) (hb : b ≤ l) :
    Z.Plan G A V T x i l p c j k L h :=
  NestedWindows.map hs (fun _ _ _ _ hh => hh.mono ha hb)

theorem step (hj : 2 ≤ j)
    (go : ∀ (R : ℕ → ℕ) (s t z : ℕ), Monotone R → s + Scan.width d (k+z) ≤ t →
      ∃ i l, WindowLeft d s t z i l ∧
        let M := selectionCost c j 1 (L+R i)
        Z.Plan G A V T x a b m c (j-1) (k*M) M (R l)) :
    Z.Plan G A V T x a b m c j k L h := by
  apply (NestedWindows.step hj).mpr
  intro R s t z hR _ hw
  obtain ⟨i,l,h₁,h₂⟩ := go R s t z hR hw
  refine ⟨i,l,h₁,?_⟩
  apply NestedWindows.map h₂
  intro N r hm _ hs
  apply hs.relax le_rfl le_rfl
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ N*N^(j-1) := Nat.mul_le_mul_right _ hm
    _ = N^j := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]

end Plan
end Reservation

theorem merge_share : MergeShare := by
  intro d a b i l c j k n L h G A Z V T x p q α β hα hβ hi h₁ h₂
  exact h₁.append h₂ hα hβ hi

end VASS.Ordinary.Raw.Terminal.Redemption
