import Proofs.Upper.SplitShare.Plans
import Proofs.Upper.ShareBits.Rows

/-! Restriction to a subword, with the actual stock at its start.
An unspent fraction of the outside pool can always be returned. -/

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

theorem Sized.mono (hz : Z.Sized L) (hl : L ≤ M) : Z.Sized M := by
  simpa using hz.part (k := 1) (α := 1) (by simp) (M := M) (by omega)

theorem Ready.mono (hz : Z.Ready G A V T x a b p L) (hl : L ≤ M) :
    Z.Ready G A V T x a b p M :=
  ⟨hz.size.mono hl,hz.cover,hz.funds,hz.grant⟩

theorem Includes.sub (hz : Z.Includes G A a b) (hi : a ≤ i) (hl : l ≤ b) :
    Z.Includes G A i l :=
  fun _ h₁ h₂ => hz _ (hi.trans h₁) (h₂.trans hl)

theorem Includes.sum (hz : Z.Includes G A a b) (hp : OfferedList G A a b p) :
    Z.cone.admits p.sum :=
  hp.aggregate.trans fun _ ⟨_,hl,hr,ho⟩ => hz _ hl hr _ ho

theorem Ready.portion (hz : Z.Ready G A V T x a b p L) (hd : D ⊆ T)
    (hr : rankOn V D = rankOn V T) (hi : a ≤ i) (hl : l ≤ b)
    (hy : y-x ∈ V) (hq : Budget Z.cone p q)
    (hα : 0 < α) (hα' : α ≤ 1) (hk : 1 ≤ (k : ℝ)*α) (hm : (L+1)*k ≤ M+1) :
    (Z.part α).Ready G A V D y i l q M := by
  have hy' : Represents V D (y - (1:ℝ) • x) := by
    rw [one_smul]
    exact ⟨_,hy,fun _ _ => rfl⟩
  have hq' : Budget Z.cone (scaled 1 p) q := by simpa [scaled] using hq
  simpa using hz.subdivide hd hr hi hl hy' hq' zero_lt_one le_rfl hα hα' hk hm

theorem Ready.slice (hz : Z.Ready G A V T x a b (p++q++t) L)
    (hi : a ≤ i) (hl : l ≤ b) (hp : OfferedList G A a b p)
    (ht : OfferedList G A a b t) (hv : p.sum ∈ V)
    (hα : 0 < α) (hα' : α ≤ 1) (hk : 1 ≤ (k : ℝ)*α) (hm : (L+1)*k ≤ M+1) :
    (Z.part α).Ready G A V T (x+p.sum) i l q M := by
  exact hz.portion (Finset.Subset.refl T) rfl hi hl (by simpa using hv)
    (part_budget (hz.cover.sum hp) (hz.cover.sum ht)) hα hα' hk hm

theorem Settles.widen (he : (Z.part α).Settles V T p t)
    (hz : Z.Ready G A V T x a b p L) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    Z.Settles V T p t := by
  obtain ⟨f,g,u,v,h,h₁,h₂,h₃⟩ := he
  refine ⟨f,g,u,v,h,full_grant hz.funds hα hα' h₁,h₂,h₃.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hz.grant.fraction.1.le hα')
    hz.grant.credit

theorem Plan.widen (hs : (Z.part α).Plan G A V T x a b p c j k L h)
    (hz : Z.Ready G A V T x a b p B) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    Z.Plan G A V T x a b p c j k L h := by
  apply NestedWindows.map hs
  rintro _ _ _ _ ⟨t,ht,hn,he,hp⟩
  exact ⟨_,ht,hn,he.widen hz hα hα',hp⟩

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
