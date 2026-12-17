import Statements.LongWord
import Proofs.Upper.LightPlan.Theorem

/-! Apply a one-component test followed by a word rule in each
component met by the interval. Old entrances differ by silent
movements. Waiting rows can be set to zero even on arbitrary
inherited stock lists. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {U E n' : ℕ} {J : Finset (Fin d)}
variable {Q : Range} {Z : Space d} {B' : ℕ}

open Alphabet

variable {D₀ Q₀ Q₁ : Range} {g₀ g₁ f₀ f₁ : ℕ}

theorem waiting_zero (sc : Scene G A H L) (ho : OfferedList G A a b m)
    (hp : Ledger.Paid T x m) :
    ∃ y ∈ silentSpace ⊤ A.waiting, Ledger.Paid T y m ∧ ∀ i ∈ T, y i ≤ x i := by
  let y : Stock d := fun i => if i ∈ A.waiting then 0 else x i
  refine ⟨y,⟨Submodule.mem_top,fun _ h => if_pos h⟩,?_,?_⟩
  · intro u hu i hi
    by_cases hw : i ∈ A.waiting
    · have hs : u.sum ∈ silentSpace H A.waiting := sum_mem_space
        (fun v hv => silent_offers sc.space ho _ (hu.subset hv))
      simp [y,hw,hs.2 i hw]
    simpa [y,hw] using hp _ hu i hi
  intro i hi
  by_cases hw : i ∈ A.waiting
  · simpa [y,hw] using hp.start hi
  simp [y,hw]

theorem inherited_step (g : ℕ) :
    ∃ e₀, ∀ f, ∃ c₀, ∀ {Q Q₀ : Range} {r e c : ℕ},
    3 ≤ r → e₀ ≤ e → c₀ ≤ c →
    (∀ {d p} (V : Space d) T, Q₀ r p V T → ∀ l, l < p → Q r l V T) →
    WordAt Q r c f g → Inherited Q₀ e c r := by
  obtain ⟨k,hk⟩ := slot_reduce g
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨u,hu⟩ := ((h.add (.const 1)).mul (h.elementary k)).pair (h.add (.const 1))
  refine ⟨u,?_⟩
  intro f
  obtain ⟨w,hw⟩ := hk f
  refine ⟨w,?_⟩
  intro Q Q₀ r e c hr he hc down rule d L a l X h G A H T x m sc hd hl ho hp hX
  have hl₀ := (price.base ..).trans hX
  have ht := (price.pad he le_rfl).trans hX
  have hi : (L+1)*elementary k L ≤ X := (hu L).1.trans ht
  have hn : L+1 ≤ X := (hu L).2.trans ht
  obtain ⟨y,hy,hp',heq⟩ := waiting_zero sc ho hp
  let μ := fun t => price w (L+t)
  have hμ : Monotone μ := fun _ _ h => price.mono le_rfl (Nat.add_le_add_left h _)
  have go (R : ℕ → ℕ) (hR : Monotone R) : AtSlot G A ⊤ T c (r-1) μ R (elementary k L) := by
    intro i l y t hslot ho _ hp
    exact hw G A H T y t R hr rule sc sc.dim le_rfl sc.length sc.updates
      (down _ _ hd) hslot ho hp hR
  have ans := Choice.finish (fun R hR => interval (go R hR) hμ hR le_top sc.length sc.run
    hl ho hy hp') (show 2 ≤ r by omega) hi hn
      (fun t => selectionCost.mono hc (by omega) le_rfl (Nat.add_le_add_right hl₀ t)) (h := h)
  apply NestedWindows.map ans
  rintro _ _ _ _ ⟨t,ht,hn,hq,hpay⟩
  exact ⟨t,ht,hn,hq,hpay.mono heq⟩

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
