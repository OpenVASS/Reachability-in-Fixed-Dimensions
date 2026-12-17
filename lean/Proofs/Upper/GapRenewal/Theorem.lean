import Statements.GapRenewal
import Proofs.Upper.FloorRenewal.Theorem
import Proofs.Upper.CriticalRenewal.Theorem

/-! Only the second scale in HR §3 still requires a choice.
Both alternatives use the same earlier induction hypotheses. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Bounds

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
variable {f g s t w u W : ℕ} {μ ν R₀ : ℕ → ℕ}

theorem from_gap (main : GapRenewal) : CriticalRenewal := by
  intro s
  obtain ⟨g,hg⟩ := main s
  obtain ⟨h,hh⟩ := floor_renewal s
  refine ⟨g+h,?_⟩
  intro e w u
  obtain ⟨f,c₀,hf⟩ := hg e w u
  obtain ⟨t,ht⟩ := hh e w u
  refine ⟨f+t,c₀,?_⟩
  intro r c hr hc ih hw d L a b P G A H Z T x cs β R sc V hs hk hP hab hv hp hsub
    hn hpaid hz hb hR
  rcases hb.kind with hfl|rfl
  · have hx : mass T x ≤ price w L * β := by simpa using hb.roof [] List.nil_prefix
    have h₁ := ht r c hr ih hw G A H Z T x cs β R sc hs hk.2.2.1 hk.1.le hP hab hv hp hn
      hpaid hz hb.pos hfl hx hb.bound hR
    have h₂ (i) := price.mono (Nat.le_add_left t f) (le_refl (L+i))
    exact h₁.relax (Budget.elementary_index (Nat.le_add_left h g) _)
      h₂ (fun _ => Nat.mul_le_mul_left _ (h₂ _))
  have h₁ := hf r c hr hc ih hw G A H Z T x cs R sc hs hk hP hab hv hp hsub hn hpaid hz
    hb.pos hb.roof hb.bound hR
  have h₂ (i) := price.mono (Nat.le_add_right f t) (le_refl (L+i))
  exact h₁.relax (Budget.elementary_index (Nat.le_add_right g h) _)
    h₂ (fun _ => Nat.mul_le_mul_left _ (h₂ _))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain

namespace VASS.Ordinary

theorem even_from_gap : EvenFromGap :=
  fun h => even_from_critical (Raw.Terminal.Redemption.Plain.from_gap h)

end VASS.Ordinary
