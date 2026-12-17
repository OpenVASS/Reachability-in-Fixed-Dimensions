import Proofs.Upper.FaceCut.Service
import Proofs.Upper.PaidVisits.Ask
import Proofs.Upper.RankEases.Theorem

/-! One omission partition of the entire unmarked list suffices.
The bound on sites has no extra factor for the number of visits. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

theorem fixed_cover (hv : Visits G C a j cs) (hp : Ledger.Paid T x (moves cs))
    (he : ∀ h, a < j → Service G C T x a (j-1) M h M (moves cs)) :
    Cover G C T x a j M h cs := by
  intro i l h₁ h₂ h₃
  by_cases hz : cs=[]
  · subst cs
    rw [List.length_nil,zero_mul]
    exact Service.nil h₃ (fun _ hi => hp.start hi)
  have hj := hv.nonnil hz
  exact ((he h hj).mono h₁ (by omega : j-1 ≤ l)).relax le_rfl le_rfl
    (Nat.le_mul_of_pos_left M (List.length_pos_of_ne_nil hz))

theorem ask_plain (h : ∀ u v, Cover G C T x a j (μ u) v cs) :
    Ask G C T x a j cs μ τ l k n := by
  intro i j z _ _ hw
  exact ⟨i,j,⟨le_rfl,le_rfl,(Nat.add_le_add_left
    (Scan.width_mono d (Nat.le_add_left ..)) _).trans hw⟩,h _ _⟩

theorem Y0.ratio (h : Y0 V T L M A (A/b) x cs) (hb : 1 ≤ b) :
    ∀ u, u <+: moves cs → mass T (x+u.sum) ≤ (((2*M+1)*b:ℕ):ℝ)*(A/b) := by
  intro u hu
  rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]
  exact h.cap u hu

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
