import Proofs.Upper.ShareBits.Rows
import Proofs.Upper.StockShare.Inherit

/-! A single donor handles every future subset retaining the original rank.
Its comparison bits can be computed before any visits have been replaced. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {c b : Stock d} {f g s t a m u' v' p' q' r' : List (Stock d)}
    {α β : ℝ}
variable {I : Type} {A : I → Allowance d →ₗ[ℝ] ℝ}
    {a₀ a₁ a₂ : Allowance d} {σ ξ η ρ γ : ℝ}
variable {L : ℕ} {W : Letter d L} {C B : Visit d L} {cs ds : List (Visit d L)}
    {F : Letter d L → I → Allowance d →ₗ[ℝ] ℝ}
    {Ω : Finset (Refined d L I)}

theorem refined_card (d L : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (Refined d L I) = Fintype.card (Letter d L) * 2^(2^d * Fintype.card I) := by
  unfold Refined
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_finset,Fintype.card_fin,Fintype.card_bool]

theorem same_bits (he : refineVisit H x F B = refineVisit H x F C)
    (T : Finset (Fin d)) (j : I)
    (hv : gap H T x ≤ F C.letter j (allowance C.moves)) :
    gap H T x ≤ F C.letter j (allowance B.moves) := by
  have hh : B.letter = C.letter := congrArg Prod.fst he
  have hb := congrFun (congrArg Prod.snd he) (T,j)
  change decide (gap H T x ≤ F B.letter j (allowance B.moves)) =
    decide (gap H T x ≤ F C.letter j (allowance C.moves)) at hb
  rw [hh] at hb
  exact of_decide_eq_true (hb.trans (decide_eq_true hv))

theorem donor (h : SoundRows C.letter (F C.letter))
    (he : refineVisit H x F B = refineVisit H x F C)
    (hr : R ⊆ D) (hq : rankOn H R = rankOn H D) (hp : Retain.Budget C.letter C.moves p)
    (hm : Represents H R (y-x)) (ht : 0 < ξ) (ht' : ξ ≤ 1) :
    Share H D R (F C.letter) y (allowance p) (ξ • allowance B.moves) 0 ξ ξ := by
  have hs : Share H D D (F C.letter) x (allowance C.moves) (allowance B.moves) 0 1 1 := by
    refine ⟨Finset.Subset.refl _,le_rfl,⟨zero_lt_one,le_rfl⟩,⟨zero_lt_one,le_rfl⟩,?_,?_⟩
    · intro T _ _ j hv
      rw [one_mul]
      exact same_bits he T j hv
    exact fun _ _ _ _ _ _ _ h => h
  have hu := hs.restrict (y:=y) (a₁:=allowance p) hr hq zero_lt_one le_rfl ht ht'
    (by simpa only [one_smul] using hm) (by simpa only [one_smul] using h.budget hp)
  simpa only [one_mul,mul_one] using hu

theorem share_bits : ShareBits := by
  intro d L I fi de H x F Ω cs ds hr hu hf
  refine ⟨refined_card ..,?_⟩
  intro C hc
  obtain ⟨B,hb,he⟩ := hf _ (hu C hc)
  exact ⟨B,hb,congrArg Prod.fst he,fun _ _ _ _ _ => donor (hr _) he⟩

end VASS.Ordinary.Raw.Terminal.Redemption
