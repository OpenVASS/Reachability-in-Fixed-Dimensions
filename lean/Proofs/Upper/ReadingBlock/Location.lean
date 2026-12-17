import Proofs.Upper.ReadingBlock.Trial
import Proofs.Upper.ReadingSections.Admit
import Proofs.Upper.PaidSections.Pure
import Proofs.Upper.ReleaseCuts.First

/-! If placement fails, the low coordinates lose rank and no receiving letter contains a ray in the direction of the net residual. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P a b n k e p q : ℕ} {G : List (Arc d)} {C : Chunk d}
    {T S J : Finset (Fin d)} {H : Space d} {L K c l z i j D M E F B r h : ℕ} {s : ℕ → ℝ} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List (View d P)} {V : View d P}
    {β : ℝ} {Ω : Finset (Letter d P)}
    {cs ds es us vs fs : List (Visit d P)} {W : Visit d P} {A α δ : ℝ}
    {m t' g : List (Stock d)}

theorem Trial.locate {γ τ : ℝ}
    (ht : Trial G C H T S J a b i j k x cs ds es vs Ω β γ τ)
    (hb : PaidBlock G C T S J a i x cs ds es vs fs m t' g)
    (hg : cycleSpace G ≤ H) (hn : 0 < T.card) (hne : Ω.Nonempty) :
    SettledBlock T x cs ds es vs fs ∨ Unplaced G C H T S J a i x cs ds es vs fs Ω m t' g := by
  classical
  by_cases he : ∃ I ∈ Ω, Letter.admits I g.sum
  · exact .inl (settle_at hb ht.full he)
  have hfull := full_of_complete ht.complete hn
  by_cases hs : Ledger.OneSided T g
  · exact .inl (hb.signed ht.used hfull ht.full hs)
  by_cases hr : rankOn (silentSpace H C.waiting) J = rankOn (silentSpace H C.waiting) S
  · obtain ⟨v,hv,hv'⟩ := ht.left.positive
    exact .inl (hb.on_line ht.used hfull ht.full
      ((ht.before.append ht.supply).append ht.payment) hg ht.subset ht.left.subset
      hr ht.left.rank hv hv')
  have hl := (rankOn_mono (silentSpace H C.waiting) ht.subset).lt_of_ne hr
  exact .inr ⟨hb,hl,hs,he,fun h => he (PaidBlock.admit_zero hne h)⟩

theorem Unplaced.no_direction {γ τ : ℝ}
    (hu : Unplaced G C H T S J a i x cs ds es vs fs Ω m t' g)
    (ht : Trial G C H T S J a b i j k x cs ds es vs Ω β γ τ)
    (hg : cycleSpace G ≤ H) (hne : Ω.Nonempty)
    (hr : rankOn (silentSpace H C.waiting) T = dimension (silentSpace H C.waiting)) :
    ∀ i ∈ T \ S, ∀ I ∈ Ω, ∀ v, Letter.admits I v → (∀ j ∈ S, v j = 0) →
      (0 < g.sum i → v i ≤ 0) ∧ (g.sum i < 0 → 0 ≤ v i) :=
  (hu.block.no_ray ((ht.before.append ht.supply).append ht.payment) hg
    (ht.left.rank.trans hr) ht.full hne hu.absent).2

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
