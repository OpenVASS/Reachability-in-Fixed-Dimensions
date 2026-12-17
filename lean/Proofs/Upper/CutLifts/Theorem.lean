import Proofs.Upper.CutLifts.Positions

/-! Transfer the conclusion to a list with the same cuts.
The allowance counts every physical coordinate. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {D U K B : ℕ} {I : Letter d P} {J : Letter d B}
    {O : Finset (Fin d)} {p₀ p₁ q₀ q₁ : List (Stock d)}

theorem cut_lifts : CutLifts := by
  rintro ⟨c,hc,h⟩
  refine ⟨c,hc,?_⟩
  intro d P D a b m G A V I T R x p s u v hm hp hpay hr he hs huv hsep K hK
  obtain ⟨S,hg,hi,ho,hvalid,hshort,hV,hcuts⟩ := hm.record hp
  have h₁ : BoundUpdates S.graph (D+1) := by
    rw [hg]
    exact fun e he i => (hm.updates _ he i).trans (Nat.le_succ _)
  have h₂ : FL.ShortOffers S (D+1) := by
    intro j
    obtain ⟨Q,hq,hl,he⟩ := hshort j
    exact ⟨Q,hq,hl.trans (Nat.le_succ _),he⟩
  obtain ⟨j,f,⟨hf,hb,hpaid,hfix⟩,hlift⟩ := h S V T R x s u v
    (hm.dim.trans (Nat.le_succ _)) hm.width hvalid h₁ h₂ (hm.small.mono (Nat.le_succ _)) hV
    hr he (by rwa [ho]) hs huv (by simpa only [FL.reading,ho,levelAt]) hK
  rw [hi,ho] at hb
  simp only [ho] at hfix
  exact ⟨j,List.ofFn f,⟨hcuts f hf,hpaid,hb,hfix⟩,hlift⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
