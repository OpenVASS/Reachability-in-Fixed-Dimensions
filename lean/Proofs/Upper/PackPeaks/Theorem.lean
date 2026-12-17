import Proofs.Upper.PackPeaks.Cuts

/-! Preserve both designated visits exactly. Their available
offers and their tests on movements are reused after packing. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Plain

variable {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
variable {u v w : List (Stock d)} {s : Stock d} {us vs : List (Visit d P)} {I : Letter d P}
variable {es gs : List (Visit d P)} {Ω : Finset (Letter d P)} {N Q : ℕ}

theorem pack_first (hv : Visits G A a b (F::us)) (hp : PoolsAt G A (F::us))
    (hb : LetterBlocks n (F::us)) :
    ∃ vs, VisitPack G A a b (F::us) (F::vs) ∧ vs.length ≤ n := by
  change Visits G A a b ([F]++us) at hv
  obtain ⟨j,hl,hr⟩ := hv.divide
  obtain ⟨h₁,h₂⟩ := PoolsAt.divide (cs := [F]) (ds := us) hp
  obtain ⟨vs,hh,hn⟩ := pack_visits G A us hr h₂
    (hb.sublist (List.sublist_cons_of_sublist _ (List.Sublist.refl _)))
  exact ⟨vs,(VisitPack.refl hl h₁).append hh,hn⟩

private theorem complete_split (hs : Greedy.Complete Visit.letter Ω (k+1) cs) :
    ∃ us vs, cs = us++vs ∧ Greedy.Full Visit.letter Ω us ∧
      Greedy.Complete Visit.letter Ω k vs := by
  cases hs with
  | cons h h' => exact ⟨_,_,rfl,h,h'⟩

theorem pack_supply : PackSupply := by
  intro d P a b n k G A F us Ω hv hp hb hn hs
  obtain ⟨ts,ws,he,hf,hh⟩ := complete_split hs
  cases ts with
  | nil =>
    obtain ⟨I,hI⟩ := hn
    obtain ⟨_,h',_⟩ := hf I hI
    contradiction
  | cons E ts =>
    simp only [List.cons_append,List.cons.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    change Visits G A a b ((F::ts)++ws) at hv
    obtain ⟨j,hl,hr⟩ := hv.divide
    obtain ⟨h₁,h₂⟩ := PoolsAt.divide (cs := F::ts) (ds := ws) hp
    obtain ⟨hb₁,hb₂⟩ := LetterBlocks.split (cs := F::ts) (ds := ws) hb
    obtain ⟨vs,hg,hg'⟩ := pack_first hl h₁ hb₁
    obtain ⟨ys,hd,hl',hc⟩ := pack_sections _ _ _ _ hr h₂ hb₂ hh
    exact ⟨vs++ys,hg.append hd,by rw [List.length_append,Nat.succ_mul];omega,
      .cons (hg.full hf) hc⟩

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
