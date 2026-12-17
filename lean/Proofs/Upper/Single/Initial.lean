import Proofs.Upper.Single.Rank
import Proofs.Upper.RankStep.Theorem

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}


open Chain Bounds

variable {r k n : ℕ}

structure Data (J : Journey d) (L : ℕ) : Prop where
  length : J.graph.length ≤ L
  updates : BoundUpdates J.graph L
  run : Run J.graph J.start J.word J.finish
  start : Linear.Bounded L J.start.stock
  finish : Linear.Bounded L J.finish.stock

theorem Data.mono (h : Data J L) (he : L ≤ B) : Data J B :=
  ⟨h.length.trans he,fun _ ha _ => (h.updates _ ha _).trans he,h.run,
    h.start.mono he,h.finish.mono he⟩

def Smaller (J : Journey d) (B r : ℕ) :=
  ∃ K : Journey d, Data K B ∧ cycleRank K.graph ≤ r ∧
    ∀ n, Short K.instanceOf n → Short J.instanceOf n

theorem first_step : ∃ c, ∀ {d : ℕ} (J : Journey d) (L r : ℕ),
    0 < L → d ≤ L → Data J L → TopSlot J.instanceOf r →
    let B := elementary c L
    Short J.instanceOf B ∨ Smaller J B (r-1) := by
  obtain ⟨a,ha⟩ := visit_with_floors
  obtain ⟨b,hb⟩ := joint
  obtain ⟨c,hc⟩ := next_size a b
  refine ⟨c,?_⟩
  intro d J L r hL hd h ht B
  let M := elementary a L
  let T := elementary b M
  have hM : L ≤ M := (Nat.le_add_right ..).trans (elementary_ge a L)
  have h₁ : T ≤ B := (hc L).1
  have h₂ : L+2*((T+1)*M) ≤ B := (hc L).2
  have hl : L ≤ B := by omega
  rcases ht with ⟨hr,he⟩
  rcases hr.eq_or_lt with e|e
  · obtain ⟨hs,hf⟩ := he e
    rcases ha J L T hd h.length h.updates hs h.run hf with hp|⟨K,hK⟩
    · left
      have hm := hL.trans_le hM
      have hs' := hb M (.visit J) hm (hd.trans hM) hm (h.start.mono hM)
        (h.finish.mono hM) hp
      exact Exec.weaken hs' h₁
    · right
      have hk : cycleRank K.graph < r := hK.rank.trans_le e.le
      refine ⟨K,⟨hK.length.trans (show (T+1)*M ≤ B by omega),fun _ g _ => (hK.updates _ g _).trans hl,
        hK.run,hK.start.symm ▸ h.start.mono hl,hK.finish.symm ▸ h.finish.mono hl⟩,
        by omega,?_⟩
      intro n hn
      apply hK.project J.start.stock J.finish.stock n
      rw [← hK.start,← hK.finish]
      exact hn
  · right
    change cycleRank J.graph < r at e
    exact ⟨J,h.mono hl,by omega,fun _ h => h⟩

end VASS.Ordinary.Raw
