import Proofs.Upper.Lineup.Chain
import Proofs.Upper.Stretch.Theorem
import Proofs.Upper.Annihilator.Build
import Proofs.Upper.Assembly.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered

noncomputable section

variable {d h l r c M N P R W S Q T D : ℕ}

namespace Lineup

variable {L : Lineup d h}

structure Parts (d h : ℕ) where
  gap : Fin (h+1) → Model d
  side : Fin h → Bool → SideData d
  level : Fin h → Fin d → Row d

def input (L : Lineup d h) : Fin (h+1) → ℕ := Fin.cases 0 (fun i => (L.panel i).period)

def output (L : Lineup d h) : Fin (h+1) → ℕ := Fin.lastCases 0 (fun i => (L.panel i).period)

theorem Prepared.left_period (ha : L.Prepared c M R N W S Q T) (j : Fin (h+1)) :
    Period M R (L.input j) (L.gap j).first := by
  cases j using Fin.cases with
  | zero =>
    rw [input,Fin.cases_zero]
    exact ⟨Nat.zero_le _,fun _ => ha.first⟩
  | succ i =>
    rw [input,Fin.cases_succ]
    have hb := (ha.high i).basis
    exact ⟨hb.le (ha.high i).valid,fun e => (hb.pos.ne' e).elim⟩

theorem Prepared.right_period (ha : L.Prepared c M R N W S Q T) (j : Fin (h+1)) :
    Period M R (L.output j) (L.gap j).last := by
  cases j using Fin.lastCases with
  | last =>
    rw [output,Fin.lastCases_last]
    exact ⟨Nat.zero_le _,fun _ => ha.last⟩
  | cast i =>
    rw [output,Fin.lastCases_castSucc]
    have hb := (ha.high i).basis
    exact ⟨hb.le (ha.high i).valid,fun e => (hb.pos.ne' e).elim⟩

def assemble (L : Lineup d h) (B : Parts d h) : Assembly d h where
  gap := B.gap
  size := L.len
  width := L.width
  slot i := (L.panel i).window (B.side i) (B.level i)

structure Packed (L : Lineup d h) (B : Parts d h) (c M R N W S Q T : ℕ) : Prop where
  ready : L.Prepared c M R N W S Q T
  low : ∀ j, Stretch (L.gap j) M R N (L.input j) (L.output j) (B.gap j)
  high : ∀ i, (L.panel i).Built (B.side i) (B.level i) M S Q T

theorem pos : 0 < Panel.room M := (Nat.succ_pos _).trans_le Panel.ample

theorem sufficient (hp : threshold M ≤ P) : Panel.room M ≤ P := by
  have hk : Panel.room M ≤ volume M := (Nat.le_add_left _ _).trans (Assembly.cubic pos)
  have hv := pos.trans_le hk
  exact (hk.trans ((Nat.le_mul_of_pos_left (volume M) (show 0 < 256 by decide)).trans
    (Nat.le_mul_of_pos_right _ hv))).trans hp

theorem prepare :
    ∃ c, ∀ {d h : ℕ} (L : Lineup d h) (M P R N W S Q T : ℕ),
    0 < N → Scale P R W S Q T → W ≤ 2^M → threshold M ≤ P →
    L.Prepared c M R N W S Q T → ∃ B, L.Packed B c M R N W S Q T := by
  obtain ⟨c,hc⟩ := Panel.build
  refine ⟨c,?_⟩
  intro d h L M P R N W S Q T hn sc hw hp hl
  choose g hg using fun j => stretch_rule _ M R N _ _ hl.dim hn
    (hl.low j) (hl.left_period j) (hl.right_period j)
  choose b f hf using fun i => hc (L.panel i) P R M W S Q T sc hw (sufficient hp) (hl.high i)
  exact ⟨⟨g,b,f⟩,hl,hg,hf⟩

end Lineup
end
end VASS.Ordinary.Raw.Terminal
