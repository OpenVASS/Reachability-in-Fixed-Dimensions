import Statements.EvenPrices
import Proofs.Upper.ExceptionalRepair.Theorem
import Proofs.Upper.EvenOptimization.Theorem

/-! The count of repaired words depends only on the entry
parameter. Only after fixing it do we allow the number of
visits, the incoming ratio and the reciprocal credit fraction. -/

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
variable {u v : ℕ → ℝ} {E₀ : Finset ℕ} {s : ℝ} {f : ℕ → ℕ}
    {good bad : Finset (Window d)} {w : Window d}
    {i₀ i₁ i₂ j₀ j₁ j₂ c₀ c₁ : ℕ} {u₀ v₀ : List (Stock d)}
    {g f W W₀ J₀ B₀ U₀ K₀ : ℕ}

namespace Credit

def exceptions (c d D : ℕ) := 2^d*price c (D+1)

def count (u c d D : ℕ) := (price u D+3)*exceptions c d D+3

def factor (L J K : ℕ) := 2*(L+1)*(1+J*(2*K+1))

def capacity (K W B : ℕ) := K*(W+W+1)*B

def ratio (f c w d D L : ℕ) :=
  let W := price w L
  let K := (L+1)*price f D
  let B := factor L (exceptions c d D) K
  let M := capacity K W B
  (W+W)*B*mixFactor d M (price c (D+1))

theorem count_price (u c : ℕ) : ∃ g, ∀ d D, d ≤ D → count u c d D ≤ price g D := by
  let X := {p : ℕ × ℕ // p.1 ≤ p.2}
  let A (p : X) := p.val.2
  have h := RR.start A
  have hd : Within (RR.family A) (fun p => p.val.1) := h.lower fun p => p.property
  have he := ((Within.const 2).pow hd).mul (RR.nested (h.add (.const 1)) c)
  obtain ⟨g,hg⟩ := (((RR.nested h u).add (.const 3)).mul he).add (.const 3)
  exact ⟨g,fun d D h => hg ⟨(d,D),h⟩⟩

theorem ratio_price (f c w : ℕ) :
    ∃ v, ∀ d D L, d ≤ L → D ≤ L → ratio f c w d D L ≤ price v L := by
  let X := {p : ℕ × ℕ × ℕ // p.1 ≤ p.2.2 ∧ p.2.1 ≤ p.2.2}
  let A (p : X) := p.val.2.2
  have h := RR.start A
  have hd : Within (RR.family A) (fun p => p.val.1) := h.lower fun p => p.property.1
  have hD : Within (RR.family A) (fun p => p.val.2.1) := h.lower fun p => p.property.2
  have hc := RR.nested (hD.add (.const 1)) c
  have ht := (Within.const 2).pow hd
  have he := ht.mul hc
  have hW := RR.nested h w
  have hL := h.add (.const 1)
  have hK := hL.mul (RR.nested hD f)
  have hB := ((Within.const 2).mul hL).mul
    ((Within.const 1).add (he.mul (((Within.const 2).mul hK).add (.const 1))))
  have hM := ((hK.mul ((hW.add hW).add (.const 1))).mul hB).add (.const 1)
  have hmix := (((Within.const 2).mul hM).mul ((ht.mul hM).add (.const 1))).mul
    (hc.add (.const 1))
  obtain ⟨v,hv⟩ := ((hW.add hW).mul hB).mul hmix
  exact ⟨v,fun d D L hd hD => hv ⟨(d,D,L),hd,hD⟩⟩

end Credit

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
