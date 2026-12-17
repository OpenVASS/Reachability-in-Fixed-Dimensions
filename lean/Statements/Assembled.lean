import Statements.Assembly

/-! Local size and real-data hypotheses for the assembled terminal
problem. The exterior assignment is integral. Arbitrary private
values on it are permitted to be real. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

noncomputable section

variable {d h l r N M S T Q D P R W : ℕ}

namespace Assembly

open scoped Classical

variable (A : Assembly d h)

def envelope (K : ℕ) := 32*K^3
def coeff (K : ℕ) := (2*K+1)*2^K
def rhs (R K : ℕ) := 2^(R+K)

structure Size (K R : ℕ) : Prop where
  pos : 0 < K
  dim : d ≤ K
  count : h ≤ K
  gaps : ∀ j, Fintype.card (A.gap j).X ≤ K ∧ Fintype.card (A.gap j).R ≤ K
  slots : ∀ i, A.size i ≤ K ∧ A.width i ≤ K
  sides : ∀ i b, Fintype.card (A.side i b).Y ≤ K ∧ Fintype.card (A.side i b).U ≤ K
  localRows : ∀ j, Fits (2^K) (A.gap j).row
  levels : ∀ i, Fits (2^K) (A.slot i).level
  counts : ∀ i k, Fits (2^K) ((A.slot i).column k)
  shifts : ∀ i b, Fits (2^K) (A.side i b).add
  tests : ∀ i b, Fits (2^K) (A.side i b).test
  relations : ∀ j, SmallReadings (rhs R K) (A.gap j).row (A.gap j).old
  across : ∀ i k, (read ((A.slot i).level k) (A.original ∘ A.port i false) -
    read ((A.slot i).level k) (A.original ∘ A.port i true)).natAbs ≤ rhs R K

structure Local : Prop where
  space : A.LevelData
  support : ∀ i, Supported (A.slot i).active (A.slot i).space
  mem : ∀ i k a, liftRow ((A.slot i).column k a) ∈ (A.slot i).space
  init : ∀ i b, (A.side i b).Initialize (A.slot i).active

def endOld (i : Fin h) (b : Bool) :=
  (A.side i b).shifted (A.designated ∘ A.port i b) (A.side i b).old

structure Data (n : (i : Fin h) → Fin (A.size i) → Fin (A.width i) → ℝ)
    (z : (i : Fin h) → Fin (A.size i+1) → Stock d) (E : Fin h → ℝ) : Prop where
  positive : ∀ i, 0 ≤ E i
  old : ∀ i b j, 0 ≤ (A.side i b).old j
  counts : ∀ i k j, 0 ≤ n i k j
  stocks : ∀ i k j, 0 ≤ z i k j
  side : ∀ i b j, -E i ≤ evaluate ((A.side i b).test j)
    (Sum.elim (A.designated ∘ A.port i b) (A.side i b).old)
  start : ∀ i j, |A.endOld i false j - z i 0 j| ≤ E i
  finish : ∀ i j, |z i (Fin.last (A.size i)) j - A.endOld i true j| ≤ E i
  balance : ∀ i k j, |defect (z i) ((A.visits i).gain (n i)) k j| ≤ E i

def ReadyRule : Prop :=
  ∀ {d h : ℕ} (A : Assembly d h) (K R : ℕ) n z E,
    A.Size K R → A.Local → A.Data n z E →
    A.system.extent ≤ envelope K ∧ coeff K ≤ 2^(envelope K) ∧
    SmallReadings (2^(R+envelope K)) A.row A.original ∧
    A.system.Valid (coeff K) ∧ A.system.Initialize ∧
    A.system.Separate A.designated (rhs R K) ∧ A.system.Design A.designated n z (rhs R K) E

end Assembly
end
end VASS.Ordinary.Raw.Terminal
