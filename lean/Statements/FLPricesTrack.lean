import Statements.TrackCost

/-! FL §3.2. Keep each priced moment and insert an empty moment on
either side. At a jump carry zero on the jumping site. Across two
different scaled intervals carry zero on all sites. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel Travel.Pricing
open scoped Classical

variable {d : ℕ} {I J K O : Type}

noncomputable def emptyMoment (x : Moment d I J K O) (a b : O → ℝ) : Moment d I J K O :=
  { x with term := fun k => { x.term k with price := 0, offset := 0 }
           copy := 0
           weight := 0
           input := a
           output := b }

noncomputable def carry (X : Pricing.Track d I J K O) (n : ℕ) (shared : ℕ → Prop)
    (t : ℕ) (i : O) : ℝ :=
  if t+1 < n ∧ shared t ∧ (X t).price i = (X (t+1)).price i then (X t).output i else 0

noncomputable def priorCarry (X : Pricing.Track d I J K O) (n : ℕ) (shared : ℕ → Prop)
    (t : ℕ) : O → ℝ :=
  if t = 0 then 0 else carry X n shared (t-1)

noncomputable def recover (X : Pricing.Track d I J K O) (n : ℕ) (shared : ℕ → Prop) :
    Pricing.Track d I J K O := fun t =>
  let u := t/3
  if t%3 = 0 then emptyMoment (X u) (priorCarry X n shared u) (X u).input
  else if t%3 = 1 then X u
  else emptyMoment (X u) (X u).output (carry X n shared u)

def recoverySpan (n : ℕ) : Span := ⟨0, 3*n⟩

def singleLayout (v : O → ℝ) : Layout O := ⟨fun _ _ => False, fun i _ => v i⟩

variable [Fintype I] [Fintype O]

structure Recoverable (X : Pricing.Track d I J K O) (n : ℕ) (shared : ℕ → Prop)
    (A : Data) (v : O → ℝ) : Prop where
  nonempty : 0 < n
  width : Fintype.card O < A.width
  valid : ∀ t < n, (X t).Valid A 1
  monotone : ∀ t, t+1 < n → ∀ i, (X t).price i ≤ (X (t+1)).price i
  matchStock : ∀ t, t+1 < n → shared t → (X t).output = (X (t+1)).input
  cap : 0 ≤ v
  left : ∀ t < n, (X t).input ≤ v
  right : ∀ t < n, (X t).output ≤ v

end VASS.Ordinary.Raw.Terminal.Redemption.FL
