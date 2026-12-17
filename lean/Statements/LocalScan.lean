import Statements.ScanProgress

/-! A local scan only supplies the changes. The number of changes,
the numerical answers to the provisional requests and the restarts
of the lower counters are handled by the induction. -/

namespace VASS.Budget.ScanState

variable {d B n m : ℕ} {P I : Type} [Fintype P]

/-- A restarted scan can use different scales and a new set of
pending sites. The initial bound uses the number of groups. -/
def Window (u : ScanState d P I) :=
  ∃ R W valid, Scan.Safe R W valid u.window

def Local (d B n m : ℕ) (P I : Type) [Fintype P] (T : Requests)
    (pay : ℕ → ℕ) (x : ℕ) (goal : ℕ → Prop) :=
  ∃ live : ScanState d P I → ℕ → Prop,
    (goal x ∨ ∃ u, u.active.length ≤ n ∧ live u x) ∧
    (∀ u a, live u a → Window u ∧ u.inner.card ≤ m) ∧
    ∀ u a, live u a →
      ∃ r ≤ pay a, ∃ Q, Simultaneous T r Q ∧
        ∀ v, Q v → ∃ y ≤ pay v, goal y ∨
          ∃ w, Advance B u w ∧ live w y

def ScanAccounting : Prop :=
  (∃ b, ∀ d B n p m s, d ≤ s → B ≤ s → n ≤ s → p ≤ s → m ≤ s →
    size d B n p m ≤ Ordinary.elementary b s) ∧
  ∀ {d B n m : ℕ} {P I : Type} [Fintype P] {T pay x goal c},
    Local d B n m P I T pay x goal →
    size d B n (Fintype.card P) m ≤ c → Schedule T pay c x goal

end VASS.Budget.ScanState
