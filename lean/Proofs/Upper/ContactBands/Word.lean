import Proofs.Upper.ContactBands.Test

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}
variable {j u v : Fin n} {H : Space d}
variable {V E N B M : ℕ} {τ : Fin n → Fin V} {I : Finset (Fin d)}
variable {X Y A C z q g o t₀ t₁ : ℕ} {F W : Finset (Fin d)}
    {U R : ℕ → ℕ} {score : ℕ → Fin d → ℕ}
    {P : ℕ → ℕ → Fin n → Stock d → Prop}

theorem Permits.shrink (hp : Permits W F m a score P τ X r) (hl : l ≤ r) :
    Permits W F m a score P τ X l :=
  fun u v h hv => hp u v h (hv.trans_le hl)

theorem Restart.shrink (hr : Restart W F m a score P U R A r E) (hl : l ≤ r) :
    Restart W F m a score P U R A l E :=
  fun i hi v hv => hr i hi v (hv.trans hl)

theorem branches (x y z E : ℕ) (he : 0 < E) :
    ((4*x+1)*E + (E+(4*y+1)*E+1)) + (4*z+1)*E ≤ (4*(x+y+z+1)+1)*E := by
  simp only [add_mul,one_mul,mul_add]
  omega

theorem Decisions.pay {τ : Fin n → Fin (U (R A))}
    (hd : Decisions m a τ ((J.card*U (R A)+1)*(2*d)) l r N)
    (h : Labels W m score U P) (hm : Monotone R) (ha : ∀ k, 0 ≤ a k)
    (hp : Permits W F m a score P τ (R A) r)
    (hr : Restart W F m a score P U R A r E) (he : 0 < E) :
    Pays m a P U R A l r ((4*N+1)*E) := by
  induction hd with
  | leaf hl =>
    exact (Pays.easy h hm ha hl).enlarge (by simpa using he)
  | test hc _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨hj,hv,hk,hw⟩ := hc.nest
    have hl := hv.trans ((Nat.le_succ _).trans (hk.trans hw))
    have h₁ := ih₁ (hp.shrink hl) (hr.shrink hl)
    have h₂ := ih₂ (hp.shrink hw) (hr.shrink hw)
    have h₃ := ih₃ hp hr
    have ht := hc.test h hm hp hr h₂
    have hjk := hv.trans ((Nat.le_succ _).trans hk)
    exact ((h₁.joint ht hj hjk h hm).joint h₃ (hj.trans hjk) hw h hm).enlarge
      (branches _ _ _ _ he)

end StockPath
end VASS.Ordinary.Raw.Terminal
