import Proofs.Upper.VisitPlan.Original
import Proofs.Upper.VisitPlan.Collect
import Proofs.Upper.VisitPlan.Bound
import Proofs.Upper.ReversePayment.Account

namespace VASS.Ordinary.Raw.Terminal

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {N U : Type} [Fintype N] [Fintype U] {S : Positions d n P}
    {l : Fin n} {j : Fee d P} {h : ℕ}
    {f : Fin n → Stock d} {g : N → List (Arc d)} {μ : N → ℝ}
    {e : N → Timeline.Step n T (Fee d P)} {o : Timeline.Step n T (Fee d P)}

theorem Represents.paid (hr : Represents S.letter T e μ f) (hp : Plan (S.job T x y) e μ)
    (hy : ∀ i ∈ T, 0 ≤ y i) : Ledger.Paid T x (List.ofFn f) := by
  intro u hu i hi
  have h : u.length ≤ n := by simpa using hu.length_le
  have hs := hp.stock_nonneg (fun i => hy _ i.2) h (⟨i,hi⟩ : T)
  rw [← hr.at_cut] at hs
  obtain ⟨v,hv⟩ := hu
  rw [← hv,List.take_left] at hs
  exact hs

theorem visit_plan : VisitPlan := by
  intro d n P S T x y L hv hg hp hy he
  refine ⟨hv.consistent hy,fun _ ho => Positions.bounded hg ho,hv.solvable hp he,?_⟩
  intro N _ e μ h
  obtain ⟨f,hf,hr⟩ := collect h
  refine ⟨f,hf,budget_iff.mpr ?_,hr.paid h hy,?_,hr.travel_eq,hr.at_mass x y S⟩
  · rw [hr.usage_eq]
    exact h.fees
  intro i hi
  have hu := h.paid n le_rfl (⟨i,hi⟩ : T)
  rw [← hr.exit,Job.need,if_pos rfl] at hu
  exact hu

end Retain
end VASS.Ordinary.Raw.Terminal
