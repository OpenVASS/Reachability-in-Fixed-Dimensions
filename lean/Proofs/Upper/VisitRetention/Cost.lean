import Proofs.Upper.VisitRetention.Positions
import Proofs.Upper.RetentionCost.Theorem
import Proofs.Upper.OmitTests.Mass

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
variable {H M : ℕ} {base : Fin n → Config d}

theorem from_prices (hs : S.Valid) (hg : BoundUpdates S.graph L)
    (hp : Ledger.Paid T x (List.ofFn S.old)) (hy : ∀ i ∈ T, 0 ≤ y i)
    (he : ∀ i ∈ T, y i ≤ (x+(List.ofFn S.old).sum) i)
    (hh : 1 ≤ H) (hk : 10*H ≤ K)
    (hc : (S.job T x y).Positive (rateBound d P L) H) :
    ∃ f : Fin n → Stock d, (∀ t, S.offers t (f t)) ∧
      Budget S.letter (List.ofFn S.old) (List.ofFn f) ∧ MeetsRequest T K x y (List.ofFn f) := by
  obtain ⟨hq,hb,hj,hu⟩ := visit_plan S T x y L hs hg hp hy he
  have hb' : (1:ℝ) ≤ rateBound d P L := by exact_mod_cast rateBound_pos d P L
  obtain ⟨N,fi,e,μ,hm,hd,hl,ha⟩ :=
    retention_cost _ _ _ hb' (by exact_mod_cast hh) hq hb hj hc
  obtain ⟨f,hf,hr,hp',he',ht,hs'⟩ := hu e μ hm
  refine ⟨f,fun t => (hf t).1,hr,hp',he',?_,?_⟩
  · rw [ht]
    have h : size (S.job T x y).request = mass T y := (mass_subtype T y).symm
    rw [h] at hl
    exact hd.trans (hl.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hk) (mass_nonneg hy)))
  intro u h
  have h₁ : u.length ≤ n := by simpa using h.length_le
  have h₂ := ha u.length h₁
  rw [← hs',show size (S.job T x y).start = mass T x from (mass_subtype T x).symm] at h₂
  obtain ⟨v,hv⟩ := h
  rw [← hv,List.take_left] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 6*H ≤ K by omega)) (mass_nonneg (hp' u ⟨v,hv⟩)))

end Retain
end VASS.Ordinary.Raw.Terminal
