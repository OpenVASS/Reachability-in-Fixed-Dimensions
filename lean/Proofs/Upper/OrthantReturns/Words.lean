import Proofs.Upper.OrthantReturns.Columns
import Proofs.Upper.Playback.Round

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {γ : Row d} {N U : Type} [Fintype N] [Fintype U] {f : N → Stock d}
    {s : N → ℝ} {w₀ : N → List (Arc d)}

omit [Fintype N] in
theorem join_returns (hγ : ∀ i ∈ T, 0 ≤ γ i)
    (hw : ∀ i, Return G T T γ a (w₀ i)) (u : N → ℕ) (b : Finset N) :
    OptionAt G T a γ (∑ i ∈ b, (u i : ℝ) • liftRow (effect (w₀ i))) := by
  classical
  induction b using Finset.induction_on with
  | empty =>
    refine ⟨[],Return.empty G a hγ,?_⟩
    ext; simp [liftRow]
  | @insert i b hi ih =>
    obtain ⟨w,hw',he⟩ := ih
    refine ⟨_,((hw i).iterate (u i)).join hw',?_⟩
    rw [Finset.sum_insert hi,← he]
    ext; simp [liftRow,effect_append]

theorem orthant_offer (hγ : ∀ i ∈ T, 0 ≤ γ i) (h : Travel.Offers G T a γ z) :
    Conic (fun v => OptionAt G T a γ v ∧ SameSigns z v) z := by
  obtain ⟨N,fi,v,s,hv,hs,hz⟩ := h
  choose w hw ew using hv
  let r := fun i => effect (w i)
  have er : ∑ j, s j • liftRow (r j) = z := by simpa only [r,ew] using hz
  obtain ⟨U,fu,t,c,ht,hc,he⟩ := orthant_columns r hs er
  refine ⟨U,fu,fun i => ∑ j, t i j • liftRow (r j),c,fun i => ?_,hc,?_⟩
  · obtain ⟨⟨u,hu⟩,hal⟩ := ht i
    refine ⟨?_,hal⟩
    dsimp only
    rw [← hu]
    exact join_returns hγ hw u _
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm,← er,← he]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_smul]

end Retain
end VASS.Ordinary.Raw.Terminal
