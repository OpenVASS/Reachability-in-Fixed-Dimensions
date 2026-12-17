import Statements.PackedSupport
import Proofs.Upper.PackPeaks.Theorem

/-! An empty band identifies the coordinates to be held
below the threshold and the peaks needed in the last group. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection

variable {d P L M a b c e h i j k l n r X M' h' n' : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D : Finset (Fin d)}
    {x y z : Stock d} {p q m t : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}

namespace Plain

variable {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
variable {u v w : List (Stock d)} {s : Stock d} {us vs : List (Visit d P)} {I : Letter d P}
variable {es gs : List (Visit d P)} {Ω : Finset (Letter d P)} {N Q : ℕ}
variable {S : Finset (Fin d)} {ℓ K : ℕ} {r₀ : ℝ} {ys ws : List (Visit d P)}

theorem packed_band (hc : B.Valid d C L U₀ H₀)
    (hv : Visits G A a b vs) (hp : PoolsAt G A vs) (hb : LetterBlocks n vs)
    (hr : Repeated B ℓ R x ys vs) :
    ∃ j ≤ d, ∃ D ⊆ R, Ceiling D x ys (B.small ℓ j) ∧
      ∃ ds, VisitPack G A a b vs ds ∧ ds.length ≤ (d+1)*n ∧
        ∀ i ∈ R \ D, ∃ ts, ts <+: ds ∧
          (C:ℝ)*B.small ℓ j ≤ B.supply ℓ * (x+(moves ys).sum+(moves ts).sum) i := by
  classical
  obtain ⟨j,hj,he⟩ := empty_band R (fun i j => Seen i x ys (B.small ℓ j)) (by
    rintro i _ l m hl ⟨us,hu,h⟩
    exact ⟨us,hu,(hc.increasing ℓ hl).trans h⟩)
  let D := R.filter fun i => ¬ Seen i x ys (B.small ℓ j)
  have hseen : ∀ i ∈ R \ D, Seen i (x+(moves ys).sum) vs (B.small ℓ (j+1)) := by
    intro i hi
    obtain ⟨hi,h⟩ := Finset.mem_sdiff.mp hi
    apply hr i hi _ (by omega) (he i hi _)
    by_contra hn
    exact h (Finset.mem_filter.mpr ⟨hi,hn⟩)
  choose! f hf ht using hseen
  obtain ⟨ds,hd,hn,hq⟩ := pack_peaks G A vs (R \ D) f hv hp hb hf
  refine ⟨j,hj,D,Finset.filter_subset ..,?_,ds,hd,?_,?_⟩
  · intro us hu i hi
    exact le_of_not_ge (fun h => (Finset.mem_filter.mp hi).2 ⟨us,hu,h⟩)
  · have h : (R \ D).card ≤ d := by simpa using Finset.card_le_univ (R \ D)
    exact hn.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))
  intro i hi
  obtain ⟨ts,hp',ht'⟩ := hq i hi
  refine ⟨ts,hp',?_⟩
  rw [ht']
  exact (hc.peak ℓ j hj).trans (mul_le_mul_of_nonneg_left (ht i hi) (hc.part _).1.le)

theorem support_length (h₁ : cs.length ≤ n) (h₂ : us.length ≤ T.card*n)
    (h₃ : es.length ≤ n) (h₄ : vs.length ≤ (d+1)*n) (F E : Visit d P) :
    (cs++(F::us)++(E::es)++vs).length ≤ supportSize d n := by
  have ht : T.card ≤ d := by simpa using Finset.card_le_univ T
  have h₂' := h₂.trans (Nat.mul_le_mul_right n ht)
  simp only [List.length_append,List.length_cons,supportSize,Nat.add_mul,Nat.mul_add,
    Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at h₄ ⊢
  omega

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
