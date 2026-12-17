import Proofs.Upper.ReachLoop.Enter
import Proofs.Upper.Reversible.Prepare

namespace VASS.Ordinary.Raw.Reward.Access

open Rounding Journey Travel
variable {d m L M N B D E F K T X H p q r b : ℕ} {J : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {S : Finset (Fin d)}

open Reversible

def length (K b : ℕ) := endFactor b+K

def price (K b : ℕ) :=
  b + length K b + 1 + (K+K+1) + 8*(length K b*K) + (markFactor b+1)*K

theorem walk (s : Schedule J K b) (hf : Paid J) (hp : 0 < b)
    (hw : Walk J.graph p w p) (hne : w ≠ []) (hl : w.length ≤ K)
    (hd : D + K*(K+K) + K*K ≤ b) (hB : price K b ≤ B) :
    ∃ u, Walk J.graph J.start.pc u J.start.pc ∧ u.length ≤ B ∧
      ∀ N X, B ≤ X → Keeps J.start J.finish (effect w) N X →
        ∃ a : Config d, a.pc = J.start.pc ∧ Flat J.graph J.start a B ∧
          (∀ l, 8*(effect u l).natAbs ≤ X) ∧
          (∀ l, min D (J.start.stock l) ≤ a.stock l) ∧
          (∀ l, effect w l < 0 → 0 < N → X ≤ a.stock l) ∧
          ∀ l, (a.stock l : ℤ) = J.start.stock l + effect u l + (N : ℤ)*effect w l := by
  have hv : BoundUpdates J.graph b := fun _ h i => (s.updates _ h i).trans s.bound
  obtain ⟨a,ha,he,hx⟩ := s.entry.execute hv Nat.zero_lt_one s.forward (by rw [one_mul];exact s.left)
  simp only [one_mul] at hx
  have h₀ : b ≤ depthFactor b :=
    (Nat.le_mul_of_pos_left _ (show 0 < 6 by decide)).trans (Nat.le_mul_of_pos_right _ hp)
  have h₁ : Line.Inside J.graph (D + K*(K+K) + K*K) a :=
    fun i hi => (hd.trans h₀).trans (hx i (of_not_not fun h => hi (s.silent i h)))
  let f := Raw.supply b 1 s.start
  have h₂ : f.length ≤ endFactor b := by simpa [f] using s.entry.length Nat.zero_lt_one
  have h₃ : (f ++ s.tour).length ≤ length K b := by
    rw [List.length_append]
    exact Nat.add_le_add h₂ s.tour_size
  have h₄ := (s.entry.walk 1).append s.tour_walk.1
  unfold price at hB
  refine ⟨f++s.tour,h₄,by omega,?_⟩
  intro N X hX hk
  have hu (i) : 8*(effect (f++s.tour) i).natAbs ≤ X := by
    apply le_trans (Nat.mul_le_mul_left _ ((effect_bound h₄.subset i K
      (fun _ h => s.updates _ h i)).trans (Nat.mul_le_mul_right _ h₃)))
    omega
  obtain ⟨z,hz,hfl,h₅,h₆,h₇⟩ := enter s.updates ha he (fun i h => (hf i h).1) s.tour_walk
    s.tour_size hw hne hl h₁ (by omega) hk hu
  refine ⟨z,hz,hfl.weaken ?_,hu,h₅,h₆,h₇⟩
  change f.length+1+(K+K+1) ≤ B
  unfold length at hB
  omega

end VASS.Ordinary.Raw.Reward.Access
