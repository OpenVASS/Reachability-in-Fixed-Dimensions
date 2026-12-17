import Statements.ExceptionalRepair
import Proofs.Upper.CommonMixture.Theorem

/-! Cut indices in the original plan give the stock at the
entrance of each segment. All index intervals here are closed
for stock and half-open for movements. -/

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

theorem take_segment (p : List (Stock d)) (h : i ≤ j) :
    p.take i ++ segment p i j = p.take j := by
  rw [segment,← List.take_add,Nat.add_sub_of_le h]

theorem join_segment (p : List (Stock d)) (h : i ≤ j) (h' : j ≤ k) :
    segment p i j ++ segment p j k = segment p i k := by
  apply List.append_cancel_left (as := p.take i)
  rw [← List.append_assoc,take_segment p h,take_segment p h',take_segment p (h.trans h')]

theorem segment_length (p : List (Stock d)) (hj : j ≤ p.length) :
    (segment p i j).length = j-i := by
  rw [segment,List.length_take,List.length_drop,min_eq_left (Nat.sub_le_sub_right hj i)]

theorem segment_full (p : List (Stock d)) : segment p 0 p.length = p := by
  simp [segment]

theorem segment_split (p : List (Stock d)) (h : i ≤ j) :
    p.take i ++ segment p i j ++ p.drop j = p := by
  rw [take_segment p h,List.take_append_drop]

theorem segment_sub (p : List (Stock d)) (hi : i ≤ j) (hj : j ≤ k) (T : Finset (Fin d)) :
    travel T (segment p j k) ≤ travel T (segment p i k) := by
  rw [← join_segment p hi hj,travel_append]
  exact le_add_of_nonneg_left (travel_nonneg ..)

theorem segment_cuts (hp : AtCuts G A a b p) (hij : i ≤ j) (hj : j ≤ p.length) :
    AtCuts G A (a+i) (a+j) (segment p i j) := by
  have h := hp
  rw [← segment_split p hij] at h
  obtain ⟨k,hk,_⟩ := h.divide
  obtain ⟨l,hl,hu⟩ := hk.divide
  have hl' := hl.length
  rw [List.length_take,min_eq_left (hij.trans hj)] at hl'
  have ht := hu.length
  rw [segment_length p hj] at ht
  rwa [show a+i = l by omega, show a+j = k by omega]

theorem segment_paid (h : Ledger.Paid T x p) (hij : i ≤ j) :
    Ledger.Paid T (x+(p.take i).sum) (segment p i j) := by
  have hp := h
  rw [← segment_split p hij] at hp
  exact hp.first.last

theorem segment_gap (hm : Market G A V I D a b) (hp : AtCuts G A a b p)
    (x : Stock d) (T : Finset (Fin d)) (i : ℕ) :
    gap V T (x+(p.take i).sum) = gap V T x := by
  apply gap_shift
  rw [add_sub_cancel_left]
  exact RankEases.sum_mem fun _ hz =>
    (hm.movements hp _ ((List.take_prefix i p).subset hz)).1

theorem segment_level (hu : u₀ <+: segment p i j) (T : Finset (Fin d)) (x : Stock d) :
    mass T (x+(p.take i).sum+u₀.sum) = levelAt T x p (i+u₀.length) := by
  have hp : u₀ <+: p.drop i := hu.trans (List.take_prefix ..)
  have he : (p.drop i).take u₀.length = u₀ := by
    obtain ⟨v,hv⟩ := hp
    rw [← hv,List.take_append_of_le_length le_rfl,List.take_length]
  rw [levelAt,List.take_add,he,List.sum_append,add_assoc]

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
