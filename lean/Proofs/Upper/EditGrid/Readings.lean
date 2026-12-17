import Proofs.Upper.EditGrid.Cuts
import Proofs.Upper.EditGrid.Reward

/-! The local constraint reads both ends of a position. For a shared
cut we may always use the later left reading since this only decreases
the outgoing price at the preceding position. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U : Type} {i : I} {j : J} {u : U} {h t r n l w K D a b : ℕ}
    {T : ℕ → Finset I} {x y : ℝ} {s g z : Finset ℕ} {m : U → ℝ}
    {v : U → Item I J} {e : Item I J} {p q : Rates I J}

variable {F : ℕ → Var I → Grid K D} {Z : J → Grid K D}

noncomputable def atCut (T : ℕ → Finset I) (t : ℕ) (x : Var I → Grid K D) (i : I) :=
  decode (x (slot T t i))

noncomputable def atTime (x : Var I → Grid K D) (i : I) := decode (x (.inl i))

noncomputable def recover (T : ℕ → Finset I) (Z : J → Grid K D)
    (F : ℕ → Var I → Grid K D) : Rates I J :=
  ⟨fun t => atCut T t (F (2*t)),fun t => atTime (F (2*t)),decode ∘ Z⟩

theorem recovered_box (T : ℕ → Finset I) (Z : J → Grid K D) (hd : 1 ≤ D) (h : Antitone F) :
    (recover T Z F).Box T K := by
  refine ⟨fun _ _ => decode_box hd _,fun _ _ => decode_box hd _,
    fun _ => decode_box hd _,?_,?_⟩
  · intro t i hi
    simp only [recover,atCut,slot_same hi]
    exact decode_mono (h (by omega : 2*t ≤ 2*(t+1)) _)
  · intro t r he i
    exact decode_mono (h (Nat.mul_le_mul_left 2 he) (.inl i))

variable [Fintype I] [Fintype J]

noncomputable def records (T : ℕ → Finset I) (v : U → Item I J)
    (Z : J → Grid K D) : Records (Var I) (scale K D) where
  active := active T
  interval := fun _ _ _ _ ht hu ha hb => interval ht hu ha hb
  accept t x y := ∀ u, (v u).time = t → 3*(v u).length/4 ≤
    reward (atCut T t x) (atCut T (t+1) y) (atTime x) (decode ∘ Z) (v u)
  localize := by
    intro t x y x' y' h hx hy
    have hl : atCut T t x = atCut T t x' :=
      funext fun i => congrArg decode (hx _ (left_active T t i))
    have hr : atCut T (t+1) y = atCut T (t+1) y' :=
      funext fun i => congrArg decode (hy _ (right_active T t i))
    have hb : atTime x = atTime x' :=
      funext fun i => congrArg decode (hx _ (offset_active T t i))
    simpa only [← hl,← hr,← hb] using h

theorem fit_records (hd : 1 ≤ D) (hv : ∀ u, (v u).Limited D) (hp : p.Box T K)
    (h : ∀ u, (v u).time ∈ s → (v u).length ≤ p.value (v u)) :
    (records T v (code K D ∘ p.extra)).Feasible s := by
  refine ⟨extend T p K D,extend_decreasing hp D,?_⟩
  intro t ht u hu
  subst t
  have h₁ : atCut T (v u).time (extend T p K D (2*(v u).time)) =
      (p.round K D).cut (v u).time := by
    ext i
    simp only [atCut,extend_left,Rates.round,round]
  have h₂ : atCut T ((v u).time+1) (extend T p K D (2*(v u).time+1)) =
      (p.round K D).cut ((v u).time+1) := by
    ext i
    simp only [atCut,extend_right,Rates.round,round]
  have h₃ : atTime (extend T p K D (2*(v u).time)) = (p.round K D).offset (v u).time := by
    ext i
    simp only [atTime,extend_offset,Rates.round,round]
  rw [h₁,h₂,h₃]
  exact hp.rounded hd (hv u) (h u ht)

theorem read_records (hv : ∀ u, (v u).Limited D) (h : Antitone F)
    (hf : ∀ t ∈ g, (records T v Z).accept t (F (2*t)) (F (2*t+1)))
    (hu : (v u).time ∈ g) :
    3*(v u).length/4 ≤ (recover T Z F).value (v u) := by
  refine (hf _ hu u rfl).trans ?_
  let t := (v u).time
  have hl : (atCut T (t+1) (F (2*(t+1))) - atTime (F (2*t))) ⬝ᵥ (v u).output ≤
      (atCut T (t+1) (F (2*t+1)) - atTime (F (2*t))) ⬝ᵥ (v u).output := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sub_le_sub ?_ le_rfl) ((hv u).right i)
    exact decode_mono (h (by omega : 2*t+1 ≤ 2*(t+1)) _)
  exact sub_le_sub (sub_le_sub le_rfl hl) le_rfl

end VASS.Linear.Edit
