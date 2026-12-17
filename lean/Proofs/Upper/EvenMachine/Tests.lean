import Statements.EvenTests
import Proofs.Complexity.Numerical

/-! Boolean tests as positivity of arithmetic expressions. A
bounded existential test sums indicators and checks positivity.
All the bounds are evaluated outside their summation indices. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

variable {X Y : Type} {V : (X → ℕ) → Prop} {U : (Y → ℕ) → Prop}
    {f g n b : X → ℕ} {P Q : X → Prop} {R : X × ℕ → Prop}
    {w : X → Word}

theorem sum_pos {n : ℕ} {f : ℕ → ℕ} :
    0 < sum f n ↔ ∃ i < n, 0 < f i := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,Nat.add_pos_iff_pos_or_pos,ih]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|hlt
      · exact .inr h
      · exact .inl ⟨i,hlt,h⟩

namespace Test

theorem of_fn (h : Computes 3 V f) (he : ∀ x, P x ↔ 0 < f x) : Test V P :=
  let ⟨t,ht⟩ := h
  ⟨f,t,ht,he⟩

theorem iff (h : Test V P) (he : ∀ x, P x ↔ Q x) : Test V Q := by
  obtain ⟨f,t,hf,hp⟩ := h
  exact ⟨f,t,hf,fun x => (he x).symm.trans (hp x)⟩

theorem true_ : Test V (fun _ => True) := of_fn (.const 1) fun _ => by simp

theorem not (h : Test V P) : Test V (fun x => ¬ P x) := by
  obtain ⟨f,t,hf,hp⟩ := h
  exact of_fn ((Computes.const 1).sub (show Computes 3 V f from ⟨t,hf⟩))
    (fun x => by rw [hp]; omega)

theorem and (h : Test V P) (g : Test V Q) : Test V (fun x => P x ∧ Q x) := by
  obtain ⟨f,t,hf,hp⟩ := h
  obtain ⟨g,u,hg,hq⟩ := g
  exact of_fn ((show Computes 3 V f from ⟨t,hf⟩).mul (show Computes 3 V g from ⟨u,hg⟩))
    (fun x => by simp [hp,hq,Nat.pos_iff_ne_zero])

theorem or (h : Test V P) (g : Test V Q) : Test V (fun x => P x ∨ Q x) := by
  obtain ⟨f,t,hf,hp⟩ := h
  obtain ⟨g,u,hg,hq⟩ := g
  exact of_fn ((show Computes 3 V f from ⟨t,hf⟩).add (show Computes 3 V g from ⟨u,hg⟩))
    (fun x => by rw [hp,hq,Nat.add_pos_iff_pos_or_pos])

theorem lt (hf : Computes 3 V f) (hg : Computes 3 V g) :
    Test V (fun x => f x < g x) :=
  of_fn (hg.sub hf) fun _ => by omega

theorem le (hf : Computes 3 V f) (hg : Computes 3 V g) :
    Test V (fun x => f x ≤ g x) :=
  (lt hg hf).not.iff fun _ => not_lt

theorem eq (hf : Computes 3 V f) (hg : Computes 3 V g) :
    Test V (fun x => f x = g x) :=
  ((le hf hg).and (le hg hf)).iff fun _ => le_antisymm_iff.symm

theorem some_lt (hn : Computes 3 V n) (hr : Test (index V) R) :
    Test V (fun x => ∃ i < n x, R (x,i)) := by
  obtain ⟨f,t,hf,hp⟩ := hr
  exact of_fn (hn.total (show Computes 3 (index V) f from ⟨t,hf⟩))
    (fun x => by simp only [sum_pos, hp])

theorem all_lt (hn : Computes 3 V n) (hr : Test (index V) R) :
    Test V (fun x => ∀ i < n x, R (x,i)) :=
  (some_lt hn hr.not).not.iff fun _ => by simp

theorem indicator (h : Test V P) [DecidablePred P] :
    Computes 3 V (fun x => if P x then 1 else 0) := by
  obtain ⟨f,t,hf,hp⟩ := h.not
  have e : (fun x => if P x then 1 else 0) = (fun x => 1 - f x) := by
    funext x
    by_cases hx : P x
    · have hn := not_lt.mp (mt (hp x).mpr (not_not.mpr hx))
      rw [if_pos hx]
      omega
    · have hn := (hp x).mp hx
      rw [if_neg hx]
      omega
  rw [e]
  exact (Computes.const 1).sub (show Computes 3 V f from ⟨t,hf⟩)

theorem ite (h : Test V P) [DecidablePred P] (hf : Computes 3 V f) (hg : Computes 3 V g) :
    Computes 3 V (fun x => if P x then f x else g x) := by
  have he : (fun x => if P x then f x else g x) =
      fun x => (if P x then 1 else 0)*f x + (if ¬P x then 1 else 0)*g x := by
    funext x
    by_cases hx : P x <;> simp [hx]
  rw [he]
  exact (h.indicator.mul hf).add (h.not.indicator.mul hg)

end Test

end VASS.Ordinary.EvenMachine
