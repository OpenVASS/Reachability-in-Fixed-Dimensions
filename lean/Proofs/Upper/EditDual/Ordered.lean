import Proofs.Upper.EditDual.Allowance

/-! Translation from the two maximum multipliers at each position
to one running offset. Exact idle inequalities become the cut order. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U : Type} {i : I} {j : J} {u : U} {h t r n l w K D a b : ℕ}
    {T : ℕ → Finset I} {x y : ℝ} {s g z : Finset ℕ} {m : U → ℝ}
    {v : U → Item I J} {e : Item I J} {p q : Rates I J}
    {c : ℝ} {L M : ℕ}
    {F B C : ℕ → I → ℝ} {Z : J → ℝ}
    {A : Row I J h → ℝ} {W : Peak I h → ℝ}

noncomputable def ordered (F B C : ℕ → I → ℝ) (Z : J → ℝ) : Rates I J :=
  ⟨fun t => F t - running B C t,fun t => -(running B C t + B t),Z⟩

section
variable [Fintype I] [Fintype J]

theorem ordered_value (F B C : ℕ → I → ℝ) (Z : J → ℝ) (e : Item I J) :
    (ordered F B C Z).value e = offer F B C Z e := by
  have hl : F e.time - running B C e.time - -(running B C e.time + B e.time) =
      F e.time + B e.time := by
    ext i
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply]
    ring
  have hr : F (e.time+1) - running B C (e.time+1) - -(running B C e.time + B e.time) =
      F (e.time+1) - C e.time := by
    ext i
    simp only [Pi.sub_apply,Pi.neg_apply,Pi.add_apply,running_succ]
    ring
  simp only [Rates.value,ordered,reward,hl,hr,offer]

theorem idle_value (p : Rates I J) (t : ℕ) (i : I) :
    p.value (idle J t i) = p.cut t i - p.cut (t+1) i := by
  simp only [Rates.value,idle,reward,dotProduct_single,Pi.sub_apply,mul_one,
    dotProduct_zero,sub_zero]
  ring

end

theorem Bounds.box (hb : Bounds F B C Z h K)
    (ho : ∀ t < h, ∀ i ∈ T t, (ordered F B C Z).cut (t+1) i ≤ (ordered F B C Z).cut t i) :
    (ordered F B C Z).Box T K := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t i
    obtain ⟨hl,hu⟩ := hb.cumulative t i
    change |F t i - running B C t i| ≤ _
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hb.cut _ _) ((abs_of_nonneg hl).le.trans hu))
  · intro t i
    simp only [ordered,Pi.neg_apply,Pi.add_apply,abs_neg]
    have hl := add_nonneg (hb.cumulative t i).1 (hb.left t i)
    have hu := (hb.cumulative (t+1) i).2
    rw [running_succ] at hu
    rw [abs_of_nonneg hl]
    linarith only [hu,hl,(show 0 ≤ C t i from hb.right t i)]
  · exact fun j => (hb.extra j).trans (by linarith [Nat.cast_nonneg (α := ℝ) K])
  · intro t i hi
    rcases lt_or_ge t h with ht|ht
    · exact ho t ht i hi
    obtain ⟨hf,h₁,h₂⟩ := hb.last t ht i
    simp only [ordered,Pi.sub_apply,running_succ,hf,h₁,h₂,add_zero,le_refl]
  · refine antitone_nat_of_succ_le ?_
    intro t i
    simp only [ordered,Pi.neg_apply,Pi.add_apply,running_succ]
    linarith only [show 0 ≤ C t i from hb.right t i,show 0 ≤ B (t+1) i from hb.left (t+1) i]

variable [Fintype I] [Fintype J] [Fintype U]

theorem Paid.ordered (hp : Paid h K v) (ht : ∀ u, (v u).time < h)
    (hi : Idles h T v) :
    ∃ p : Rates I J, p.Box T K ∧ ∀ u, (v u).length ≤ p.value (v u) := by
  obtain ⟨A,W,ha,hw,hk,hu⟩ := hp.extract
  let p := Edit.ordered (freePrice A) (before W) (after W) (fun j => A (.inr j))
  have hv : ∀ u, (v u).length ≤ p.value (v u) := by
    intro u
    unfold p
    rw [ordered_value,offer_eq (ht u),coord_id,allowance_id]
    exact hu u
  refine ⟨p,(bounds ha hw hk).box ?_,hv⟩
  intro t ht i hit
  obtain ⟨u,he⟩ := hi t ht i hit
  have e := hv u
  rw [he,idle_value] at e
  exact sub_nonneg.mp e

end VASS.Linear.Edit
