import Proofs.Upper.AdvanceStock.Cost
import Proofs.Upper.AdvanceRays.Theorem

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {M : ℕ} {J H : Type}
variable {E : ℕ}

theorem Blend.shift (h : Blend f C T B cs x p) (he : gainBound T.card B ≤ E)
    (hu : Greedy.Uses f S cs) (hd : Greedy.Complete f S T.card ds) :
    ∃ r t, Advance f C T 0 x cs ds p r t ∧ CoversCuts T E x p r := by
  induction h with
  | small ha hp => exact hp.shift he ha hu hd
  | scale ha _ ih =>
    obtain ⟨r,t,hr,hc⟩ := ih
    have h' := hr.scale ha
    rw [smul_zero] at h'
    exact ⟨_,_,h',hc.scale ha⟩
  | add _ _ hp hc ih ig =>
    obtain ⟨r₁,t₁,h₁,hc₁⟩ := ih
    obtain ⟨r₂,t₂,h₂,hc₂⟩ := ig
    obtain ⟨r,t,ht,hr⟩ := h₁.combine h₂ hp hc
    exact ⟨_,_,ht,hc₁.combine hc₂ hp hr⟩

theorem CoversCuts.bound (h : CoversCuts T E x p r) (he : 0 < E)
    (hu : u <+: p) (hi : i ∈ T) :
    (x i + u.sum i) / E - mass T x ≤ r.sum i := by
  rw [sub_le_iff_le_add,div_le_iff₀ (by exact_mod_cast he : (0 : ℝ) < E),mul_comm]
  exact h _ hu i hi

theorem advance_stock : AdvanceStock := by
  obtain ⟨c,hc⟩ := advance_elementary
  refine ⟨c,fun d n M => ?_⟩
  intro E
  have hB : gainBound d (rayCost d n M) ≤ E := hc _ _ _
  refine ⟨(Nat.le_add_left ..).trans ((gainBound.lower ..).trans hB),?_⟩
  intro X I f S C T cs ds x p hm hn hs hd ha hp
  let y : Stock d := fun i => max (x i) 0
  have hy : Paid T y p := hp.mono (fun i _ => le_max_left ..)
  have he (i) (hi : i ∈ T) : y i = x i := max_eq_left (hp.start hi)
  have ht : T.card ≤ d := (Finset.card_le_univ T).trans (Fintype.card_fin _).le
  have hr := advance_rays _ _ _ _ _ y _ hm ha (fun _ => le_max_right ..) hy
  obtain ⟨r,t,h,hg⟩ := hr.shift ((gainBound.mono ht (rayCost.mono hn)).trans hB) hs hd
  refine ⟨r,t,{h with tail := h.tail.mono ?_},?_⟩
  · intro i hi
    simp only [Pi.add_apply,he _ hi,le_refl]
  · have hm' : mass T y = mass T x := Finset.sum_congr rfl he
    intro u hu i hi
    simpa only [hm',he _ hi] using hg _ hu i hi

end VASS.Linear.Ledger
