import Proofs.Upper.WindowRise.Growth

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}
    {φ : ℕ → ℝ} {k₀ : ℕ} {g₀ : ℕ → Prop}
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}
    {α β ω : ℝ} {u₂ n₀ j₀ j₃ : ℕ} {χ ψ : ℕ → ℝ}

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Pieces.single (h : Pieces X G s U P A m C B L₀ φ Λ n) (hp : C^20 ≤ (p:ℝ)) (hj : j = l+p+p+2) (hn : j < n)
    (ha : X.above s P (-1)) (hz : ¬ PositiveShift X G s U P) :
    ∃ u : Span, u.inside (Λ.band l (j+1)) ∧ u.good ∧
      ∃ x, L₀ ≤ x ∧ Rise X u P (C^32) x ∧
        Close X G u U P u.lo x ∧ X.finish u P = X.height (Λ.piece j) P := by
  let v := Λ.band l (j+1)
  have hv : v.inside s := h.greedy.band hn l
  have hm : (Λ.more l).inside v := Λ.more_sub le_rfl (by omega)
  obtain ⟨t,ht,he,hc,hf,_⟩ := h.gauge.min (hm.trans hv) (Λ.more_good l)
  let k := l+1+p+p
  have hk : j = k+1 := by unfold k; omega
  clear hj
  subst j
  obtain ⟨a,ha',hstock⟩ := h.attained hn
  have ht' := hm.times ht
  have ha'' : a ∈ v.times := (Λ.sub (show l ≤ k by unfold k;omega) le_rfl).times ha'
  have hl : Λ.time k ≤ a := (Cuts.mem_band.mp ha').1
  have ht₀ : t ≤ Λ.time (l+1+p) :=
    (Cuts.mem_more.mp ht).2.trans (Λ.sorted.monotone (by omega))
  have hle := ht₀.trans ((Λ.sorted.monotone (Nat.le_add_right (l+1+p) p)).trans hl)
  have hr := closed_inside ht' ha''
  refine ⟨_,hr,Nat.lt_succ_of_le hle,_,he,?_,hc.sub (hr.trans hv),hstock⟩
  intro i hi
  have hj₁ : l+1+p < n := by unfold k at hn; omega
  have hj₂ : l+1+p+p < n := Nat.lt_of_succ_lt hn
  have h₁ := h.many_after hj₂ (fun _ hu hu' => h.grow ha hz hp hj₁ he hf hu hu')
    (hv.times ha'') hl hi
  have h₂ := h.order (hv.times ht') (h.time hj₁) ht₀ hi
  exact (h.margin.finish hp he).trans (h₁.trans (sub_le_sub le_rfl h₂))

theorem window_rise : WindowRise := by
  intro d I J K O _ _ _ _ X G s U P A m C B L₀ φ Λ n l j p h hp hj hn
  exact ⟨h.either hp hj hn,h.single hp hj hn⟩

end VASS.Ordinary.Travel.Pricing
