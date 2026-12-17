import Statements.SiteDivision
import Proofs.Upper.InteriorBudget.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}
    {l u' : O → ℝ} {c : ℝ}
    {R₀ : ℕ → Finset O} {T : ℝ}
    {g : ℕ → Prop} {f : ℕ → ℝ} {Q : Finset Span}
    {G₀ : Layout O}

theorem Follows.backs (h : Follows X G s U) : Backs X G s U :=
  ⟨h.regular,h.left,h.right⟩

theorem Backs.sub (h : Backs X G s U) (hr : r.inside s) (hv : V ⊆ U) :
    Backs X G r V := ⟨h.regular.sub hr hv,
  fun _ hi _ ht => h.left _ (hv hi) _ (hr.times ht),
  fun _ hi _ ht => h.right _ (hv hi) _ (hr.times ht)⟩

theorem Backs.refines (h : Backs X G s U) (hh : H.Regular s U) (he : H.peak = G.peak) :
    Backs X H s U :=
  ⟨hh,by rw [he]; exact h.left,by rw [he]; exact h.right⟩

theorem Backs.division (h : Backs X G s U) (hc : G.calm s U X.rate δ) :
    Division X G G s U δ := ⟨h,Layout.Refines.refl G s U,hc⟩

theorem Division.sub (h : Division X G H s U δ) (hr : r.inside s) (hv : V ⊆ U) :
    Division X G H r V δ :=
  ⟨h.toBacks.sub hr hv,h.refines.sub hr hv,h.calm.sub hr hv⟩

theorem Division.follows (h : Division X G H s U δ) (hx : Follows X G s U) :
    Follows X H s U :=
  ⟨h.regular,hx.live,fun i hi t ht he =>
    hx.joins i hi t ht (fun hc => he (h.refines i hi t ht hc)),h.left,h.right⟩

theorem Division.runs [Fintype I] [Fintype O] (h : Division X G H s U δ) (hx : Runs X G s U A b) :
    Runs X H s U A b :=
  ⟨h.follows hx.toFollows,hx.good,hx.width,hx.valid⟩

theorem Division.rising (h : Division X G H s V T) (hx : Follows X G s U)
    (hv : V ⊆ U) (i) (hi : i ∈ V) : s.rising (H.cut i) (X.rate i) :=
  fun t ht he => hx.rising i (hv hi) t ht (fun hc => he (h.refines i hi t ht hc))

theorem Division.tighten (h : Division X G H s V T) (hx : Follows X G s U)
    (hv : V ⊆ U) (hd : 0 < δ) :
    ∃ H', Division X G H' s V δ ∧ H'.sum s V ≤ (2+T/δ)*H.sum s V := by
  obtain ⟨H',hh,he,hr,hc,hs⟩ := site_variation s V H X.rate δ T h.regular
    (h.rising hx hv) h.calm hd
  exact ⟨H',⟨h.toBacks.refines hr he,hh.trans h.refines,hc⟩,hs⟩

theorem Division.nest (h : Division X G H s V T) : Division X G (H.nest V) s V T :=
  ⟨h.toBacks.refines h.regular.nest_regular rfl,(H.nest_refines s V).trans h.refines,
    h.calm.refines (H.nest_refines s V)⟩

end VASS.Ordinary.Travel.Pricing
