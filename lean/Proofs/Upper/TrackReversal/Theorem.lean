import Proofs.Upper.TrackReversal.Tracks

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

variable [Fintype I] [Fintype K] [Fintype O]

theorem Control.unreverse (hx : Runs X G s U A b) (he : Control (X.reverse s) (G.reverse s) s U E C) :
    Control X G s U E C := by
  obtain ⟨H,hh,hb⟩ := he
  rw [X.reverse_bill hx.good hx.regular,X.reverse_cost] at hb
  exact ⟨H.reverse s,by simpa using hh.reverse,(hh.regular.reverse_sum hx.good).le.trans hb⟩

theorem track_reversal : TrackReversal := by
  intro d I J K O _ _ _ _ X G s U P A b k₀ hx hn hp
  exact ⟨hx.reverse,hn.reverse,Layout.reverse_roots hp,fun hk => hk.reverse,
    X.reverse_start hx.good P,X.reverse_finish hx.good P,X.reverse_cost s,
    fun _ hv => X.reverse_bill hx.good (hx.regular.sub (inside.refl s) hv) _,
    fun _ h => h.unreverse hx⟩

end VASS.Ordinary.Travel.Pricing
