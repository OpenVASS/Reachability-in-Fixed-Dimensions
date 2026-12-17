import Proofs.Upper.RootHeight.Peak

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

variable [DecidableEq O]

theorem Layout.Regular.reset (h : G.Regular s U) (P : Finset O) (hm : 0 ≤ M₀) :
    (G.reset P M₀).Regular s U := by
  constructor
  · intro i hi t ht he
    simp only [Layout.reset] at *
    split
    · rfl
    exact h.steady i hi t ht he
  intro i hi t ht
  simp only [Layout.reset]
  split
  · exact hm
  exact h.nonneg i hi t ht

theorem Layout.sum_reset (G : Layout O) (s : Span) (U P : Finset O) (M₀ : ℝ)
    (hs : s.good) (hp : P ⊆ G.roots s U) :
    (G.reset P M₀).sum s U = P.card*M₀ + G.sum s (U \ P) := by
  rw [← (G.reset P M₀).add_sum _ (hp.trans (G.roots_sub s U)),add_comm]
  have hr : P ⊆ (G.reset P M₀).roots s U := hp
  rw [sum_roots hs hr]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (sum_congr rfl (g:=fun _ => M₀) (fun i hi => by simp [reset,hi])).trans
      (by simp)
  exact sum_congr rfl fun i hi => by simp [reset,(mem_sdiff.mp hi).2]

variable [Fintype I] [Fintype O]

omit [DecidableEq O] in
theorem Runs.height_nonneg (hx : Runs X G s U A b) (P : Finset O) : 0 ≤ X.height s P :=
  (hx.start_nonneg P).trans (X.start_le hx.good P)

theorem Runs.reset (hx : Runs X G s U A b) (hp : P ⊆ G.roots s U) :
    Runs X (G.reset P (X.height s P)) s U A b := by
  refine ⟨⟨hx.regular.reset P (hx.height_nonneg P),hx.live,hx.joins,?_,?_⟩,
    hx.good,hx.width,hx.valid⟩
  · intro i hi t ht
    simp only [Layout.reset]
    split
    next he =>
      exact (le_stock he (hx.valid _ ht).left).trans (hx.toFollows.input_le hp ht)
    exact hx.left _ hi _ ht
  intro i hi t ht
  simp only [Layout.reset]
  split
  next he =>
    exact (le_stock he (hx.valid _ ht).right).trans (X.output_le ht P)
  exact hx.right _ hi _ ht

variable [Fintype K]

theorem Track.reset_bill (X : Track d I J K O) (hs : s.good) (hp : P ⊆ G.roots s U)
    (M₀ : ℝ) (E : ℕ) :
    X.bill (G.reset P M₀) s U E = P.card*M₀ + X.bill G s (U \ P) E := by
  rw [bill,bill,G.sum_reset _ _ _ _ hs hp]
  ring

theorem root_height : RootHeight := by
  intro d I J K O _ _ _ _ X G s U P A b hx hp
  exact ⟨X.height_taken hx.good P,hx.toFollows.height_bound hx.good hp,hx.reset hp,
    fun _ hr hg => ⟨hx.toFollows.height_sub hp hr hg,
      X.reset_bill hg (hp.trans (Layout.roots_inside hr)) _ _⟩⟩

end VASS.Ordinary.Travel.Pricing
