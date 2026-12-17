import Proofs.Upper.TrackReversal.Layout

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

open Shorten

@[simp] theorem Track.reverse_reverse (X : Track d I J K O) (s : Span) :
    (X.reverse s).reverse s = X := by
  funext t
  simp [reverse,Moment.reverse]

theorem Track.reverse_start (X : Track d I J K O) (hg : s.good) (P : Finset O) :
    (X.reverse s).start s P = X.finish s P := by
  simp only [start,finish,reverse,hg.back_lo,Moment.reverse]

theorem Track.reverse_finish (X : Track d I J K O) (hg : s.good) (P : Finset O) :
    (X.reverse s).finish s P = X.start s P := by
  simp only [start,finish,reverse,hg.back_last,Moment.reverse]

theorem Follows.reverse (hx : Follows X G s U) :
    Follows (X.reverse s) (G.reverse s) s U := by
  refine ⟨hx.regular.reverse,?_,?_,fun i hi _ ht => hx.right i hi _ (Span.back_mem ht),
    fun i hi _ ht => hx.left i hi _ (Span.back_mem ht)⟩
  · intro t ht i hi
    obtain ⟨hl,hr,hm⟩ := hx.live _ (Span.back_mem ht) i hi
    exact ⟨hr,hl,fun a => by simp [Track.reverse,Moment.reverse,hm]⟩
  intro i hi t ht he
  have hj := hx.joins i hi _ (edge_mem ht) he
  constructor
  · simp only [Track.reverse,Moment.reverse,back_left ht,back_right ht,Pi.neg_apply,
      neg_le_neg_iff,hj.order]
  · simp only [Track.reverse,Moment.reverse,back_left ht,back_right ht,hj.matchStock]
  simp only [Track.reverse,Moment.reverse,back_left ht,back_right ht,Pi.neg_apply,
    neg_inj,ne_eq,← hj.matchStock]
  exact fun h => hj.jump (Ne.symm h)

theorem Division.reverse (hh : Division X G H s U δ) :
    Division (X.reverse s) (G.reverse s) (H.reverse s) s U δ :=
  ⟨⟨hh.regular.reverse,fun i hi _ ht => hh.right i hi _ (Span.back_mem ht),
    fun i hi _ ht => hh.left i hi _ (Span.back_mem ht)⟩,hh.refines.reverse,hh.calm.reverse⟩

variable [Fintype I] [Fintype O]

theorem Runs.reverse (hx : Runs X G s U A b) : Runs (X.reverse s) (G.reverse s) s U A b :=
  ⟨hx.toFollows.reverse,hx.good,hx.width,fun _ ht => (hx.valid _ (Span.back_mem ht)).reverse⟩

theorem Admissible.reverse (hz : Admissible X G s U z) :
    Admissible (X.reverse s) (G.reverse s) s U (fun t => z (s.back t)) := by
  constructor
  · intro i hi t ht he
    change z (s.back t) i = z (s.back (t+1)) i
    rw [back_left ht,back_right ht]
    exact (hz.1 i hi _ (edge_mem ht) he).symm
  intro t ht a j
  have he := hz.2 _ (Span.back_mem ht) a j
  simp only [Track.reverse,Moment.reverse,Pi.neg_apply]
  simpa [applyInt,dot,evaluate] using he

theorem Track.Rank.reverse (hk : X.Rank G s U k₀) :
    (X.reverse s).Rank (G.reverse s) s U k₀ := by
  intro t ht
  have he : X.rows G s U U (s.back t) ≤ (X.reverse s).rows (G.reverse s) s U U t := by
    intro y hy
    obtain ⟨z,hz,h⟩ := mem_rows.mp hy
    exact mem_rows.mpr ⟨_,hz.reverse,h⟩
  exact (Nat.sub_le_sub_left (Submodule.finrank_mono he) _).trans (hk _ (Span.back_mem ht))

variable [Fintype K]

omit [Fintype O] in
theorem Track.reverse_cost (X : Track d I J K O) (s : Span) :
    (X.reverse s).cost s = X.cost s := s.sum_back (fun t => (X t).cost)

theorem Track.reverse_bill (X : Track d I J K O) (hg : s.good) (hh : G.Regular s U) (E : ℕ) :
    (X.reverse s).bill (G.reverse s) s U E = X.bill G s U E := by
  rw [bill,bill,hh.reverse_sum hg]
  simp only [load,reverse,Moment.load_reverse]
  exact congrArg (· + G.sum s U) (s.sum_back (fun t => (X t).load E))

end VASS.Ordinary.Travel.Pricing
