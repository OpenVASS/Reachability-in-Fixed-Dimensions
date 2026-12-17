import Statements.SublinearLoss
import Proofs.Upper.PriceRounds.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

namespace Loss

theorem four (n : ℕ) : 4 ≤ exponent n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [exponent]
    exact le_trans (by norm_num : 4 ≤ 32*4^2) (by gcongr)

theorem next (R : ℝ) (n : ℕ) :
    R^(exponent (n+1)) = (((R^2)^(exponent n))^16)^(exponent n) := by
  simp only [exponent,← pow_mul]
  congr 1
  ring

theorem lex (ha : a < j) (ht : t ≤ p) : a*(p+1)+t < j*(p+1) := by
  calc
    _ < (a+1)*(p+1) := by rw [Nat.add_mul,one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ ha

variable [Fintype I] [Fintype O] [DecidableEq O]

noncomputable def index (X : Track d I J K O) (G : Layout O) (s : Span)
    (U P : Finset O) (p : ℕ) :=
  (U.card*(p+1)+(U \ P).card)*(p+1) + X.rank G s U P s.lo

omit [DecidableEq O] in
theorem rank_bound (hx : Runs X G s U A m) (P : Finset O) : X.rank G s U P s.lo ≤ A.width :=
  (Nat.sub_le _ _).trans hx.width.le

theorem index_le (hx : Runs X G s U A m) (P : Finset O) : index X G s U P A.width < steps A.width := by
  have he := lex (Nat.lt_succ_of_le hx.card.le)
    ((card_le_card (sdiff_subset (s:=U) (t:=P))).trans hx.card.le)
  rw [steps,pow_succ,pow_two]
  exact lex he (rank_bound hx P)

theorem smaller (hx : Runs X G s U A m) (hu : U.card < V.card) :
    index X G s U P A.width < index Y H r V W A.width := by
  have he := lex hu ((card_le_card (sdiff_subset (s:=U) (t:=P))).trans hx.card.le)
  exact lt_of_lt_of_le (lex he (rank_bound hx P))
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans (Nat.le_add_right ..))

theorem promote (hx : Runs X G s U A m) (h : (U \ P).card < (U \ W).card) :
    index X G s U P A.width < index Y H r U W A.width :=
  lt_of_lt_of_le (lex (Nat.add_lt_add_left h _) (rank_bound hx P)) (Nat.le_add_right ..)

omit [DecidableEq O] in
theorem same_root (hp : P ⊆ G.roots s U) (ht : t ∈ s.times) (ha : a ∈ s.times) :
    X.rank G s U P t = X.rank G s U P a := by
  have he : X.rows G s U P t = X.rows G s U P a := by
    ext y
    rw [mem_rows,mem_rows]
    exact ⟨fun ⟨z,hz,h⟩ => ⟨z,hz,fun i hi =>
      (hz.1.root (hp hi) ha ht).trans (h i hi)⟩,fun ⟨z,hz,h⟩ => ⟨z,hz,fun i hi =>
      (hz.1.root (hp hi) ht ha).trans (h i hi)⟩⟩
  rw [Track.rank,Track.rank,he]

theorem lower (hp : P ⊆ G.roots s U) (ht : r.lo ∈ s.times)
    (he : Y.rank H r U P r.lo < X.rank G s U P r.lo) :
    index Y H r U P p < index X G s U P p := by
  rw [same_root hp ht (mem_good ht).lo_mem] at he
  exact Nat.add_lt_add_left he _

end Loss

end VASS.Ordinary.Travel.Pricing
