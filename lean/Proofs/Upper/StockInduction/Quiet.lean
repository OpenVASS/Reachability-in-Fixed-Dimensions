import Proofs.Upper.StockInduction.Uniform

/-! The optimization is used once on the earlier visits.
The remaining child calls have a common allowance, and the
induction hypothesis works for every monotone height schedule. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {D : ℕ} {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)
variable {g f s K : ℕ} {U : ℝ} {us es vs : List (View d P)}
variable {i' b' : ℕ} {us' : List (View d P)}
variable {t₀ : ℕ} {Z' : Reservation d}
variable {K₀ v₀ i₁ i₂ m₀ n₀ j₀ : ℕ} {U₁ : ℝ} {I : Letter d P}
    {Γ : Finset (Letter d P)} {m₁ m₂ u₁ v₁ : List (Stock d)}
variable {t₁ s₀ s₁ u₀ : ℕ} {G' K' : List (Arc d)} {A' : Chunk d}
variable {w₀ : ℕ} {Γ' : Finset (Letter d P)}
variable {B₀ Y₀ : ℕ}
variable {e₀ f₀ f₁ j₁ b₁ : ℕ}

theorem earlier_step (h : StockRules r c e w₀ t₀ m₀ B₀ f)
    (sc : Scene G A H J)
    (hr : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (hq : 2 ≤ rankOn (silentSpace H A.waiting) T) (ho : T.card ≤ o+1)
    (hJ : ((J+1)*2+1)*(price m₀ D+1) ≤ X) (hX : X ≤ Y₀)
    (hk : price B₀ D ≤ k)
    (ih : ∀ R, Monotone R → RenewalAt G A H P D X r c o k (capacity f Y₀ o) R) :
    EarlierAt G A H T P D J r c t₀ ((price m₀ D+1)*k) (price m₀ D+1) (capacity f Y₀ o) := by
  intro a b Z x cs hD V hab hv hpo hc hn hp hz β hβ hy ht R hR
  have hJ' : J+1 ≤ X := by
    have hh : (J+1)*2+1 ≤ X := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hJ
    omega
  have hY : 1 ≤ Y₀ := by omega
  obtain ⟨v,u,s,h₀,g,hopt,hlong,hfloor,hu,hf,hcost⟩ := h.pieces
  have hop := hopt G A H Z T x cs sc hD hq hab hv hpo hc hn hp hz hβ hy ht
  obtain ⟨hs,hg⟩ := hcost d P D Z.width hD.dim hD.visits hD.width
  exact optimized_calls G A H Z T x cs _ R sc hD ho hq hr hab ⟨cs,hv,hpo,hc,hn⟩ hz hop
    hJ (price.mono le_rfl (by omega)) hfloor hlong (ih R hR) (hg.trans hk) (hs.trans hk)
    (capacity_lower hY hX hf) (capacity_lower hY hX hu) (capacity_mono ..) hR

theorem letter_step (h : StockRules r c e w₀ t₀ m₀ B₀ f)
    (sc : Scene G A H L)
    (hr : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (hq : 2 ≤ rankOn (silentSpace H A.waiting) T) (ho : T.card ≤ o+1)
    (hJ : ((expanded L+1)*2+1)*(price m₀ D+1) ≤ X) (hX : X ≤ Y₀)
    (hk : price B₀ D ≤ k)
    (ih : ∀ R, Monotone R → RenewalAt G A H P D X r c o k (capacity f Y₀ o) R)
    (hd : P ≤ L) :
    LetterRules G A H T P D L e r c t₀ ((price m₀ D+1)*k) (price m₀ D+1)
      (capacity f Y₀ o) := by
  have hL := le_expanded L
  have hj : (expanded L+1)*2+1 ≤ X := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hJ
  have ht := h.test (o := o) sc.dim hd (by omega : L ≤ Y₀) (by omega) (capacity_mono f Y₀ o)
    (fun _ => le_rfl)
  exact ⟨sc,h.index,hr,h.inherited,ht.increasing,ht.positive,ht.cap,ht.failed,
    earlier_step h (scene_mono sc hL) hr hq ho hJ hX hk ih⟩

theorem quiet_step (h : StockRules r c e w₀ t₀ m₀ B₀ f)
    (sc : Scene G A H L)
    (hr : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (hq : 2 ≤ rankOn (silentSpace H A.waiting) T) (ho : T.card ≤ o+1)
    (hJ : ((expanded L+1)*2+1)*(price m₀ D+1) ≤ X) (hX : X ≤ Y₀)
    (hY : price m₀ D + 1 + (L+1) ≤ Y₀)
    (hk : price B₀ D ≤ k)
    (ih : ∀ R, Monotone R → RenewalAt G A H P D X r c o k (capacity f Y₀ o) R)
    (hR : Monotone R₀) :
    QuietOn G A H T P D L r c w₀ (Fintype.card (Letter d P)+(price m₀ D+1)*k)
      (fun i => Y₀ * capacity f Y₀ o i) R₀ := by
  intro a b Z x cs α hD V hab hv hp hc hn hpaid hz hα hf ht
  obtain ⟨b₁,f₁,hb,hf₁,_,hexit⟩ := h.bases
  have hpos : 1 ≤ Y₀ := by omega
  have hm (i) : capacity f Y₀ o i ≤ Y₀ * capacity f Y₀ o i := Nat.le_mul_of_pos_left _ hpos
  rcases hexit G A H Z T x cs α R₀ sc hD hr hq hab hv hp hn hpaid hz hα hf ht hR
    with hs|⟨hβ,hy,ht'⟩
  · have h₁ := (price.mono hb le_rfl).trans hk
    have h₂ := Nat.le_mul_of_pos_left k (Nat.succ_pos (price m₀ D))
    have h₃ (i) := (capacity_lower hpos (by omega : L ≤ Y₀) hf₁ i).trans (hm i)
    exact hs.relax (h₁.trans (h₂.trans (Nat.le_add_left ..))) h₃
      fun _ => Nat.mul_le_mul_left _ (h₃ _)
  have hl := letter_step h sc hr hq ho hJ hX hk ih (hD.visits.trans hD.size)
  have ha := gap_letters G A H Z T x cs _ R₀ hl hD hab hv hp hc hn hpaid hz hβ hy ht' hR
  exact ha.relax le_rfl hm fun i => by rw [one_mul];exact Nat.mul_le_mul_right _ hY

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
