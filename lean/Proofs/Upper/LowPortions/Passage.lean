import Proofs.Upper.LowPortions.Stop

/-! Between two low cuts, stop once the variation budget is
exhausted, then go to the next low cut. A completed passage
contributes exactly β of weighted variation. -/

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
open Linear.Selection
variable {J₀ : Letter d B₀} {O : Finset (Fin d)}
    {Λ₀ : Finset (Fee d B₀)} {ls : List Unit}
variable {r₀ r₁ r₂ τ₀ θ κ : ℝ} {p₀ p₁ q₀ q₁ : List (Stock d)}
    {w' w'' : ℕ → ℝ} {v₁' v₂' : Stock d}
variable {h₀ h₁ : ℕ} {s₂ s₃ s₄ s₅ : List (Stock d)}

def Passage (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (β : ℝ) (K : ℕ) :=
  ∃ q F, Intervals T (2*β) x p q F ∧ travel T q = β ∧ 2*K*F ≤ β

theorem passage (hβ : 0 < β)
    (hx : mass T x ≤ h₀*β) (hy : mass T (x+p.sum) ≤ h₀*β)
    (ht : lengthCap h₀ K * β < travel T p) :
    Passage T x p β K := by
  have h : 4*((K:ℝ)+1)*h₀*β + β < travel T p := by
    unfold lengthCap at ht
    push_cast at ht
    linarith only [ht]
  have hh : 0 ≤ (K:ℝ)*h₀*β := by positivity
  have h₁ : 0 ≤ (h₀:ℝ)*β := by positivity
  have h₂ : β < travel T p := by linarith only [h,h₁,hh]
  have h₃ : h₀ * β ≤ travel T p := by linarith only [h,h₁,hh,hβ]
  have h₄ : 4*(K:ℝ)*h₀*β ≤ travel T p := by linarith only [h,h₁,hβ]
  have hv := hβ.trans h₂
  let α := β / travel T p
  have ha : 0 < α := div_pos hβ hv
  have ha' : α ≤ 1 := (div_le_one hv).mpr h₂.le
  have he : α * travel T p = β := div_mul_cancel₀ _ hv.ne'
  have hcap (u) (hu : u <+: p) : α * mass T (x+u.sum) ≤ 2*β := by
    have hj : mass T (x+u.sum) ≤ travel T p + travel T p := by
      linarith only [(abs_le.mp (prefix_mass hu T x)).2,hx,h₃]
    exact (mul_le_mul_of_nonneg_left hj ha.le).trans_eq (by rw [mul_add,he,two_mul])
  refine ⟨_,_,.block ha.le ha' hcap,(weighted_travel ha.le ..).trans he,?_⟩
  calc
    _ = α * (2*K*(mass T x + mass T (x+p.sum))) := by ring
    _ ≤ α * travel T p := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      have hh := mul_le_mul_of_nonneg_left (add_le_add hx hy) (Nat.cast_nonneg (α := ℝ) K)
      linarith only [hh,h₄]
    _ = β := he

theorem Passage.prefix (hp : Passage T (x+p.sum) q β K) (hβ : 0 ≤ β) :
    Passage T x (p++q) β K := by
  obtain ⟨u,F,hu,he,hf⟩ := hp
  have hi := (Intervals.ignore T p x (show (0:ℝ) ≤ 2*β by positivity)).append hu
  exact ⟨_,_,hi,by rw [travel_append,weighted_travel le_rfl,zero_mul,zero_add,he],
    by rwa [zero_add]⟩

theorem low_pass (ht : T.Nonempty) (hβ : 0 < β) (hp : Ledger.Paid T x p)
    (hf : Ledger.Floor T x p β) (ha : Away V T x p β h₀)
    (hx : mass T x ≤ h₀*β) (K : ℕ) :
    let C := 2*T.card*lengthCap h₀ K+4
    Counted V T x p β C ∨
      ∃ u v, p = u++v ∧ Counted V T x u β C ∧ Passage T x u β K := by
  intro C
  let D := lengthCap h₀ K
  by_cases hb : travel T p ≤ D*β
  · exact .inl (Counted.relax (low_pieces V T x p β β ht hβ.le hp hf hb) (by unfold D C;omega))
  obtain ⟨u,z,q,rfl,hu,hz⟩ := Ledger.pivot (K := 1) (by positivity : (0:ℝ) ≤ D*β)
    (p := p) (T := T) (by rwa [one_mul,lt_iff_not_ge])
  rw [one_mul] at hu hz
  rw [show u++z::q = (u++[z])++q by simp] at hp ha hf ⊢
  have h₁ : Counted V T x u β (2*T.card*D+1) :=
    low_pieces V T x u β β ht hβ.le hp.first.first (first_floor (first_floor hf)) hu
  have h₂ := h₁.append (Counted.isolated ht hp.first.last)
  obtain ⟨v,t,rfl,hv,he⟩ := high_prefix ht hp.last ha.last
  have h₃ : Counted V T x ((u++[z])++v) β C := h₂.append hv
  rcases he with rfl|hh
  · exact .inl (by simpa using h₃)
  have h₄ : mass T (x + ((u++[z])++v).sum) ≤ h₀*β := by
    rwa [List.sum_append,←add_assoc]
  have h₅ := hz.trans_le (le_add_of_nonneg_right (travel_nonneg T v))
  exact .inr ⟨_,t,(List.append_assoc ..).symm,h₃,passage hβ hx h₄ (by rwa [travel_append])⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
