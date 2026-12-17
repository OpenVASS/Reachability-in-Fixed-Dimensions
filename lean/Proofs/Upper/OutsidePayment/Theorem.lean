import Statements.OutsidePayment
import Proofs.Upper.DetectingWord.Theorem

/-! A return is paired with a zero draw. A free pair uses
no limited credit. Equal projected ranks let all later
exchanges keep the omitted coordinates unchanged. -/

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

theorem blank (h : I.admits p.sum) : Budget I p [0] := by
  have he : expense [(0 : Stock d)] = 0 := by ext; simp [expense,Selection.variation]
  obtain ⟨hb,hb'⟩ := unused_budget h
  constructor
  · simpa using hb
  simpa only [Preserves,expense_append,he,List.sum_singleton,List.sum_nil,expense_nil,
    List.sum_append] using hb'

theorem no_cost (hz : Z.Funded T) (hv : z ∈ V) (hc : Z.cone.admits z)
    (hf : ∀ i ∈ Z.older, z i = 0) : Z.Settles V T [z] [] := by
  refine ⟨[0],[z],[],[],⟨hz.subset,.cons ⟨V.zero_mem,hv,fun i hi => (hf i hi).symm⟩ .nil,
    .nil,?_⟩,by simpa using blank hz.funds,by simpa using hc,?_⟩
  · constructor
    · simp
    intro i
    simp [expense,Selection.variation]
  simpa using mul_nonneg hz.limit hz.credit

theorem with_cost (hz : Z.Funded T) (hv : z ∈ V) (hc : Z.cone.admits z)
    (hf : ∀ i ∈ T, z i = 0) (h : travel Finset.univ [z] ≤ Z.limit*Z.credit) :
    Z.Settles V T [z] [] := by
  refine ⟨[],[],[0],[z],⟨hz.subset,.nil,
    .cons ⟨V.zero_mem,hv,fun i hi => (hf i hi).symm⟩ .nil,?_⟩,
    by simpa using blank hz.funds,by simpa using hc,?_⟩
  · constructor
    · simp
    intro i
    simp [expense,Selection.variation]
  have he : expense [(0 : Stock d)] = 0 := by ext; simp [expense,Selection.variation]
  simpa [travel,he] using h

theorem outside_payment : OutsidePayment := by
  intro d a b c j k L h G A Z V T x p q α hz hα hα' hr hs
  have hβ := sub_nonneg.mpr hα'
  have hpay : (Z.part (1-α)).Settles V T [p.sum-q.sum] [] := by
    rcases hr.charge with hf|hf
    · exact no_cost (hz.part hβ) hr.silent hr.budget.1 hf
    exact with_cost (hz.part hβ) hr.silent hr.budget.1 hr.fixed hf
  apply NestedWindows.map hs
  rintro _ _ _ _ ⟨ws,hp,hn,he,hq⟩
  have h₁ := he.merge hα hβ hpay
  rw [add_sub_cancel,Reservation.part_one,List.append_nil] at h₁
  exact ⟨ws,hp,hn,h₁.transfer hr.budget.2,hq⟩

theorem restore (ht : T ⊆ Z.older) (hr : R ⊆ T) (he : rankOn V R = rankOn V T)
    (hs : Z.Settles V R p m) : Z.Settles V T p m := by
  obtain ⟨f,g,u,v,h,hh⟩ := hs
  exact ⟨f,g,u,v,⟨ht,h.free,h.limited.lift ((rank_iff hr).mp he),h.balance⟩,hh⟩

theorem outside_restore : OutsideRestore := by
  intro d a b c j k L h G A Z V T R x p ht hr he hf hs
  apply NestedWindows.map hs
  rintro _ _ _ _ ⟨ws,hp,hn,he',hq⟩
  have hs := restore ht hr he he'
  exact ⟨ws,hp,hn,hs,hs.account.restore hq hf⟩

theorem bounded_charge (hb : Budget I p q) :
    travel Finset.univ [p.sum-q.sum] ≤ travel Finset.univ p := by
  have ht : travel Finset.univ (q++[p.sum-q.sum]) ≤ travel Finset.univ p :=
    mass_le (fun i _ => hb.2.2 i)
  rw [travel_append] at ht
  exact (le_add_of_nonneg_left (travel_nonneg ..)).trans ht

theorem paid_revision (hz : Z.Funded T) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hr : Revision Z V T p q ((1-α)*Z.limit*Z.credit))
    (hs : (Z.part α).Choice G A V T x a b q c j μ R₀ k n) :
    Z.Choice G A V T x a b p c j μ R₀ k n := by
  intro i l z hw
  obtain ⟨i',l',hw',h⟩ := hs i l z hw
  exact ⟨i',l',hw',outside_payment G A Z V T x p q α hz hα hα' hr h⟩

theorem restore_choice (ht : T ⊆ Z.older) (hr : R ⊆ T) (he : rankOn V R = rankOn V T)
    (hf : FreeOrder (T \ R) x p)
    (hs : Z.Choice G A V R x a b p c j μ R₀ k n) :
    Z.Choice G A V T x a b p c j μ R₀ k n := by
  intro i l z hw
  obtain ⟨i',l',hw',h⟩ := hs i l z hw
  exact ⟨i',l',hw',outside_restore G A Z V T R x p ht hr he hf h⟩

theorem ordinary_choice (hz : Z.Funded T)
    (hf : FreeOrder (T \ R) x p)
    (hs : Choice G A R x a b p c j μ R₀ k n) :
    Z.Choice G A V T x a b p c j μ R₀ k n := by
  intro i l z hw
  obtain ⟨i',l',hw',h⟩ := hs i l z hw
  refine ⟨i',l',hw',?_⟩
  apply NestedWindows.map (h.restore hf)
  rintro _ _ _ _ ⟨t,ht,hn,he,hp⟩
  exact ⟨_,ht,hn,hz.settles he,hp⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
