import Statements.DetectingSchedule
import Proofs.Upper.DetectingMarks.Theorem

/-! Half-open intervals keep empty strings on either side of
a cut. The positive cases fit the closed intervals of ordinary
selection. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω Ω' : Finset (Mark d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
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

def Half (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (x : Stock d) (a b : ℕ) (m : List (Stock d)) (c j : ℕ) (μ R : ℕ → ℕ) (k n : ℕ) :=
  a < b → Choice G A T x a (b-1) m c j μ R k n

theorem extend_choice (hp : Choice G A T x a b m c j μ R₀ k n)
    (hk : k ≤ k') (hn : n ≤ n') :
    Choice G A T x a b m c j μ R₀ k' n' :=
  hp.relax hk (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ hn)

theorem Half.grow (hp : Half G A T x a b m c j μ R₀ k n)
    (hk : k ≤ k') (hn : n ≤ n') :
    Half G A T x a b m c j μ R₀ k' n' :=
  fun ha => extend_choice (hp ha) hk hn

theorem Half.join (hu : Half G A T x a i (moves cs) c j μ R₀ k n)
    (hv : Half G A T (x+(moves cs).sum) i b (moves ds) c j μ R₀ k' n')
    (hu' : Visits G A a i cs) (hv' : Visits G A i b ds)
    (hm : Monotone μ) (hR : Monotone R₀) :
    Half G A T x a b (moves (cs++ds)) c j μ R₀ (k+k') (n+n') := by
  by_cases h₁ : cs = []
  · subst cs
    have he := end_eq hu' (.nil _)
    subst i
    simp only [moves_nil,List.sum_nil,add_zero,List.nil_append] at hv ⊢
    exact hv.grow (Nat.le_add_left ..) (Nat.le_add_left ..)
  by_cases h₂ : ds = []
  · subst ds
    have he := end_eq hv' (.nil _)
    subst b
    rw [List.append_nil]
    exact hu.grow (Nat.le_add_right ..) (Nat.le_add_right ..)
  intro _
  rw [moves_append]
  exact Choice.append hm hR (hu (hu'.nonnil h₁)) (hv (hv'.nonnil h₂)) (Nat.sub_le ..)

theorem bisect (hR : Monotone R₀)
    (hs : ∀ R : ℕ → ℕ, Monotone R → (∀ i, AllRaised G A (R i) l) →
      Choice G A T x a b m c j μ R k n)
    (hf : ∀ R : ℕ → ℕ, Monotone R → ¬ AllRaised G A (R 0) l →
      Choice G A T x a b m c j μ R k n) :
    Choice G A T x a b m c j μ R₀ (k+1) n := by
  intro s t z hw
  rw [show k+1+z = k+z+1 by omega] at hw
  have hh := StockPath.bisect _ _ _ _ hw
  let v := s + Scan.width d (k+z)
  by_cases h : AllRaised G A (R₀ v) l
  · obtain ⟨i,l,⟨hi,hl,hw'⟩,hp⟩ := hs (fun j => R₀ (min j v))
      (fun _ _ he => hR (min_le_min_right _ he))
      (fun _ _ hi => (h _ hi).lower (hR (min_le_right ..))) s v z le_rfl
    have h₁ : i ≤ v := ((Nat.le_add_right ..).trans hw').trans hl
    have h₂ : v ≤ t := (Nat.le_add_right ..).trans hh
    simp only [min_eq_left h₁,min_eq_left hl] at hp
    exact ⟨i,l,⟨hi,hl.trans h₂,hw'⟩,hp⟩
  obtain ⟨i,l,⟨hi,hl,hw'⟩,hp⟩ := hf (fun j => R₀ (max j v))
    (fun _ _ he => hR (max_le_max_right _ he)) (by simpa using h) v t z hh
  have h₁ : v ≤ l := hi.trans ((Nat.le_add_right ..).trans hw')
  simp only [max_eq_left hi,max_eq_left h₁] at hp
  exact ⟨i,l,⟨(Nat.le_add_right ..).trans hi,hl,hw'⟩,hp⟩

theorem Rules.test (h : Rules G A H T B U β P n W g L c r e k μ) :
    Reservation.Test d L P e μ :=
  ⟨h.increasing,h.cap,h.positive,h.stored⟩

theorem Rules.one (h : Rules G A H T B U β P n W g L c r e k μ)
    (hw : Segment G A T B U β n a b x [Y]) :
    Half G A T x a b (moves (trail [Y])) c (r-1) μ R₀ 1 1 := by
  intro _
  obtain ⟨rfl,hv,he⟩ := hw.visits.bounds
  have hb := end_eq he (.nil _)
  subst b
  have hp := hw.paid
  simp only [trail,List.map_singleton,moves_cons,moves_nil,List.append_nil,Nat.add_sub_cancel]
    at hp ⊢
  exact h.detects.single h.index h.joint h.scene h.small h.range h.test hv hp

theorem Rules.unmarked (h : Rules G A H T B U β P n W g L c r e k μ)
    (hw : Segment G A T B U β n a b x (u++[Y]))
    (ho : Only (tags (silentSpace H A.waiting) T B) ∅ (u++[Y])) (hR : Monotone R₀) :
    Half G A T x a b (moves (trail (u++[Y]))) c (r-1) μ R₀ (k+1) 2 := by
  obtain ⟨_,_,_,hb⟩ := h.data.prices
  have hf := detecting_marks _ _ B U β x u Y hb h.detects hw.recorded hw.paid hw.floor
    hw.pieces ho
  obtain ⟨i,hu,hv⟩ := hw.divide
  rw [trail,List.map_append]
  apply Half.join _ (h.one hv) hu.visits hv.visits h.increasing hR
  intro ha
  obtain ⟨cs,hcs,hn⟩ := pack_visits G A _ hu.visits hu.pools hu.blocks
  have he : i-1+1=i := by omega
  rw [←hcs.word]
  exact h.floor (by omega) (by rw [he];exact hcs.visits) hcs.pools hn
    (by rw [hcs.word];exact hu.paid) (by rw [hcs.word];exact hf)
    (by simpa using hu.roof [] List.nil_prefix) (by rw [hcs.word];exact hu.travel) hR

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
