import Proofs.Upper.DetectingSchedule.Base

/-! Success invokes the ordinary rule on fewer tests. Failure
keeps the original prefix through the tested position and
resumes the schedule on the untouched suffix. -/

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

theorem Rules.prefix (h : Rules G A H T B U β P n W g L c r e k μ)
    (hR : Monotone R₀) (hs : S ⊂ T) (ht : Detects (silentSpace H A.waiting) S)
    (hv : Visits G A a b cs) (hp : PoolsAt G A cs) (hn : cs.length ≤ n)
    (he : Ledger.Paid S x (moves cs)) :
    Choice G A S x a b (moves cs) c (r-1) μ R₀ k 1 := by
  intro i l z hw
  by_cases h₁ : cs = []
  · subst cs
    refine ⟨i,l,⟨le_rfl,le_rfl,(Nat.add_le_add_left (Scan.width_mono d
      (Nat.le_add_left z k)) _).trans hw⟩,?_⟩
    rw [moves_nil]
    exact Plan.fixed (Service.nil hv.le (fun _ hi => he.start hi)) (Nat.zero_le _)
  have hb := hv.nonnil h₁
  obtain ⟨i',l',hw',hc⟩ := h.smaller (a := a) (b := b-1) hs ht (by omega)
    (by rw [Nat.sub_add_cancel (by omega)];exact hv) hp hn he hR i l z hw
  exact ⟨i',l',hw',NestedWindows.map hc fun _ _ _ _ hh => hh.mono le_rfl (Nat.sub_le ..)⟩

theorem Rules.hit (h : Rules G A H T B U β P n W g L c r e k μ)
    (hR : Monotone R₀) (hs : S ⊂ T) (ht : Detects (silentSpace H A.waiting) S)
    (hr : Replacement G A T S x a b m F fs ds p)
    (hn : fs.length ≤ n) (hd : (F::ds).length ≤ supportSize d n)
    (ha : ∀ j, AllRaised G A (R₀ j) F.last) :
    Half G A T x a b m c (r-1) μ R₀ k (supportSize d n+2) := by
  intro hab i l z hw
  obtain ⟨i',l',hw',hc⟩ :=
    h.prefix hR hs ht hr.before hr.pools hn hr.paid i l z hw
  have hh : b-1+1=b := by omega
  have hp := detecting_payment (b := b-1) G A T S x m p F fs ds
    (by rw [hh];exact hr) (ha l') (h.positive _) (h.cap _) hc
  refine ⟨i',l',hw',hp.relax le_rfl ?_ le_rfl le_rfl⟩
  have hi := hd.trans (Nat.le_mul_of_pos_right _ (h.positive (R₀ i')))
  rw [Nat.add_mul]
  omega

theorem Rules.failed (h : Rules G A H T B U β P n W g L c r e k μ)
    (hR : Monotone R₀) (hmiss : ¬AllRaised G A (R₀ 0) Y.item.last)
    (hw : Segment G A T B U β n a b x (u++[Y])) :
    Half G A T x a b (moves (trail (u++[Y]))) c (r-1) μ R₀ 0 1 := by
  intro ha i l z hz
  have hv := hw.visits
  rw [trail,List.map_append,List.map_singleton] at hv
  obtain ⟨j,hj,hl⟩ := hv.divide
  obtain ⟨_,hvalid,he⟩ := hl.bounds
  have he' := end_eq he (.nil _)
  subst b
  have ho := hw.visits.source ha
  rw [Nat.add_sub_cancel] at ho ⊢
  rw [Nat.zero_add] at hz
  refine ⟨i,l,⟨le_rfl,le_rfl,hz⟩,?_⟩
  rw [one_mul]
  have hx := Reservation.square_le L
  exact h.detects.failure h.index h.joint (scene_mono h.scene hx) (h.small.mono hx)
    h.range hvalid.end_le hmiss ho hw.paid ((h.stored _).trans (h.increasing (hR (Nat.zero_le _))))

def Reply (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (B : Thresholds)
    (U β : ℝ) (n c r k : ℕ) (μ : ℕ → ℕ) (w : List (View d P)) (i : ℕ) :=
  ∀ {a b : ℕ} {x : Stock d} {R : ℕ → ℕ}, Segment G A T B U β n a b x w → Monotone R →
    Half G A T x a b (moves (trail w)) c (r-1) μ R (i*(k+1)) (i*(supportSize d n+2))

theorem Rules.miss (h : Rules G A H T B U β P n W g L c r e k μ)
    (hw : Segment G A T B U β n a b x (u++Y::v))
    (ht : Reply G A T B U β n c r k μ v i)
    (hR : Monotone R₀) (hmiss : ¬AllRaised G A (R₀ 0) Y.item.last) :
    Half G A T x a b (moves (trail (u++Y::v))) c (r-1) μ R₀
      (i*(k+1)+k) ((i+1)*(supportSize d n+2)) := by
  have he : u++Y::v = (u++[Y])++v := by simp
  rw [he] at hw ⊢
  obtain ⟨l,hpre,hpost⟩ := hw.divide
  rw [trail,List.map_append]
  apply ((h.failed hR hmiss hpre).join (ht hpost hR) hpre.visits hpost.visits
    h.increasing hR).grow
  · omega
  rw [Nat.succ_mul]
  omega

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
