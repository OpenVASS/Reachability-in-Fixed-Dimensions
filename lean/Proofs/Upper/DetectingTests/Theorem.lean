import Statements.DetectingTests
import Proofs.Upper.FloorRenewal.Theorem

/-! Lift the pairwise equations from the tested projection to
all physical coordinates. The same argument works on an equal
rank subset and after restricting the ambient space. -/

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

theorem all_supported (V : Space d) : Supported Finset.univ V :=
  fun _ _ i hi => (hi (Finset.mem_univ i)).elim

theorem detects_of_supported (ht : Supported T V) : Detects V T :=
  fun _ hx _ hy h i _ => congrFun (supported_inj ht hx hy h) i

namespace Detects

theorem subset (ht : Detects V T) (hr : R ⊆ T) (he : rankOn V R = rankOn V T) :
    Detects V R :=
  ((rank_iff hr).mp he).trans ht

theorem restrict (ht : Detects V T) (hs : H ≤ V) : Detects H T :=
  Determines.lower ht H hs

theorem zero (ht : Detects V T) (hx : x ∈ V) (he : ∀ i ∈ T, x i = 0) : x = 0 :=
  Determines.unique ht (all_supported V) hx V.zero_mem he

theorem cancel (ht : Detects V T) (hp : Z.Plan G A V T x a b m c j k L h) :
    Plan G A T x a b m c j k L h := by
  apply NestedWindows.map hp
  rintro _ _ _ _ ⟨ts,hp,hn,hacc,hq⟩
  exact ⟨ts,hp,hn,(hacc.account.lift ht).cancel (all_supported V),hq⟩

theorem choice (ht : Detects V T) (hp : Z.Choice G A V T x a b m c j μ R₀ k n) :
    Choice G A T x a b m c j μ R₀ k n := by
  intro s t z hw
  obtain ⟨i,l,h₁,h₂⟩ := hp s t z hw
  exact ⟨i,l,h₁,ht.cancel h₂⟩

theorem failure (ht : Detects (silentSpace H A.waiting) T) (hr : 3 ≤ r)
    (ih : Joint e c (r-1)) (sc : Scene G A H L) (hs : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (hb : b ≤ A.word.length) (hf : ¬AllRaised G A i b)
    (ho : OfferedList G A a b m) (hp : Ledger.Paid T x m)
    (hm : price e (L+L*Store.width i) ≤ M) :
    Plan G A T x a b m c (r-1) M M h :=
  ht.cancel (Reservation.failed_plan hr ih.2 sc hs hd hb hf ho hp
    (Reservation.start ..) hm)

theorem single (ht : Detects (silentSpace H A.waiting) T) (hr : 3 ≤ r)
    (ih : Joint e c (r-1)) (sc : Scene G A H L) (hs : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (hμ : Reservation.Test d L P e μ) (hv : F.Valid G A) (hp : Ledger.Paid T x F.moves) :
    Choice G A T x F.first F.last F.moves c (r-1) μ R₀ 1 1 :=
  ht.choice (Reservation.one_visit hr ih.2 sc hs hd hμ hv hp (Reservation.start ..))

end Detects

theorem detecting_tests : DetectingTests := by
  intro d c j k L a b h G A Z V T R x m ht hr he
  have hw := ht.subset hr he
  exact ⟨hw,hw.cancel,fun _ h => hw.zero h⟩

theorem detecting_floor : DetectingFloor := by
  intro s
  obtain ⟨g,hg⟩ := floor_renewal s
  obtain ⟨_,g',_,hg'⟩ := first_size 0 g
  refine ⟨g',?_⟩
  intro e w u
  obtain ⟨f,hf⟩ := hg e w u
  refine ⟨f,?_⟩
  intro r c hr ih hw d L a b P G A H T x cs β R sc V hs ht hT hk hP hab hv hp hn hpaid
    hβ hfl hx hm hR p q z hlen
  have h := ht.choice (hf r c hr ih hw G A H (Reservation.openPool T (moves cs)) T x
    cs β R sc hs hT hk hP hab hv hp hn hpaid (Reservation.start ..) hβ hfl hx hm hR)
  obtain ⟨i,l,h₁,h₂⟩ := h p q z ((Nat.add_le_add_left (Scan.width_mono _
    (Nat.add_le_add_right (hg' (d+P)) _)) p).trans hlen)
  rw [one_mul] at h₂
  exact ⟨i,l,h₁,h₂⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
