import Proofs.Upper.LowWindows.Count

/-! Group exceptions by their tested subset, retaining the
intervals even when windows for different subsets overlap. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {D U K B : ℕ} {I : Letter d P} {J : Letter d B}
    {O : Finset (Fin d)} {p₀ p₁ q₀ q₁ : List (Stock d)}
variable {u v : ℕ → ℝ} {E₀ : Finset ℕ} {s : ℝ} {f : ℕ → ℕ}
    {good bad : Finset (Window d)} {w : Window d}

theorem windows_one (hc : LiftAt c) (hm : Market G A V I D a b)
    (hp : AtCuts G A a b p) (hpay : Ledger.Paid T x p)
    (hs : 0 < s) (ht : travel Finset.univ p ≤ M*s)
    (hr : R ⊆ T) (he : rankOn V R = rankOn V T) :
    let K := price c (D+1)
    ∃ good bad : Finset (Window d),
      (∀ i ≤ p.length, levelAt R x p i < s →
        ∃ w, (w ∈ good ∨ w ∈ bad) ∧ w.tests = R ∧ w.contains i) ∧
      good.card ≤ M+1 ∧ bad.card ≤ K ∧
      (∀ w ∈ good, w.tests ⊆ T ∧ CanRaise G A I T w.tests x a b p s K w.first w.last) ∧
      ∀ w ∈ bad, w.low V T x p s := by
  classical
  intro K
  obtain ⟨r,f,hh,hcov⟩ := windows_for hs (levelAt R x p) p.length
  let ok (i) := CanRaise G A I T R x a b p s K i (f i)
  let W (i) : Window d := ⟨R,i,f i⟩
  refine ⟨(r.filter ok).image W,(r.filter fun i => ¬ok i).image W,?_,?_,?_,?_,?_⟩
  · intro i hi hl
    obtain ⟨j,hj,hij⟩ := hcov i hi hl
    refine ⟨W j,?_,rfl,hij⟩
    by_cases h : ok j
    · exact .inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj,h⟩))
    exact .inr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj,h⟩))
  · exact Finset.card_image_le.trans ((Finset.card_filter_le ..).trans
      (low_count hs ht (fun i hi => (hh i hi).1)))
  · exact Finset.card_image_le.trans (failure_count hc hm hp hpay hr he hs
      (f := f) (fun i hi => hh i (Finset.mem_filter.mp hi).1)
      (fun _ hi => (Finset.mem_filter.mp hi).2))
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨hr,(Finset.mem_filter.mp hi).2⟩
  intro w hw
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨_,hl,hl',hcut,_⟩ := hh i (Finset.mem_filter.mp hi).1
  exact ⟨hr,he,hl,hl',fun _ ht => (hcut _ ht.1 ht.2).le⟩

theorem windows_count {S : Finset (Finset (Fin d))} {g : Finset (Fin d) → Finset (Window d)}
    [DecidableEq (Window d)] (h : ∀ i ∈ S, (g i).card ≤ K) :
    (S.biUnion g).card ≤ 2^d*K := by
  have hs : S.card ≤ 2^d := by
    simpa using Finset.card_le_univ S
  exact Finset.card_biUnion_le.trans ((S.sum_le_card_nsmul _ K h).trans
    (by simpa only [smul_eq_mul] using Nat.mul_le_mul_right K hs))

theorem windows_at (hc : LiftAt c) : WindowsAt c := by
  classical
  intro d P D a b M G A V I T x p s hm hp hpay hs ht K
  let S := T.powerset.filter (fun R => rankOn V R = rankOn V T)
  choose! g f hcov hg hf hgood hbad using fun R (hR : R ∈ S) =>
    windows_one hc hm hp hpay hs ht (Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1)
      (Finset.mem_filter.mp hR).2
  refine ⟨S.biUnion g,S.biUnion f,?_,windows_count hg,windows_count hf,?_,?_⟩
  · intro R hr he i hi hl
    have hR : R ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hr,he⟩
    obtain ⟨w,hw,hwr,hwi⟩ := hcov R hR i hi hl
    exact ⟨w,hw.imp (fun h => Finset.mem_biUnion.mpr ⟨R,hR,h⟩)
      (fun h => Finset.mem_biUnion.mpr ⟨R,hR,h⟩),hwr,hwi⟩
  · intro w hw
    obtain ⟨R,hR,h⟩ := Finset.mem_biUnion.mp hw
    exact hgood R hR w h
  intro w hw
  obtain ⟨R,hR,h⟩ := Finset.mem_biUnion.mp hw
  exact hbad R hR w h

theorem low_windows : LowWindows := by
  intro h
  obtain ⟨c,hc,h⟩ := cut_lifts h
  exact ⟨c,hc,windows_at h⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
