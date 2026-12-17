import Statements.DetectingStep
import Proofs.Upper.DetectingDivision.Theorem

/-! Reuse the ordinary selection policy with an explicit guard
accepting all movements. Thus every quiet subcall retains its
pools at every cut. -/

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

def keepPools (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (c j : ℕ) : SelectionRule G A T :=
  { held G A T c j with
    allowed := some (fun _ => True)
    transfer := fun he _ h => (held G A T c j).transfer he (fun _ _ => trivial) h }

theorem pool_test (ht : Detects (silentSpace H A.waiting) T) (hr : 3 ≤ r)
    (ih : Joint e c (r-1)) (sc : Scene G A H L) (hs : SmallKernel (silentSpace H A.waiting) L)
    (hd : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r)
    (hm : Reservation.Test d L P e μ) :
    SelectionTest (keepPools G A T c (r-1)) (unrestricted G A P) μ := by
  refine ⟨hm.increasing,hm.cap,hm.positive,?_⟩
  intro t h a l x cs hv hl hn hf _ hp
  have hx := Reservation.square_le L
  exact hold (ht.failure hr ih (scene_mono sc hx) (hs.mono hx) hd hl hf
    (hv.source (hv.nonnil hn)) hp (hm.failed t)) (List.length_pos_of_ne_nil hn)

theorem accept_pools (hp : PoolsAt G A cs) : (keepPools G A T c j).Accepts cs :=
  ⟨fun _ => hp,fun _ _ _ _ => trivial⟩

theorem rounds (T : Finset (Fin d)) (P : ℕ) : roundSize d P T.card ≤ roundSize d P d := by
  have ht : T.card ≤ d := by simpa using Finset.card_le_univ T
  unfold roundSize count Greedy.Marks.step
  exact Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _) _

noncomputable def factor (d P L : ℕ) :=
  roundSize d P d * (supportSize d (L+1)+2)

theorem factor_pos (d P L : ℕ) : 1 ≤ factor d P L :=
  Nat.mul_pos (round_pos ..) (Nat.succ_pos _)

theorem detecting_step : DetectingStep := by
  intro s
  obtain ⟨g,hdiv⟩ := detecting_division s
  refine ⟨g,?_⟩
  intro e u
  obtain ⟨l,hl,hK⟩ := uniform_retention
  obtain ⟨v,hv⟩ := guarded_visits
  obtain ⟨w,_,hcap⟩ := spare_cost l v 0 0
  obtain ⟨f,hf⟩ := hdiv e w u
  obtain ⟨f',_,htest⟩ := Reservation.test_size e
  refine ⟨f+f',?_⟩
  intro r c hr ih hlong d P L k a b G A H T x cs μ R sc V hs ht hT hd hP hk hmon hμ
    hrec hab hcs hpo hn hp hR i j z hw
  let K := price l L
  let m := factor d P L
  let ν := fun t => m * μ t
  let B := keepPools G A T c (r-1)
  let t := roundSize d P d * (k+1)
  have h₀ : 1 ≤ K := (show 1 ≤ L+l by omega).trans (selectionCost.ge ..)
  have h₁ := hK G A T P L sc.dim hP sc.length sc.updates
  have h₂ := htest d L P sc.dim hP
  have hm : Monotone ν := fun _ _ he => Nat.mul_le_mul_left _ (hmon he)
  have hν (z) : price f' (L+z) ≤ ν z := ((price.mono (by omega) le_rfl).trans (hμ z)).trans
    (Nat.le_mul_of_pos_left _ (factor_pos ..))
  have h₃ : SelectionTest B (unrestricted G A P) ν :=
    pool_test ht hr ih sc hs hd ⟨hm,fun z => (h₂.cap z).trans (hν z),
      fun z => (h₂.positive z).trans (hν z),fun z => (h₂.failed z).trans (hν z)⟩
  have hquiet : ∀ a b y (ds : List (Visit d P)), Visits G A a b ds → ds.length ≤ L+1 →
      (unrestricted G A P).allows y → Ledger.Paid T y (moves ds) →
      Quiet T (L+1) K (ratio v d P (L+1) K) y ds →
      B.Accepts ds → Query B y a b ds ν R i j t := by
    intro a' b' y ds hds hlen _ he hq hacc
    by_cases hne : ds = []
    · subst ds
      cases hds
      exact Query.nil (fun _ hi => he.start hi)
    obtain ⟨b'',α,rfl,ha,hb,_,hα,hfl,htr⟩ :=
      quiet_input hq h₀ hlen hds hne he (hcap d P L sc.dim hP).2.1
    have h₄ : Choice G A T y a' b'' (moves ds) c (r-1) μ R
        (roundSize d P T.card*(k+1)) (roundSize d P T.card*(supportSize d (L+1)+2)) :=
      hf r c hr ih hlong G A H T y ds α μ R sc hs ht hT hd hP hk hmon
        (fun z => (price.mono (by omega) le_rfl).trans (hμ z)) hrec ha hb hds
        (hacc.1 (by simp [B,keepPools])) hlen he hα hfl htr hR
    have h₅ : Choice G A T y a' b'' (moves ds) c (r-1) ν R t 1 :=
      h₄.relax (Nat.mul_le_mul_right _ (rounds T P))
        (fun _ => Nat.le_mul_of_pos_left _ (factor_pos ..)) (fun z => by
          rw [one_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (rounds T P)))
    intro i' j' z' _ _ hw'
    obtain ⟨i₁,i₂,hw'',hans⟩ := h₅ i' j' z' hw'
    rw [one_mul] at hans
    exact ⟨i₁,i₂,hw'',SelectionRule.under_iff.mpr fun _ =>
      hold hans (List.length_pos_of_ne_nil hne)⟩
  obtain ⟨i',j',hw',hans⟩ := hv G A T B (unrestricted G A P) (L+1) K t ν R i j
    h₃ hR h₀ h₁ hquiet a _ x cs hcs hn trivial hp (accept_pools hpo) i j z le_rfl le_rfl hw
  refine ⟨i',j',hw',?_⟩
  dsimp only [sites]
  rw [one_mul,Nat.mul_assoc]
  exact (hans a b le_rfl le_rfl hab).relax le_rfl (Nat.mul_le_mul_right _ hn)
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) le_rfl

theorem tests_ge (d P k : ℕ) : k ≤ tests d P k := by
  refine le_trans ?_ (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  unfold testBase
  have hm := Nat.le_mul_of_pos_left (k+1) (round_pos d P d)
  exact (by omega : k ≤ d+roundSize d P d*(k+1)+4).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem testsAt_ge (d P g n : ℕ) : elementary g (d+P) ≤ testsAt d P g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (tests_ge ..)

theorem Detects.same_rank (hr : R ⊆ T) (ht : Detects V R) :
    rankOn V R = rankOn V T :=
  (rank_iff hr).mpr fun x hx y hy he i _ => ht x hx y hy he i (Finset.mem_univ i)

theorem sites_pos (d P L : ℕ) : 1 ≤ sites d P L :=
  Nat.mul_pos (Nat.succ_pos _) (factor_pos ..)

theorem detecting_induction : DetectingInduction := by
  intro s
  obtain ⟨g,hg⟩ := detecting_step s
  refine ⟨g,?_⟩
  intro e u
  obtain ⟨f,hf⟩ := hg e u
  refine ⟨f,?_⟩
  intro r c hr ih hlong d P L n a b G A H T x cs R sc V hs ht hT ht' hd hP
    hab hv hp hn he hR
  induction n generalizing a b T x cs R with
  | zero =>
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht'),rank_empty] at hT
    omega
  | succ n prev =>
    let μ := fun i => sites d P L ^ n * price f (L+i)
    have hμ : Monotone μ := fun _ _ h =>
      Nat.mul_le_mul_left _ (price.mono le_rfl (Nat.add_le_add_left h _))
    have hrec : Smaller G A H T P L c r (testsAt d P g n) μ := by
      intro S i l y ds R' hsub hdet ha' hv' hp' hn' he' hR'
      have hcard := Finset.card_lt_card hsub
      have hq := hdet.same_rank hsub.1
      exact prev (a := i) (b := l) S y ds R' hdet (hq.symm ▸ hT) (by omega) (by rw [hq];exact hd)
        ha' hv' hp' hn' he' hR'
    simp only [testsAt,pow_succ',Nat.mul_assoc]
    exact hf r c hr ih hlong G A H T x cs μ R sc hs ht hT hd hP (testsAt_ge ..)
      hμ (fun i => Nat.le_mul_of_pos_left _ (Nat.pow_pos (sites_pos ..)))
      hrec hab hv hp hn he hR

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
