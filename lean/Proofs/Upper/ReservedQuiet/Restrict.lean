import Proofs.Upper.ReservedQuiet.Range

/-! The price absorbs both the quadratic size for the divided
permission and the number of visits. Neither enters the count
of tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}
variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

namespace Reservation

open Alphabet

theorem policy_cost (e f : ℕ) :
    ∃ w, 1 ≤ w ∧ (∀ d L P, d ≤ L → P ≤ L → Test d L P e (fun B => price w (L+B))) ∧
      ∀ L B, price f ((L+1)*(L+1)+B) ≤ price w (L+B) := by
  obtain ⟨u,hu,ht⟩ := test_size e
  let w := u+3+f+1
  have hw : u ≤ w := by unfold w;omega
  refine ⟨w,hu.trans hw,?_,?_⟩
  · intro d L P hd hP
    have h := ht _ _ _ hd hP
    exact ⟨fun _ _ h => price.mono le_rfl (Nat.add_le_add_left h _),
      fun B => (h.cap B).trans (price.mono hw le_rfl),
      fun B => (h.positive B).trans (price.mono hw le_rfl),
      fun B => (h.failed B).trans (price.mono hw le_rfl)⟩
  intro L B
  have h : L+1 ≤ price 1 (L+B) := (by omega : L+1 ≤ L+B+1).trans (selectionCost.ge ..)
  have hB : B ≤ price 2 (L+B) := (Nat.le_add_left ..).trans (price.base ..)
  exact price.nested (by unfold w;omega) (price.add (price.mul h h) hB)

theorem uniform_letters (g : ℕ) :
    ∃ k, ∀ d P B,
      testCost d (elementary g (d+P+B)) (Fintype.card (Letter d P)) ≤ elementary k (d+P+B) := by
  let x (p : ℕ × ℕ × ℕ) := p.1+p.2.1+p.2.2
  have h := elementary_start x
  have hd : Bounds.Within (elementaryFamily x) Prod.fst :=
    h.lower fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hp : Bounds.Within (elementaryFamily x) (fun p => p.2.1) :=
    h.lower fun _ => (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hc : Bounds.Within (elementaryFamily x) (fun p =>
      Fintype.card (Letter p.1 p.2.1)) := (Letter.bound hd hp).lower
        (fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have h₀ := (((Bounds.Within.const 2).mul hd).add (.const 2)).mul
    ((hd.add (h.elementary g)).add (.const 4))
  obtain ⟨k,hk⟩ := h₀.pow (hc.add (.const 1))
  exact ⟨k,fun d P B => hk (d,P,B)⟩

def RestrictedAt (r c f g : ℕ) :=
  ∀ {d L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (R : ℕ → ℕ),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → rankOn H A.waiting + rankOn V T ≤ 2*r →
    P ≤ L → a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    Monotone R → Z.Choice G A V T x a b (moves cs) c (r-1)
      (fun B => price f (L+B)) R (elementary g (d+P+Z.width)) 1

theorem restrict_step (g : ℕ) :
    ∃ g' w, ∀ e f, ∃ f', ∀ r c, 3 ≤ r → Inherited e c (r-1) →
      QuietAt r c f g w → RestrictedAt r c f' g' := by
  obtain ⟨u,hu,hK⟩ := uniform_retention
  obtain ⟨v,hv⟩ := guarded_visits
  obtain ⟨w,_,hcap⟩ := spare_cost u v 0 0
  obtain ⟨g',hg⟩ := uniform_letters g
  refine ⟨g',w,?_⟩
  intro e f
  obtain ⟨s,hs,ht,hM⟩ := policy_cost e f
  refine ⟨s+1,?_⟩
  intro r c hr ih rule d L a b P G A H Z T x cs R sc V hsm hd hP hab hcs hpool hsub hn hp hz hR
    p q z hl
  let K := price u L
  let B := Z.policy G A V T L c (r-1)
  let μ := fun t => price s (L+t)
  have h₀ : 1 ≤ K := (show 1 ≤ L+u by omega).trans (selectionCost.ge ..)
  have h₁ := hK G A T P L sc.dim hP sc.length sc.updates
  have h₂ : SelectionTest B (unrestricted G A P) μ :=
    guarded_test hr ih sc hsm hd (ht _ _ _ sc.dim hP)
  have h₃ : B.Accepts cs := policy_accepts hcs hpool hsub sc.space
  have htest := hg d P Z.width
  obtain ⟨i,l,hwin,ans⟩ := hv G A T B (unrestricted G A P) (L+1) K
    (elementary g (d+P+Z.width)) μ R p q h₂ hR h₀ h₁
    (fun _ _ _ _ hv hn _ hp hq hc => guarded_range sc hsm hd hP h₀
      (hcap d P L sc.dim hP).2.1 (hM L) rule hR hv hn hp hq hc)
    a _ x cs hcs hn trivial hp h₃ p q z le_rfl le_rfl
    ((Nat.add_le_add_left (Scan.width_mono _ (Nat.add_le_add_right htest _)) _).trans hl)
  have h := ans hn (h₃.source hcs) a b le_rfl le_rfl hab hz
  refine ⟨i,l,hwin,?_⟩
  rw [one_mul]
  exact (h.widen hz (units_nonneg ..) (units_le hn)).relax le_rfl
    (price.mul (hn.trans ((show L+1 ≤ L+R i+s by omega).trans (selectionCost.ge ..))) le_rfl)
    (price.mono (Nat.le_succ _) le_rfl) le_rfl

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
