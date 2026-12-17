import Statements.FloorRenewal
import Proofs.Upper.RenewalPrice.Theorem

/-! Intersect with the outside cone at the start of the
operation. This pays for all order comparisons with its rows
without changing any moves, pools or cuts. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Bounds

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
variable {f g s t w u W : ℕ} {μ ν R₀ : ℕ → ℕ}

namespace RR

theorem meet_tests (g : ℕ) :
    ∃ h, ∀ d P W, elementary g (d+meetWidth d P W) ≤ elementary h (d+P+W) := by
  obtain ⟨i,hi⟩ := meet_bound
  let X (p : ℕ × ℕ × ℕ) := p.1+p.2.1+p.2.2
  have h := elementary_start X
  have hd : Within (elementaryFamily X) Prod.fst :=
    h.lower fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hp : Within (elementaryFamily X) (fun p => meetWidth p.1 p.2.1 p.2.2) :=
    (h.elementary i).lower (fun _ => hi ..)
  obtain ⟨j,hj⟩ := (hd.add hp).elementary g
  exact ⟨j,fun d P W => hj (d,P,W)⟩

theorem meet_size :
    ∃ v, ∀ d P W L, d ≤ L → P ≤ L → W ≤ L+1 → meetWidth d P W ≤ price v L := by
  obtain ⟨i,hi⟩ := meet_bound
  have h := start (fun L : ℕ => L)
  obtain ⟨v,hv⟩ := ((h.add h).add (h.add (.const 1))).elementary i
  exact ⟨v,fun d P W L hd hP hz =>
    (hi ..).trans ((elementary_mono i (Nat.add_le_add (Nat.add_le_add hd hP) hz)).trans (hv L))⟩

theorem fund (hx : mass T x ≤ γ) (hm : travel T m ≤ γ) (hα : 0 ≤ α)
    (h : (α+2)*γ ≤ δ) : mass T x + (α+1)*travel T m ≤ δ := by
  apply (add_le_add hx (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ α+1))).trans
  exact le_trans (le_of_eq (by ring)) h

end RR

theorem floor_renewal : FloorRenewal := by
  intro s
  obtain ⟨g,hg⟩ := renewal_price s
  obtain ⟨j,hj⟩ := RR.meet_tests g
  refine ⟨j,?_⟩
  intro e w u
  obtain ⟨f,hf⟩ := hg e u w
  obtain ⟨v,hv⟩ := RR.meet_size
  refine ⟨v+1+f+1,?_⟩
  intro r c hr ih hw d L a b P G A H Z T x cs β R sc V hs hT hrange hP hab hv' hp hn
    hpaid hz hβ hfloor hx hm hR
  let M := price v L
  have hL : L ≤ M := price.base ..
  have hW := hv d P Z.width L sc.dim hP hz.size.1
  obtain ⟨ds,hd,hdp,hsub,hcount,heq⟩ := restrict_visits (Nat.le_add_right ..)
    (fun I => meet_letters I Z.cone) hv' hp
    (fun k h₁ h₂ => hz.cover k h₁ (Nat.le_of_lt_succ h₂))
  have hz' := hz.mono hL
  obtain ⟨B,U,J,N,g',t,μ,hrules,htests,hcost,hlater⟩ :=
    hf G A H Z T β (Reservation.scene_mono sc hL) (hs.mono hL) hW hz'.size.1 (meet_rows ..)
      hT hrange hr ih hw hβ
  have hb : (price w L:ℝ)*β ≤ (price w M:ℝ)*β :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast price.mono (le_refl w) hL) hβ.le
  rw [← heq] at hpaid hz' hfloor hm ⊢
  have h := donor_choices G A H Z T x B U β μ R ds hrules hab hd hdp hsub
    (hcount.le.trans (hn.trans (Nat.succ_le_succ hL))) hz' hpaid hfloor
    (RR.fund (hx.trans hb) (hm.trans hb) (Nat.cast_nonneg _) hcost) hR
  have hh (i : ℕ) : price f (M+i) ≤ price (v+1+f+1) (L+i) :=
    price.nested le_rfl (price.add (price.mono le_rfl (Nat.le_add_right ..))
      ((Nat.le_add_left i L).trans (price.base ..)))
  exact h.relax (htests.trans (hj ..)) (fun i => (hlater i).1.trans (hh i))
    (fun i => by rw [one_mul]; exact (hlater i).2.trans (hh i))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
